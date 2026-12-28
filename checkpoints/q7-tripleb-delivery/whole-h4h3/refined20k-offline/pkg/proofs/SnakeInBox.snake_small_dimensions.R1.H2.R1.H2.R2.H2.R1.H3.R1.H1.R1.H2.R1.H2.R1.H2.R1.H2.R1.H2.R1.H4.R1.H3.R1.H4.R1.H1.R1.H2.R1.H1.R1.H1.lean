import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15deb4294)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xf21642b819) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43683d) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a433829) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1857032aa)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d6394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1101f7)) (.fork (leaf 0x10f1a5) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16c6d129c)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15a2444688b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xfa1b43284d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13e2744d893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023f470881)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 49 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c8e8)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1b616c2984b) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1b634c6585b)) (.fork (leaf 0x18622c41803) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a631461883)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2bd)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c31823) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1d22e454889) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1776e75cc)) (leaf 0x17a2d459895)) (.fork (leaf 0xbe16c2b81f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15e27c4780f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d63346588b)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16629451883) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11b806))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1ec3583b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2102202402803004)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 56 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x160eba296)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1b61742d853) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1101d9)) (.fork (leaf 0x2022043f861) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x18bf102ae)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xd619431823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744a815) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233464851)) (.fork (leaf 0x1e61ec39833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15229c52889) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1508f0)) (leaf 0x1e62d459893)) (.fork (leaf 0xfa1742681d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3384f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f891) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xde1a433827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43a869) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x5a034)) (.fork (leaf 0x17a2c45682d) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 50 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 62 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1686c929a)) (leaf 0x1822c456831)) (.fork (leaf 0xc21742d84d) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19226444809) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ca354628c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1be27c4781f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822e45a839)) (.fork (leaf 0xda1a432845) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22644b889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc39837) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x10ea1b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e6f52a6)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1181df)) (.fork (leaf 0x16228448889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12581a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1d21a433865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17a2744d81d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61cc3583b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45788f) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 52 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 58 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15eeb6294)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1b21642a849) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3783f) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1887092ac)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xce19431823) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61cc31853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x16f6d729e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfa1742a84d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2b44688b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1b42682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e2744d81b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee19c2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 49 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1656c3584)) (leaf 0x1e22c457891)) (.fork (leaf 0x1b616c2581b) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13224444809) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21b435865) (leaf 0x120890))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1722dc5a839)) (.fork (leaf 0xda19431845) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x117197) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17aeee2a4)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xfe17c2b84f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a224447889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a2334658c5)) (.fork (leaf 0x1021c437869) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21a433865) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc558a7) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 57 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x161ebc576)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1b617c2d84b) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c698cb)) (.fork (leaf 0x2022043c841) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4b81f) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2b5)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xd619c31843) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e234466851)) (.fork (leaf 0x1e61cc29833) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1722a452889) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x151872)) (leaf 0x1e62dc59893)) (.fork (leaf 0xc217c2b84f) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3746689d)) (.fork (leaf 0x13e2444788b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227448821) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xde19c31827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17627c4d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be3646b897)) (.fork (leaf 0x1021e42c839) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x6704e)) (.fork (leaf 0x1da2f45682d) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 50 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(start h 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1696cb594)) (leaf 0x1121b1)) (.fork (leaf 0xba16c2a81d) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19623445883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1ac2682d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45a839)) (.fork (leaf 0xd219422825) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x10e1e9)) (.fork (leaf 0x1722844c889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc39857) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62b45588b) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x181efc2a8)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842e851) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x202384688a1)) (.fork (leaf 0x12e25449883) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3746688d)) (.fork (leaf 0x1e61d439863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2b452825) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21a433849) (leaf 0x11d80a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17a2844e81d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x15222414809)) (.fork (leaf 0x1de2c45782f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 52 7 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 59 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15e6b5294)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1b21642b819) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235464859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21a432849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x15687c)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xe619c32863) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61dc39863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1181f7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f86e)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21742a81d) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x10f1c5)) (.fork (leaf 0xda1942682d) (leaf 0x122894))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17627c4e89b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235462895)) (.fork (leaf 0xfe1dc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 49 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x164ec2582)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b616c2981b) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f636c6585b)) (.fork (leaf 0x18624c41803) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac2582b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1be27c4b88f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x63e)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac31823) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e27c4b817) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc32855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1528f4)) (leaf 0x1722d452895)) (.fork (leaf 0xbe16c2781f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14224447889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x124898))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1822f45a89d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12b826))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2402803004003004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(finish h)⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1616bb574)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba36c6589b)) (.fork (leaf 0x2022043e841) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc35863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4d897) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe619431823) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239462865)) (.fork (leaf 0x16e2644b893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c234466851)) (.fork (leaf 0x1e61cc31853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1722a453889) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1736df2a0)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc217c2d857) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744680d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3384f) (leaf 0x123896))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844e899) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee1bc33863) (leaf 0xb4561234))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1762744d81b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021e43a839) (leaf 0x12a824))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x5d03a)) (.fork (leaf 0x1da2c45682d) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 50 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x168eca592)) (leaf 0x1e22c456831)) (.fork (leaf 0xba16c2a84d) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x11e23445883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1b43584d) (leaf 0x121812))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1722d454839)) (.fork (leaf 0xea1a432845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1d239454869)) (.fork (leaf 0x1722644a889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb215422815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1548f8)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x10aa13) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a22c448889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3346284d)) (.fork (leaf 0xf61d439853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe21a433829) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2844e88d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12222408809)) (.fork (leaf 0x17e2c45782f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 52 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14b866)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1b617c2e85b) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x104131) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x2022043f87d) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61b435863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x15787e)) (leaf 0x16e29c4b837)) (.fork (leaf 0xe61ac32863) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61ec39863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e47b8b9)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1706d929e)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc35867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844f899) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xee1bc34867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b62744d893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x4f01e)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x165ec4586)) (leaf 0x1e22c457831)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19224444809) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21b43582d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xca18c22825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a472869)) (.fork (leaf 0x1422644b889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc39867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x15e2b45582b) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1538f6)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x1be17c2b84f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x10d1df)) (.fork (leaf 0x16224446889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3346588d)) (.fork (leaf 0x1021c434831) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17a2d45683d)) (.fork (leaf 0xd219c32849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1422744d81d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee35c63897)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5388f) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 51 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1626bd578)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1b617c2d81b) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c6585b)) (.fork (leaf 0x12622c41803) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x18e31461883)) (.fork (leaf 0x1d61ec35863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2b9)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1c61ac33863) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e27c4b893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c234448851)) (.fork (leaf 0xf21d439865) (leaf 0x12789e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722c454889) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x176ee65ca)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc217c2781f) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15e27c4888f) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844e821) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb6565234))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17627c4d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1ec3983b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x72064)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(start h 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14e8ec)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xba16c2681d) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ca33462845)) (.fork (leaf 0xe21b43282d) (leaf 0xce595242))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1cc33857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1558fa)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1021842c851) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e61d439833) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ca2d452825) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d21e434867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c64859)) (.fork (leaf 0x104a07) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15deb4566)) (leaf 0x1de2fc5788f)) (.fork (leaf 0x1b21e42c857) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23646a859)) (.fork (leaf 0x1021f42e83d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf21a432849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2744681d) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x185703604)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xd619c32863) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d639471863)) (.fork (leaf 0x16a2744a893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc31833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x112a23)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16ced229c)) (leaf 0x16e2d459833)) (.fork (leaf 0xc21742a84d) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2444688b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfa1b43282d) (leaf 0x122814))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3b47586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1dc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x20238460881)) (.fork (leaf 0x1762bc5582b) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 49 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x164ec2298)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c631461883)) (.fork (leaf 0x1d61ec3584b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e26c4781f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2bf)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac31843) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x152874)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12223c46889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d636c658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x124818))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1662ac51883) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822f45a8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1616bb296)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1b61742d84b) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2022043f841) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61b43584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x18c7112ae)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xe619431843) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e2644b893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c234466891)) (.fork (leaf 0xe618c29833) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622a453889) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x172ede2a0)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ba1742681d) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c22844f891) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xee1a433847) (leaf 0x11a804))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43a859) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x5b036)) (.fork (leaf 0x1da2c45688d) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 50 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x168eca29a)) (leaf 0x1622b448831)) (.fork (leaf 0xc21742d81d) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1922a444809) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ca1b434865) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1d239464869)) (.fork (leaf 0x1422644a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc33857) (leaf 0x1288a0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x110a1f)) (.fork (leaf 0x1762b45588b) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x154878)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1be17c2781f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1a228448889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3346288d)) (.fork (leaf 0xf61d439863) (leaf 0x12589a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21a433849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2744d81d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12c828))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x18620c21803)) (.fork (leaf 0x1de2fc588af) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 52 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15eeb656a)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xf21642a819) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1b23544c859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf61b435863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x188f0a2ac)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1c619c32863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61cc31833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16e2bc53827) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x16fed829e)) (leaf 0x1762d459833)) (.fork (leaf 0xba1542681d) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15a2744888d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b42682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xde1a433863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1762744d893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x87)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 49 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x165ec4298)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15224444809) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43584d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1722dc54839)) (.fork (leaf 0xea19431825) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13225c4a889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x153876)) (leaf 0x1ea2d452895)) (.fork (leaf 0xbe15c2781f) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x14224446889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c437851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21a433865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x103145) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422744d895) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1626bd296)) (leaf 0x1622bc56891)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be36c6985b)) (.fork (leaf 0x20220430841) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4781f) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2b7)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619c31823) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da39462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233448851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x176ee62a2)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc217c2b81f) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15e2444788b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1bc33827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(start h 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14e86c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xfa1742d84d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1c23746d89d)) (.fork (leaf 0x1962ac45883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1aa33462845)) (.fork (leaf 0xe21b43284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1ca1a432845) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1101e9)) (.fork (leaf 0x1b22844c889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15587a)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1021842e821) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16626c49883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61d439853) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2b452825) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822fc5b8af)) (.fork (leaf 0xf21a433829) (leaf 0x11d88a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x19222424809)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15e6b5568)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xc21642a819) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d21a432829) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1568fc)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xce19431843) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61dc39833) (leaf 0x12681c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14f8ee)) (leaf 0x1762d459893)) (.fork (leaf 0xc21742681d) (leaf 0xda19426845))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2744688b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae324638c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0x129822))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x85)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 49 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1656c3298)) (leaf 0x1822c457891)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xda19416825))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18628c41803) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19a324628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x120810))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xea1b432863) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21d432855) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1762bc568ab) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a6ed2a4)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x16224447889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c6584b)) (.fork (leaf 0x1021c43786d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1822f45689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 57 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x161ebc296)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1b61742d81b) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043c861) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x118a2f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3945686d)) (.fork (leaf 0x1be2844f897) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2b3)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe61ac33863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3b472865)) (.fork (leaf 0x16e27c4c897) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e234466891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622a452889) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x173ee02a0)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc217c2d81f) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2b44680d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744c821) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822f45d89d)) (.fork (leaf 0xde19c31847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b62744d81b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e434839) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x6604c)) (.fork (leaf 0x1da2b45282d) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1696cb29a)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xfa1742d855) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b43582d) (leaf 0x121892))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1f63cc71873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722d44c839)) (.fork (leaf 0xea1a432825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1b22644a889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc2b837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1762b45582b) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1816fb2a8)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1021842e859) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023846f8a1)) (.fork (leaf 0x340580a012223846010) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19a3144684d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21c434867) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744681d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45788f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 52 7 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 59 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14b8e6)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xf61742d853) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x10e1d9)) (.fork (leaf 0x2022043f879) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x17e2dc5783f)) (.fork (leaf 0xf61b43584b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1578fe)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xd619431843) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d2394718a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1111a7) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x150870)) (leaf 0x16a2cc51833)) (.fork (leaf 0xfa1742a81d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844f899) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xde1a433847) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x5602c)) (.fork (leaf 0x1622b45282d) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14d86a)) (leaf 0x1622b454831)) (.fork (leaf 0xc21742d855) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15226444809) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b435865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822e45a899)) (.fork (leaf 0xea1b434865) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1722644b889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1762b4558a3) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17def42a6)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xfe17c2b81f) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1101df)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19a32c4684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd219c32829) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61cc3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12620c09803)) (.fork (leaf 0x1de2c4578a7) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 58 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14c868)) (leaf 0x1622bc56831)) (.fork (leaf 0xf616c2984b) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14622c41803) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19631461883)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1be2844f81f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2bb)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe619c31843) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22c454889) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1776e72a2)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14e29451883) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1ec3585b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(start h 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16bed029c)) (leaf 0x16e2d459893)) (.fork (leaf 0xfa1742d81d) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13a2444688b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca35462845)) (.fork (leaf 0xe21b42682d) (leaf 0xced96242))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e636c69893)) (.fork (leaf 0xee1cc33837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x184f022aa)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x10218428821) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d6394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3344684d)) (.fork (leaf 0xf61dc39863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10d1f7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43d86d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8821c3c9a1134a087a1c2c3a5074608621c1cbd3047630b411b438182e2223c04e85cd046106fe5ed89c9037e27321bfc78917a616fc5ef437d88ca11cc1bdc99f145d0de61b6837304410dde84a90a485830b04776435d85823baa1aac2c11dd10d461608ee686930b04772425f84be37fa19bc25f1bf90cd612f8dfa8667097c6fc432184be37da134c2691be10c4e1348dee862309a46f6430f84d237aa186c2691bd109b61368dd2861709b46e8430984da373a183c26d1b990c161368dca8607002c6e14301855e35b217fc2af1ad50bbe1578d6885db0abc6b342eb84ce352a139c2731a750ba61398d3885230a4469642b5852234aa131cd1d056a098c68742e7856a342a172cbc712810b8e5e3877e80c72f2403142e185ca24fc5ee42df96b61a3c43c42db979a028c235811885b31b845d288d085af0e7c10c42d397b21554168c2fd06bd0b3640b87710fc50b2e00388e31162246a164c7510ea62faa163c2290d0e26ac33e42c5823a2f32161ceff1e020bfc5ec42c19dc2000477142bf9baa1de46eb4029979a0464014811e857b2a24545821e85772e7c57442b9979e1f8c63787e08567350c6a282958d222f42053c6a5014e2f4a136cdc704563722134cde51bce05c63c58bd302e22f7a132cdd51852375a130ce011c0606660cc87ad179d097e6f9822f1be9038636a80e117a9095e6d98db11846361a07fcd9b01fe3672005c00b1b5a366c6ce825900160a6c1578dad04ae35746b68d7f00160abc1338dad04ae36bc6c98d951b0e35ec6b582b91ab509666b88c1f1ae5095e6ce8d9b1aa6304c6aa400b8576097c1578d6f0536358414a8d5104e63504136825904c2099413482570016428c8508cd08017002c66f425784ae33b2134c26919ed09961328d0484c3098468a425984b23492136c26d1a65097e157829b04ce09cc1488d831b0a35c46b98d6d1aba357c6a98d551a9a34ec69682b304c6097c6868d0f1a1233f40a68cfa8567347468b8d19020e0aca15dc2af0536099c6cb8d991b0e0adc6bf8d6d1abe0ae66a58d43181a351215bcd871ae2306c6b942b5856a33e41138cfa856b097c67e42b38e422f32157cd63045a359214dc267052a353a133c29b055e099c131825f1a3e348468c8d0d1a1e342467e814b19f50abe1488d2e853709cc69e4295852a0a441368d30852b09cc69f42919a4e000c69442739a6a08a469b426d84b2099c691425984c20964689426184ca0984681426584d2099467a426984d209b4850909f199d09b60058cdc84d3095c675426784b2098c688425984c20964680426184ca0984679426584ca099c84f909d1999099e0058cda84cb095c674426384b2097c67f425984c20964678426184c2098c84e909b1995098e0058cd884c3095c673425f84b233bc12f82612132425c66342618016335212fc25719c5096612c825f21364264664425f8016335a12ccce504af2f24670400b978a334a004c00918da002a12ac00918d6002a129c00918d2002a128c00918ce002a125c00918c2002a003c0091886002a002c00517f6001a117c00517f2001a116c00517ee001a001c00517ea001a000c00117e6000a115c00117e2000a114c00117de000a113c00117da000a111cbcb178e2f9a110cbc9178a2f9210fcbc717962f8a10ccbc517922f82106cbbd0015082e5dd800a840b2ee400541e7976e002a0edcb8d001507665c5800a83af2e2400541d59642002a0e9ca77001507464aa80068383253c00341bf929a001a0ddc921000506d648f800283631e7c00341af8f3a001a0d6c79b000d06963cc8006831f1e5400341898f26001a0c3c6bd000d061635d800683071ae400341818d6e001a0bfc6b5000d05f6358800682f71ab400341798d56001a0bbc679000505d6338800682e719bc00341638cda001a0aec66b000d0566332800682a7198c00341518c76000a0a7c6390005053631b8002829718d40014149800e18cc0024147800e18c40024145800e18bc002413b800e18b40024139800e18ac0024137800e18a400241338006189c000412f8006189400041178006188c00041158006188400041118006187c000410f80061874000410b8012185c00541098012184c00541058012184400541038012183c00541018012183400540f78c120022079c607001103be2ec80088187175c00440bf8baa002205ec5d3001102ee2b580088173159c00440b788fa002205ac47b001102ce23c800881630c4c00240af861e0012056c30b000902ae184800481530c14002409186060012047c2cd00010236165800081170b0c0004085857a0022041c2b9001102060c2800480ff060c002407d82fe001203cc17b000901de0bc800480eb05dc002407382ea0012038c173000901be0a6800080db0514000406b817e0012034c0bd0009019e05d800480b302e40024051816e0012027c0b3000901360588004809302bc0024047815a001201bc085000100d60408000806701e4002403180ee0012016c06f000900ae0368004805301a40024027805a0002012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x95c6d88db31b7a1d2c5e68d9d1b42362c1488d7101c235ca12ccd710dca35ca065c5d905de36746cd825905de366c2ec80cb052236346ba82ed0a9e0acc17482b50ade0b9c6838c011a1109666c38d8b04b20a42065cd71019635ca2ffc29f050517e65ea88c7192e232a198cbd10d1e2d6c3bc886e838b07145e7432b86560cc410c45ef97be17245ef816f0535036606e80d9043117ae46d868f0e19179671a881f1c6d07be019802b03dd047e08f8bcc8bc328045038bea8adf15bc68d42ef85de369221cc43920d1176e21c90668bb30bbc6d342b38566351a2a7c54f1aad175e5e888a510e50f2e57b8afd0795175682290470ac22f7a2e9c55d0aa22fa22e8cf5306ea3d522e6ce8911523a2a2e3cfa313f63e922e1ca2b036a11d22ddc82b0412088c2dbc005044116be76382a31d8916b674b8e991d123a2c73e8c3f1ce916ae5018bea8b53224c5e945a795aa2b5c59f433f867e2f5a2d2c9051189168e37088c48b3f0bf4273459397ae162e1a18bff067d160e5e9823904621394026848e8b032f445a1887b10e515e60b6890117a515ce5ec831908ca12da2b8c5c904610aae3d887b9043d0a8e4848bd505460aac5e98913179913865ea8289084109e65ea828904f20d9610e821b04310c0e4fd8bda85ff1984175c36517b10ade3e487cb043d0abe2708bde8537157c258426d844e18f2134c7c50f7a087a133cbd110ee323c439426597a22d6412fc76f10dd048e4d589a7043d03fe5e682c51822048a07eca2d196e28a2005c2650ae2097c13482731bc609b417f82eb0016099c14d82af1b8636c46e28d71056e03f46b98db30dd6351207ecd4b1abe03fc6b98d711b6636c46a98d5501fa1c545e640ff9ada356c6b58d811b2603fc6d442eb85d635ec18182571b1d0bfe181825705fe364c6d5800b1b8915c61308e0c84cb388470f85711c1e0994708457184e6377c1898337061709847054273861615c41778dab04e60bfc6ca45719b820bbc6d28d9b1b3a36fc6d98c251b610bbe1398d911b1e0adc148c2631aed09ce13182eb1af9098e17785710ae609cc148856f04c515ce1598d488ae3153c6ac456f8ade2f3468c86611a2d15be68b80611a3115b676980071da915ae78680051e1d15a678d89671e39159e7eb83f31fb115965eb85670aca2f7481d8b172079159e5e7903b0a9640f22b2d03b08ba40f22acd08504aa421a180d08d0012423a17fc2eb1b020c042a7829b1ab90bae17f855905660baa2acc54f1ab50986700826117aa1f34701423184622f4a2a7cd53014a35522a3cdb11b661d643ab82228a872d644208b448a7b0bdc19582ce8a6f192c3f2453580020c7c16a82ce8a5f2f443bb8bd116b223b443a452d8d1221e2294c87517a1149636186450c79147e4d886850cf9144e0b880a5111a08c2287c6c10d86087a285c68b045226c434983ec8a0f2f445ad88708a0b407c27b90208a07271c5ed44db90da2f420c4c80b0312203a26ac90b0f12202a269cbd3047208c404d8221048608fc5f444bf9f463e945048bda85af0e6c16b423b84762f4a25ecaeb19322bca25bcbd906f2088402a83b881530f7c05483e486ff05c41bf8bdf09630bf426e44ab94fe2a0410f44a98fbe2f3a253cbd908d6129602d835e833306643db8bd488f32f3439c847909371d1411144998a5614d45f4449182da08c2247c4ed09de0882245c0cd019e0862240cbd907e60da223fcb5708e911f600280ef01860c5223dcbdb139a32b44e74479979a1ce40bd873488ef0de419e447593922f6a239ca9f17b911c61c683e108df2814505822288db0de41b3445d8a8e2f5a22bcbdd09de057c262444f97ba13bc0af84c685cb2f5c5ed81bf13920b84172444d97aa0a940c5839688970bf45ec444997be0bd4276844589ce30ac270423397a605a4122823280c301845ec44438eb61d745f5444180e608821ddc9bf07750f365ea88df079910fe36689bf145510e6831906516ba2f6a21bc81318ea20421e6cbd50f4e1b1448283cc86c70d8c5ec44359c763942090c121179910ce4e88bda87972dbc1e5442f8cfe0efa210c27917a9107e3d7876d0ec91076827825120a1106661d8278878f2f5414e83c6881f048c5e6411d9216243c16240a7979a303c08e40a5814a029c5e6440b9eee3e2a204cfe304963f921fad06f07e9101e44e8bd284a7094c83c43f584a641da1f9c46d17b10fc639d8c750e790fbe3da8ba115e10fb6360867c87bb1b4c5d28a2e87b7206440943d795de331457643d5903220745f543d3a03e13c48104253a0e6094c83a43d190ba216c10f43cf97322efa1e6c8c9194e233a1e5cb7517d50f2642c8857043d0f1e5ea821304ed0f165e9889d194a22520c1c183034a088a1e1c70919021c1a0c2c18504450f065b68b7317d507be0b7855703dd09ee13d8bd4871f0e3c5ed427784ee2f521dfc9bf10b21b3433e43bd89c6313c27243bb937a087a1dccbd906ce31341b1436786ce2f62140c28117a90ede3698708876b0c7418b821887672f7426084c900fa13b411043b1845621343b58764875f05bc26e43ad909a0eae5ad8b3e873308ac3b587b10ec90e5e1408c3d04f50e5647188eb17d50e4e242859a871b27d41c64391874e0ea410c438f837e27341c6c9f904450e2e5e985bf013a08c21c4c1270252) (ReplayFast.packedGroup 6 0x7c40fa82208e47037c230842c888b11145ef472196ae29f459f471b950a2a1c10f46b992ca28a2358ca4317b50b861708bd68d5f3ecc7cb8f791f050dd61ba8bd68b672f7c27585b30c591ab65ef85c902da1372355cbdf0442123c0b284e28d4f3dfc7c946a59eb23dba161c2c31e8515b67978f428ad315b42b4469b9d1e3a92348ce631cf10c861908e5084c3098471646899c2a38b22d7c2611c4d15ae70a8e2686930c3c3588faa861f0c3c3578f94861f0c3c3568f80861f0ba43558f7085d30ba42d78f5a85d30b0c2b58f4485870b0c174830f06923bda161c2c31e610ba634482e90d4e3af2344c56f0d4a3a9a2b7c56f0d363a422b7c56f0d2239ea2b7c56f0d1239922b7c3210ade394a190c30d064238f2186c261061a38a2130c30504c2385a017c00f001a089c02d83b5005d1a561f98a6a8b77209410085ba87db26ec341822910a21a7c1f6442f84521a54217441f84562a1c42d841e8d53245c35445fd97662e022b2cbb314dd15665d98a1088732ec455c40658bfa0192131c2630d710ad61318da1056a15946dc430584c60c142ac8da2883b107421c45678ace10e235ac5670d691c6680e902c8e2b406c8164713a03a40aa388d01b20551c067fc900a8dff3fe480446fd9f8e0d5237ccfa11f6d1bde7cf8fb68deb3e847da46ef9f3e3ed2376cf771f191bae7a78f648daf3d447b346d5866a3cea160ceb105811b0e75982c08d833a1c74d46bf9d0e3a7235ece5b1ce1002e0058e488d77002c72346b99b420c12131c6b904c635e235ccd751b190c0683e8300866f41ec1804313a0fa4202185d07b2101032e0658e3085cf032c717400b8196002c719427385ce3862065c6b906160cdc18980cb04e6378235cc2e71c391ade1738e1a860341fc1804253a0e2094a21cd06108711ad682f84388bb741742ed46b3a0b6176a20ed0390839159e81b841c8a9f40cc2a7435da0620d721aacfd506a90d467e9835088133f4420485671fb910262048fe88d633e44357cf7d0d5b3db4355cf570b5f3d042b5c2c31e590cd677e833486673bec19943119df20c422b4cef5061d0b0e1a485690ad63bcc1618f028ad715ac78845698ad23c7a160cec305810c1e760830685db3afc176456d9d760ba21a4c6a7069215b475c85af1d9115b62b68ed68d4f3a8c352ce8d0d3739dc348ce610d13393c2b7ce3906433894186c2611c250c166db82b484c315941308321061a37646da830484c3098470245659b3e15666ba8d888567342415943779a0e0aca180c3770602156484543018602424a1bbc3770aca156484445658602424220ec41d209a1594821441d883a415a2a7c54f20961594820454f883a41521aec35d2092159481f435d883a414a1aac3550ace3f821aac4091fd90d461a885671fbd0d462048fea866b0cd41a882c31e150d462b58f18866b15a4793433386660cd41618f08866b15ac78b43338ad23c92188c31106660b0c78343338ad63c52188c5691e450c3e187831105863c12188c56b1e250c3e2b48f2085830b0418785af1da10c3e2b68ede860f0d7418385af1d9d0c1e2b68edc85db0d5417685af1d990bb62b68eda85d30d4417485af1d950ba62b68ed885cf0b9c19a80cb1bba0c42173c2611c110ad615a8333061e0c1c6ed42b584c2381a159c2ed0a9e0acc17482b505ce15ba33fc77d17a1127624e8bde8cfb2a1c3b7884d0c5516ae7d18fa5097e16aa229cbdb08a6267c4e6425584aa2e445da467b97aa24142d1467997be16f42cf467795e215845ec453d800214f20aac22b0912056c0aa4537979e206c29b4525979e2c043bd87e28a3f08a428f44e796ee2f4c5bc849117bd112e1138524879f2f7c58f844b09cd021e11480a1010d0b3e00082d5090e0b3a004c009079d19d611483ec877f08a41df42cd859a2f3a339cdb30e9636c2338c6e7108e0b1a337c3e918220f8a336c70b18f21c42335ca2b191228ca13ecbd5084230cc13e466997a221dc63d8874814f029c09040c1845a030226ec4dd17bd199e44d8bd28ccb225c5e9466390e62f4232dc87117a1195e44c8bd28cab0004492465195422f72302c2550c09193e4658bd48c9b231c5ea4649845a1afa323c9cb17b5190e00082ce8c7b02945e586a68c7727345ed4639800619da31bc24b14f513062608bdc8c6b08ac0aa4633845e1e8a318c229010d0cee19d8bd68c5f089c017433986722f5a18ac005062913262648bdc898b13145ee44c389862f72263c4c717b9137e26f8bde8c5b139c5ef44e589ca2f7a271c4e317bd07360e68bce838f071c5e7407b800601ea0e1c1c3179d07260e48bce8397072c5e7462b84561d9211ac23517a508de11b8bd2847308e45e9436186c22f621a1c34317ad0d061a08bd6867b0cf45eb462995462f72313caa517b918963f08bce8c471f8c5e746218fba2f3a30fcaa717b9187612a8bb486d30da45ec435f86be2f6230dc009177d18664668bd48c2f21bc5e84615953a2f7208dc11b1799046608c8bcc8c2709f45ea427f84fe2f521cbc39717a9184639d8bcc8c1f08a433e460d8e7e2f32305c7351799182639e8bcc8c0f1cdc5e64603919e2f52300c739179917664648bd489f323145ea44f38012182a184c4f309f22fa2177c85f10c62cfa148c22b109e084c3b2878917a5032e18480cb1b76))) (q (ReplayFast.packedGroup 6 0x71a492c171055d248e095812d17d124860588220923f2f3c3bb8b010c411d66482875886ef403c38886b504a60ddc80b90270a9e1acc1fa8ba3112d247601e891b832a071244cc5f30e41103635883f3081a28ca3cac22f04451c065ed8b5b05c110ce5ed84330c8d1bfe5ea86d3174a17e237ec6c50c050dde1bb87948acf0ddc2b346d591321bf21aec37706b9102644c84088d6f0afc35b45698f5a15a2188c7ad06210cce3d683328d9f1eb436a42e7857e0b9a139c2bf04e5098615982bf04c1032e15f80ca85870acc15f87ad05850c3e15987ad057e0c3a174c2b3057e1eb41748f6e8b5f0acc15f85ae8adf0acc15f856f1d490c8615f82b306410c3615f82b306190c1615f82b30609095e15f82b304ad1af600586bc8d6b0ddc35a441d86ee10722a7c3770a9d17562ea87008d97175437f435191320d421aac8991f920d522f4c5d51fe9154e2ea8ff688cf1b2c367821e856317142a98467056217a427949198d961b3c15e491782da18d2489c6db137e28a2488c2fb07bd237646d88dc921f06740cf82188b4b16945ea490997ba088424782dd098523e65ea827f18420a0247ac1a703520862476c5ad1cba399a469caf715fa2faa23ccbcd0276197423c4537979e14dc325881b11a522d645b88b50445239e1f98a6317b20bf41ef48e3979a11ac08f82c5013e016c10c48dd920a1f0446848d5935e26c410f48d3991a12a23c1ca410f05233e5eb803b0e7d1006151890b046d0fe61fc840117d123365eb837300820d02465c67717bd0c9618f8325043123265ea819109c11d2e6d9874b1b61225638d8895043d231e5ea81a1118b0a7413f48c1979e19144748620917f407c43390208c272f5414f80c70c2522ee15982bf061a179421a48b994821b4451548b394fa2e7c5a348b186de0dc45f4465986f20bcc1b446418cb2190413648af908221245e98215053a0a02456cf3f17b23d847b188ab8ba23d1c453cf291e6522867ae8f5f0ba23ca42b6484390862f42280c50117bd22761f9835e912b2f745ab86bb926211ca005c2bf0d762274711889b112a002a44ec2e70015226e0fc8e0e8bab3fbc5468ff0857f37542ea8dd51bae226c15f8bd0913705845e745d597ba19fc6eb43778baa2f62159c89b0566194c1bb489b979e2f5c1bb804b056522667e687af1f95225e8418300912b09cc06548938db61a74307488d818e0654427487f832e21de2aa852690eb1794708487397be0bf4438c55509b921b65cf866a90d70a3c3df86168c17065430548699416140a14dc29b17bd219e55a8ab30445068e0d081a315d5115622a842c889b2f54063844c90cb087c134856290c70fcc53183e88ac71b7c32f826c8aaf158c2ab8af290c3087c3b7826917a2087c255829081ab03540698a2a90bf0bf422f83e890a71b6c36f821e909f016c3054839973e29f45a4460b807218ba0a6c14d0296182a308c61102b2182a41bcb770f9520d663b870a90631d1c3a48bea85c32f6c17087838d1e11d2219cc7908651ce63c18c770e7119d634e86748e732f4445187388f072f4445187750a511d9e10f82690f061d9a0d2c617034a198a3c6cbd111d21e32417c2f90c851ebe52b8bda812b02543d7482d9152098a3a7c59d0b351d363a7874d17d520ae5ab8bda904b205c3c38814901b16fc2cd480981261eba3d1cbd5053a1e8a403c81704450ef65ef816709de0ef2402cbd1114a1a3413142b59f063e5c7d6426397a2196c645866284af098c12b82b48f7f0a243df8bd090073d74400cf331e8d1fee3b882df91d20b7a0fcce3503f238da3fccfa3080a3e923fbcbcf04421cac01f87548feb172417e83df18be0faa3b3c2bd0ecd1fce5ef82af189a13923f8d00120251fb615e8b3e8f371e6c31247eb86160cda3f4ce35105638da3f2c5cb0b7a1f2a354ce5f1ccd11be3548a7082fb3e8c2378fa482f305f40bc863a830f2af455f8b3e82ff061c0bf863a830310cc0c084748fc70bec26e47e1852e0aa427547df841e084410c47dd852e09ea060c09701811e5e71a88251c6d1e565ef900f07a61c4480b90270f2d13ae27587948fb73a2445a8e8a8f9b0a341438be88f972d0c6628b408f9302941ef47b391421eca3dfc777179d1eee343821e8f6f18ac10f4767843e1d9c31547b3914e2faa3d8cf9b1f611ebe04486308f5b3bbc3ad8ef08f47068413b40d180ba03423d0c62102c6188a3cfcafb160a2faa3cec2ab15d51e6e64584a88f33401480b90268f2f1ad42a782530d660c2c1fa8336889b11345ea479589d22fa2226c28908991e4e45282228f231e943d4821e8f1f399c73e478d8ee2185a3c5c6830c1d1dfe5ea82771862184a333cbd30f0e228c33346018c1a31f4300477d979a1d0c34c86108d3f1a7c307477b8d1e23a438447658f561f1c2708bce8ec72f5414382930c251d5e46f87568ec32f3406f829f02311d7e5b58bda8ebb185c0bf85288eb70b845ed475991b21d5e3d388d08eab2f3c0e38c2703991d4e0d381a905ad064e0c982188ea3122424382188e7f0cf462383408e7b026c11a473b8d161d0c38641c18c4e070423947398eea196a39bc8d90f6a234239acbdb0d1a198c0c3863a8e6717042e78b3c893b1274241849717ba06365ac8b3e81a300e4068818d0c5d1cc617d86428e5f128424f82188e57) (q (ReplayFast.packedGroup 6 0x2f641b48c0705d52a4e4268851043d18ce3b888a3102e18ca548cbd90abe017c1af4a8f88a2254a543c7890c550ebe1d78bde94531b7c5144a459392142457843af8abe0eba22ec45d0a962f745808bce8e772914637873a950b028c23083de947b29f45cf8a3c9507065401745d59d6e23c475a40cb8baa032c53d8e2a8197032c7214a7b9c6a38dc61c8e2294f33dac7b489ad17b529de5e88b590c2d1ede38d87b694eb2f444248b5b0d1e058446d861694e71b3416346658f821992425ca7d17b91b766598a2e875f2f7c2df83ae8db3212c5e841f78db21b7410f41f383ee07cc5f44a7194fa0f445a44a6f8d0a183a536c013001e2f7c39785bf02da0aba535caf3192a2ba2131cbd116b621041314a67979a11840144a5b97be0a6c2af82fd14b3318c26f49dd97a22d6c474884d13b907e67088689179e38fc72081f91c4615aa20ccbd501a60a2413dcbd5083209ea52bcbdb148618ea3d4c1230f51294e0d2822294a309a44054a399f5a3ebc2e38f8f0d4d19865e788170ee6188a030c66100c22f32136c26d147123f65e688fd0e8e1832527c9a917b5292649b8432948f10ec5f44a458d161d0c3874a3d93521e72514c9b514c628a24aec3f312b928e60258bd6945b258c4b283c894472f542108c1d04fd1e765ab8a128d832c043ce46bf8d821afc7448e8b1d0239d461f8e72943f2f745ac8472943b259457546138426184a50dc011002e0b5c17b845f07bd284e59f8ca5168d1b2e36c86dd0579160e5e68d9b04b2095a2a9c58317bd0d561aa855286230d5436542ed85da0c42173c2e71c8517560658e448aa7154c2ea433588123ea47e0433386661eb419a8f3c93770ccc79c45e986663cda204c4090bd10d467e283509053038c4dd482797b605f441488270b5527262b08bde8d9303843648bcc8ac315845ec46e581c21b945e648f191e22f42371c0e10dc62f324e2c4ab1391266600a89c4818300840604895912a2f7246ec6c511b91cd639a8bd092b3117c1f9846b141e2f3234fc99f0d0e1a7a44cc9a31331002658e8008909f17ec44c46fd97aa241437e4479827211e23dfc0c5109d18865ef8bd905fa158426e428f85120a3c3df86208e731ce45e847658f821d92056c0ad17ad112e32f844a8a0b407c810850512b109de13b8bd48c17033c3054a118422038c1cf8086890f121c1cd82fb0a691cfe39f8bd68d131adc34446a18d0a1a841df4a0f94821b1c5174a07979a025c08f4a01845608624afc83f12bd26964d28bd293ff25944b1821e90c321845e849fd887e0af229dc5410a762fa24f6cb5b168502ee05d8be893cb212459f49e396ee0e0c5ef49dd8ed6185a4eac6d313a3240442a8756939f125c5ef49cd9f860d421d6ca8b0759272e02e862e938f037c4e349c9843e09a43c4883d1365271e070837a938b1cbc41749c394fa2d5c5a3483793462d6c42088369337268c4cd49bb81ca08624dcc653067526de5e78645123d26ce3b7862a934b0a7c1c149a196ca18724cdc2bd13312036109880c93332d6c4cbc841129126562fa85f312d5264e24984950431050e5e881430c2d136e26d8bdc92bf1a1c4af499188ca10b24c7c0e30c6126365e6829f01be119408f437b94820dea4c5c0d701b608624c4cbcd023e30140904987895612f236ac6d50d95261617e8bde86430c34190843503f2388a4c1ca41145d103e5e6811f180e103a4c0cfad12ff17a47df840892fb1c34637870e900f206c403497b8362088a09acdb31b6204d43a58bcc856f258c15b497997aa176432682a3194608da2fac5f5175e2f524bbca41146919965ea84f91906186232bc657192219923afc75f17a125d65ef84ef02d21fca4b9c83f0d421e2a4b8cbcd053e047a4b7c6cd0d0620fc4af496d8322065410c44db8eee2c042394143993a136a09fc4eb027e050c24740af815e088244bcbd31ce6173473e8e928f331b3c75686eb060e102c19986ef1e6e1b547a586cb1ec21c447ba86b51f0e094c7cd88971f620fd47e186b306a2153c2a9879892d728cc6428a288f072d6c3c149698f062f6a32ac2bd12c61952004c915001103061c480c092c3258c4d98a2a92bf26dc350860e864f06a400683270076256a184c12b025a0c241c445ad9d3216b47398e7c92bb2f6418d82d284ef09fc60c827686c72f641758c4b06c50fc61f88bcc92b70864245862e92b313f45f4495793521ea65208a2a88971ea4225449197a6172424847799d1222d47454477979e0a240e3420797ae14c423b42038406081c5f4416182c21de45e74955813e18c24a9c44717d125462a990048cdf0bf4337494f82da1fca4a6c68b044513fe27f8bde92971ba4373821e8237046460b811a92932ddc5a443e587ca312c1f1494780aa029a4a1c8db0d1e1c224a0c8670006088249fc481145d24f600183ff044124ee4248bd088ef2f5c18d8476927305ac26e4935940a088a499c63509a2131a2c5cbdf02ca18d403ec07d055d02b605680af0b1524be5ac8b48925b02943c5492b97a608e460782348cff0a8c480867f17a5210e02082208cff028c11842c5858a012408c416182c219fc5ee453f97ae011429f833a8d3f1b6c34f4215908608545e94209979a049c04c811e840338d471b820104120882494c46b124f028c1ef449b8e86126a03cc1c500f2) (ReplayFast.packedGroup 6 0x17447944bad8ada1a925d3c83d107e087a5d1cbd7087a0cea5cdcb9f075527965ad89e491533a244548e8a8f1b05843d0473597a223a43c6873504452aa65d08aa897332e7c4ff8956972f2a945e94b93969a1f2a336c64b0e8a19b2315c7890c5519865e787ab160219825c7cbeb11ef23dc59b4299899213143af8298971b2f542fcc8450bf12e2e5d4890111a1146e49180fe8a331ddc0a144a9979e206c32584a88a2b27145e841d197ba2d9c49b81d1081114265ec851b0a2e145428c850910ee2f7a528ca5113892dc67118b7097130574386426597a21a3c132425f96ce097a401cf3f17b22f5c79585d110052e1e3de878913652e16520870896e316bc5b84b8397aa2e842fc41d183a2187a45dc41d0bb622ea5c0c7f904422de67d183ff1f492dc621a887501c1228679f8bd91e6a3d1c450493d9f463e943fc893d02f919d6342867490d31a2c4344b6b926211d22e7c5cf0b7e2d1a59dcb3b17ad2da624d84790cba31f4306417593fe058e5318a3482b30564387815302c6203a0acc15902ea203a523ca47037e126a3f6cb9f0d9a1fb22b2c56512892d965ad8bd096c32e7c1df87ec967719b40258b3b0e192d7e0df817f04451d3e4fe84030c7509fe13f8bd48b6316c43a7427f850a0a4c13f473996ce1ce2587c83f0ce929e649889688fbb2f5414287dc8c5f2f5c01e862f06a60cfa45dc25307ea1faa359c6b307e91e663b08cb30f3102ee19d833f016602ea3ccca41133e1e622cec59d0b422fa23ccc6c714c628c23b0c99f14c6283a09acb0f02690c8653c87610f31038658780e106410ace53c8b0f01c20aca1bbc76106ed1bb658780e111751a9653c86a48bab29e4376440b94f2102a130c0e104c10b0e0708b0f05850c3e53c8b0f01c2175418745af81c216ba2b7c0e1161e15ba12bc0e104ad10d6587843480172c3c0058e591ce1094e3b0825287eb1d841fa4b5d94f23dca5aacb0f1cad2d3e5878e54956329e47ba426784ce2ac20c1c1bf0305294632f8a508f27228c3c94b4194822ea43698a2a967b00f40174b3b8f5e0cea59cc15b0c69037601e80dd005d2ac633186690ebe2ac2503ca41037d0a660b0861682630a640988a06966f2ea436988d085d32c3c53c80e11e7e0ba233fc4ff045a219a2bcc5790cfd2cc658087b515d52cbe4d48720965b1dbc50f4b2b97a22ea40638bcd10922372591cbcf008a2c8a594cb5913c92c9e6288338964b0fcc53183e096472f3c0ad8b218a8a0712058c0b101020882057c90310761cda018c069006202ba58fc3790e7d11a623484f282cb0f3c576415782ca055c31a4b1997ae151419c4b17935227b258ac46d17ad1d865ef906b0b9641b235ecb0f1cae1af22d6ce830b59139e5e68465053e1d8402d82190fbe139a589c1710b961fca454c8a904922f4a0c1c6170306198a588cbdb133e290431d4b0f9c96085472648ed97a639d474088ec961b17ec2f98b469617254480b419b80960cea0c9c19b0325194e34d8568840f2f5c1108041040d012e329804b179d2c2610c848b070a021a1f3c3e7182a0fa239ec5c10e7904d607085e5179e080409a8320960f3a241228e8a960721245ea80d303160a24457430d97aa0a7c06f877e860b03845e68d9b0e960c3212cc30501c335c46b9825901c22f3236cce691cfa2ad210ac2150db22f5257fc1230cd52a960518aa495f317a47a54af58432211e05083de908b2114423821e8a072f6c2818cb70c8d0c1618282570e963672308c38d13ae277c3084aef95e232cc577493997be1cbc17e893895cb1d6c3c1402d805a00c419f4a478e1e1c344be804b11e207124fec431148d246e45c89fc80732f3c01c891a95c72d6c42087e48f2b0ffc502879495bb17243f283c917a52b6e05280a3077e2f4a493c5c9124d2b5e17e85c9125117e65ea88db0bf12b461768e931d511f262cc858f08411cce549878b0e661f22529cad11679274e0b081c48813290420447838f062f6a2ebc5d714a51eb60ad84c088131a3c4e9434997b61a3c56a42bf82da0552159c5d508120afc3d682b306923f02176c5d505d915a62ea8568860f175418346c38baa1b0a160c5d505810b0e2ea82c285d317541744ad597b62d6c23a441b8836108c1ef4ad199422d1a565c491041e2f4a3cac7950441117622e8bd693bb2f4434789dc80ef2f7c17e867900ee1372563cbcd1293028c4b847998baa39b435f8e8105821aa43cc4037936a252201ac035006e0f7a560c3e9009e0f7a55fc5bd0b962d12456cf4d11590eae4d483aa9577236c46849b3950226ca2e3c5c71f1d1aa674b85ad0b9a1aa255ccbcd00be03fa280c7f902fa000c24744ff89fe140411048c78d6210f451589a917b522d645a8bd08f472f544638c190f4520ce71a88331c6d2ad674a8e5d0d212506280894092f71e844bd8622956305842604aaf91e2288a0b0c16117a125365e8868710a2185a074c94d17b5019603280e8955b201c3bb82b895572e94554c8490eb1250627f894080eb2f4c14f823700ea08c2553cbdf10e21554524c0770c5925364a6838e93eb2f6c4fa8a48954b0a7c118487190e22f7a3b6c111022e1e943b687890f6d2a8e03382369543025c2074a9f96b62a4c5a4407d97be05a403e4a29973e25945144a9d82e20e62163c851058d232e2aa88ca952b)))) (q (q (ReplayFast.packedGroup 6 0x2f34052864f12220f8431d858b080a0ffc25b47db97a22f7c2428bdd093e2a345e98bd5179e27243ed87c712da08a445082ba8fb72f5c347848517ba2f543f588a114822e7c43689590fb522864b2896313891fae1148b0f0e5e193c5e647db979a193c26b475597ae01142288549068d1c7634384748e332f5c22f885f06322f1c5208ac111760882264c4c917b9190e08b8c068c6b2f443478a4102861bc451544c98992309c2614435886a0e8c18b8642886b2f443478bd512da193c61483650c6a2d6c511816108691a6e5ea80c7008a2a0c614821b1191193e06d8b3c8c7b242c60d8b6712d224c452845fb8bf6193a301c8db188217ee64d86028bb72e844f245158bf617cc5ad8b3e85872f6479f88a10586145220ecc0f17990fd65b38bdc839b1d540e6816108e5046e08d8bcc86bb14d441442b580862c62122cfb91f1e1a4455a8ea905da200c5ae8f891f361be435786d5139a254480b8719204e153c20e82530fd60fd42ed835d2046404c800897f1472319c2b4869b1d123a2c3ed8245127a3de415a43e7880a18ea0f6cd871c222f3c5e68d9b0e960382075cbd7179e0cfc4ac834b1582211c1bc8c6100f102e62c18bcd17aa2f4c1098bd9179e0a245cf8bd717a21a3c52089590d8e19ac4b28963152602e45ec8b9f12b229045e8868f1e56384413980cb0d7a2d5472e8e6b0d7e3a8416086cf1e7e2f5c2e886eb03f22d3c4768ead060e17a47a58f611562175473a8e671cfa3ee45ea8b5b17a63e3c5e7902f01e616342c785dd17820f9c5ea8bd304262f645e7828917ae01147508e1101f203ac7bc81bf08f6021c7c3896d1f360e5c37c81ed05261b542b5871117623aa4176880316ba3e0c3578f97139a254480b90270a9e1074129831306020fd42ed835d2046404c800897f1f5a3e8c2018c0487cf2ed41a58353108e1ccc3058a01173102e61f383a5074611ec4b687c904ee09fc62e8c5b01d603dc05c854904562ed44a989ff0696100c5df43e797ae01144e4863d17ae01145ea89c908a203e4075847b010e13843bf87630f8e25b407b884b05ee0f9c05d463d976a0cec1a5845d0e6630c21f3c40307cd05ee0bd863c841b074c106871d0d2931860c8819518c225b262fc03d067d2ec673a8e93156a317c3bc435b9d123a2c3bc8249048a16da014cbcd0146256420782db0052019c1ad822107c222ee1ff863a8b47240c2d1454788be0c645d8442797ae109c20a8c3f0676012c3844283850a0a0a28acb5d1f1228e47cd897f0df21abc80086d5139a404c38888ba886b23c40a1408d853e170404682db00b60d6c1c28928826b1b343688514800b361c7088547086a001409a4c679e562f5c5ec8f3f0ba22eb2631c21b043a2f5c1da8c0918c20d924adcbd7008a259c2c98bd906a630244ad8c61870a2f0262fc7e9086931765eb804509c203ac1a345d797a220fc36685d717132e243844b3b8d1e1d1c4728b3a96432f3c1448b2098b72f5424584e097cf17245ec897501b32f3405184610b922f6417e8a1b15ea036402d832f17ce029a5dfcbbf07c1316622e83d68a37146c5e64c0388c2300a62bcfa31f4a0fee1fd840317d10dde1a8837680e701cc3f94b21979e01145904c55879219d413447bf8b0609643df8d8683db07b47114141828204fa629c32f1119313e54483c90cea0af21bbc95106ed133626784cd09de2482625c297050124765e785451239312623084d6985f06540c882d7185e25b2448cead060d220e44188910f95311680f84ff2041310e0ca819115e9310641d88db0c9d1e56202879489af16f426b8c250e5d30fe5eb8045174524462de8219070a244261cce3f169d0d1e1a3833a986b2bb46608ae89813033c6044c31895609a4578484b88ba15144258af0985f0c9439845479b0e38445e7843501c21e5c2a3498788ba15144c38bdc9857064415f4af585ae2bd23ceca7d0f3930a61da8c16984b0e946014c238132308620283e0983f16ec71b4847874a211a60ec9c518371a1c4494c1983fa22c260bc3851332086260acf5d16b9304e5ad8851167d30460228476981f0ab416d4347868e0ce2606c56b0869302e12b86751b390f96026806b07c930265eb831d0c5d3016602895397ae22c44a94c078d9a1ea24a9c9531769301605c80ba912720fc44942039f463e945c0840307f6080a18ac36d0629300e04f83de91772544811901706ba409c2a788ba980303644aa4a9b886a39a254bca9b152e11d25fdc4350d212fe622e8aec97ef3e8c7d287f90f292fd61ae85db07e92fce79a8f468f2b282c3ca4bf18d16282c23d4bef9eba2d747c14bed91422d720bccbcd0e8605e43064be786ce00c41f0408d8b82262c05183a3178202341ef46659202199248ec91d179d0c867bc832097cb2d5c5a44be39d520bb25f0c22106f20c525e5c4351cd239f2490c3e9158224825e4c2f707bd2f1e5eb804306e60cfa5e2c0a300e92f0e54983aa976b2ed45eb406380c2018a5e0c2f70c852efe052851e977b2b041bc4bbb97ae0c64317803d082e0cea5dcc9fd08592ede4018b5c976b0d0c60183409767407c33f902094733e147cb8a391ef1262604c8988805f00ec0174bb1873a10f4069842c8237028c08d46a5848208da2d2c965108907de0fb82e9920a169464f85d885870b0c17486a5175f) (q (ReplayFast.packedGroup 6 0x2f644018319178e2d745c08f830d5e3e5c1888fad06ed042e5e78bd70a8a0a2461f8b23064903de5e88bdf1d42001401e80eb17a603dc0028a3d17a503de5e78bd717ba151422b8bd10d1e2d6c5718bd905fa1c62075cbd317ae21045e78a3d173e2f741d5854508ae2f3c5eb8bd3147a2f742a283d3173e0eb47fe8fb91e56403c4208e7320b23e3c708827301962d5435e902f1482246c4b389ff17b23cfc60585d1178e07e45c08b4f0641037617e8bbc807b00145e98bd116b621045468b9f167d00165e78005007a03ac5ef8bd116b61a3c5ec8bd5073a17cc4068bd7042616f417e85510aba117c42f83191582211c05e873118c209fc06e89fd02ae0de45da40eb807a2f5410980050be62f3c5ef84a1093e20a43bf829301ee2f442428bdd16ce2f5c1ce85bd0d1e2f6406ec8290aa2117c42f831914821d3c216403d979e2f7c0028bd917a20e742de885f0abe0bf45ea85f313922f5c18c80dd17ae1a3c18c845f0b7a0e7417e8ac110be2f4c07585f30a8e1a3c587890b073a16f442f848517ba290431e86c716ce20fc23d8a070f0e09a4505803c81d703ac5e9868f161e20fc4508269173e30d2075cbdd0a8a115c5e3837904420ecc5da83ff0ebe295a06ecbcd01be300c391843b086203ac2de839d05fa300c24f8c4912da0372075c731185e1f7432785d306ca02f42cd40b98b3a1322036c65d0c1900f60ac8222800b03ac5eb8bd500da084c5ef85bd179e2f6417e80b917b22f540368bdf0b7a2f445e7803d173e001201ecbdd090a25d45ad8b9f0d1e29045eb8545090a0bf410985bd12b219ac423896718c20afc614803d067e0de404d8c210c7502e65e680a3053e11ac56b8c250efe0e8c06d898b09ae05b421a8490800b2f7c5ec82fd17ae2f5403682130b7a2f445e7868f14822564335884712ce001424289750a8a318415f8c17007a0cfc1bc809b184211ea002cf3f1c2209cc0658b551cba39ac7508f2b17ae2f642e88bdf0b7a01b45e8868f14820bf42af8e231c56256426a8b4f0cd6259441f8c1d11da3ab418385e91e963d845588e671cea39f44b388470aba15440758bd50426403c5e7902f1ff602e479f8e1104e6032c35e8b551cd61afc75082c11e561b3c5eb8bd90ba21bac2ea8e75148219ac4b382fd0b7a2564423855f1c462f541098bcf09b2132c24f84a10e5e2a9480f896d0f7e366c62d856b000a091205ccc6104fe09340e8875512a6042c2828a7d017107466c38ffb1e7e384413980cb0d7a2d5472e8e6b0d7e3a841608f2b0d9e2f5c5ec85d10dd62f7c2de806d17a21a3c52082fd0abe388c715895909aa2d3c3358965107e30744768ead060e17a47a58f61156217547338e751cfa259c3a580eb17aa084c7dc900f1f1e2f3c4e4902f1b3607b436c8ea905da2a4c53e82650006006400e8bc7040211742b781d1186215a43bc850b117e0b0a132ce7517b2256417e85bd048a407c62284d10136099439e424d8426028c14f8ad70c9e0932132c06b07c10936248838481e7029447340eb8bea2f5c5ea806d04262f7c2de8bd1179e2f6417e8959108e0fd45ef8bd905fa01b42de85f512b2211c5208bd50bba03cc5eb8213179e19ac4b3824d148217d433586c717b201b45ea896312ca259c5ef82fd0b7a17d44ac884717ae2f445e789c90b1a2a4c53e858f0e6627fc134822b04ca212c61488f1007a03aa126cbdd090a25d42a28c61057e30a4317803d04ba0934075833f0aea0dbc1bc84c909d6026c268824104790fd65e680a3053e2b5c1d1858912da1334327838509221fac1fa44d583f238fc2c187970fd2028c238847a899b2f7424285450c9e22ec614406d80da2f621facbd1148217d45158135107d01b65eb8bdf17aa2f445e789c90abe1f6c03687c7032206546148385173e08a417e8bd717a616f45e78a4112b230945608bcd0cd6259c45089ff17ba13542a2806108ae2c52036c7db17be2f5c5e98bd517a22f3c036804507ea175c266869b179a2e7c4ad469b85fa16f434d86f188d63092266c6f117ae2f3c2a28c6309991bc64508bdc8baf08a434d8c1b17990fd65eb806d17aa1f6c5e98bdf0bea0fd45ea8c3d179e1d541448bdf17ae15742a882fd0b7a2f444b384cd17ba2284114868711262f34235864f018e30a41cb8157052e254c2c783e91582175a1facbcf008a0a2417e85bd17a21a3c5208959117228ac33586cd0de22f344c3864f184a0714614816116460fd40a1495b97ae272460d866b0d620d1c22e89870f8a2bb22ebc3fd096d13364b38bd7179e011414485451646256c604859300f20e14066809506f101b63ed8bd117a62f5c5ef82fd0b7a2f545e789c9148213342eb8b9f10da10fc4ac88b912362f344c38ae90c9e30941348c29086a20fc268806d0989175e5e88bd317ae290434782fd0b7a2f545e789651966258c4ac8b5b0bae21045ad896319662594520868f183631543638c4f13fe1d9c4258a8702c2291a2ebcbcd0c9e3094614822b0436087c51188f1037e175a266ca4105fa2f5c2de85f5187a25644b485f512b22f5c4b387eb17ba15145e385770b1e13342644969917228ac33586cd179a261c3278c25185208ac10f883f17ba22ee0aa815b09a2131241fcb67126225a23f5c9670bea256461e8a410d1e0bf42de8b67114208a441f8b0f14e6) (ReplayFast.packedGroup 6 0xb4059827517a210ac05e40b3816617cc5e7802d17a21a3c4e485f514821f0446d86d3084e2fe4061c6d312ca258c5c640bf828a04dc07440b397ae00b45ef80050bea2f3c5a0876114821b4c5ec896712ca258c1bd8bd111b6211405e85dd01661a3c5208b6704be27fc53989d90c7502ce5ee8485016601140258942805b00b45ec40bb983e38d2016c02d17a102d64b68396810b407c4a09020805b2f5461e802c81072ddc41c402d97be09bc5eb8bd5179e2f34212825d0be617741338551189a15740028a41005a2f5452085f30bea25bc05c402d97a616fc14f802d14da08ac0c8816d049a245c1cb823907e6020c0db81b901860d1c05d8be906b202d4053402d97a62f345eb829717a62f342fa8c4d13922f5c61482290716027426881690706103c033808506f22ed405a85d3017e03bc23e8be1096e00b4206845d12c6259461884c8852f046404e83b4817322644cd89650ad102ce5eb8bdd0a8a115c5e685510aba0d1c19f80b3069e0d4c1bc82c50fc20a5c05c426f97aa17cc3cc800484bb2f440028bdf04ce313412e8bdf000a1b944af8bd50be617d45eb826f179e29043b08a2b179a228406b84cc84bb2f5c5e985bf17aa0974372826f0be617d45e78a410ec20dec5158bcd07e6259c21284790b1605b41188107012e11b223cc0d71851099e5ef84d9000a2f5c5e785fd17a216345ea84a1093e20a43bf82a3173e12145ee8a8d113207e42fc8b35179a1a7c53186c702ea1df423c8111026614143088223126e099a2fecbd117aa00145ef8b9f09b22a345eb8bcf113217e43cc8bcc806f2e7c51680368bf7197440745f997a60a7c212838b0e5d0e9e1d3882e8baf086c1b28391105d003e009800f1271175608a812f0ca916960878642866704cc42b876c864f0044007832685830b0419945a38d861b3a189c2c10d9d094e12983128617094c185459d956217522cdcab11f11160e5588f8685cf0b9c5aa40cb81962d52183ceaf060d16067208b4e8af3172c5ef4575837e1cd22b7cbe717bd15a6662891a8a8f1f7c584450b974229c2283c9ff10c914165498766848b09145ea44d78b462f521a5c34b17a9135639e8bd2899f1b8455544cb8c262f52060c0111331007e00f80c0875323bc1d444919356306a21dc5fb17a9031641e8b86805f0314017443588ba2912214ca3917b502c603580b0884b0654327420b841615a2046c2130119105e48085fa87eb2f340948946877f027410c425f84be2f421d4ca5513410dde480883b11a10136118804d047104c60988bcc86bb2f3409d8b68869720ec301432181be2f345eb8429084a105c0ba8bb517b208ac1a5835c85db1b34368821e85d31a6432441f996b62e7c44c8b4917a6214442681f902ea2f3208cc35706b20462171c3a9074e0b0e4b6827884cf2d9c204424d839609344ca426597aa0a7c109877e849b1b344ff420b9cba15ba0fccbd50be607e2102ca6310a6072a0baca410d8e05d20fcc213061907de4ed8b1083db0c5c5e041cb8dba28c20e4c1cb17fa07220d2c45f0fe905760fc8b4e80533d7c5ae4005800a2ea45eb800517be00a45e885db14fa2a345e78bdd0a8a21245ad87cb0fca0eb434788db123229d41338617034a0b8c0ed87810bfa1f04468858104162df2014cbd702ba2f745e88bdf000a055401481ed109208120f6c1ed17a200140fb8bd2848b1b14174420597a2236c3478bcf17ba15141ce85bd0532133c54288dd179907de41d88db12022cda0f6c7c1000905765e88bdf000a00a40ae8bd7179e01145ec8bd7087a0e742de89c905fa117c1a383df08ba1f040528677186a2a0453f81ed0ce222820f6cbd315ae2f340fb81d18be6151a0aec02917be00145e888db0d1e1b4c520870d0e1207440ae8a4117a2236c3478b671076060a0e8cbd317b20e744e48ad7107e2f343e088dd0b4a30d2014c02917a202f40024155951a12142ed40bd97521b4c5a0896512c617e2014c02917b102364b685fe80532f7c0aa800517a207445a080bd12ce25944b18029108a02320e8c00517be1f040aa8ba917a2272461a896712ca258c4228b2f011b084c3e085c91752236c4ac88dd166e2f342bc808c82ab00145e880bd17a503ae5e7828903222c8a05ec83b11b61b4c3e08b8a807b02f45f44005807a00145ef80eb179d042e521834881ef08643ef891681d72f5c5e88bd5173e03dc0758b9f075a29044e48b2f10a227fc61a826912620d22075cbdd00522f645eb84870a8a172417e895918862eec3ef82bf15e900a65ec8b9f075a290434785c916b60bf44ac80eb042a21444ff8b9910da1b940148bcc81d72e7c1d68a410d1e2d6c3e580eb07562e645178a8914e6081405283e105ca18ec50489450bfa2df2014c0a3053e01d401489a481ef2f445cf83ad14821a3c2e48b5b1106210451e8a13077e2d843e580eb17ba2a344ff82271172220451a8545090e141c1f987df02c2131426784d115ea310c0aa40eb8da21fb201ecbd11cba2f7c7508005007a03ac5e985cd1c2209cc0658b551cd639cc7408e971d5a0c1c79585e917ae1af435f82c106662f547c78bcf01ee0e7c7bc8c2f0216001451e8bd282172f747fe83d30a8a042c22b8d8704b207e45a78e67112e3aa41768f33115a3d3455886d70baa3e1c7cd86f917ae151482c8f8f205e))) (q (ReplayFast.packedGroup 6 0x1df45ee452b91b62f42178c2f117b1132618d852a88f313245ea4297852e2f521b1c36317b1051e41d847881d303a45ea40bd817a2f5205fc147017d20be29c884a842f128410b8916905b2d1465e8b3e8caf195c5e944f989f22f52167c317059d17561d2821d019a0252251c3a30945034619780d0874f127c1d34561937a17520aec56102b900765ea821304fd006600e80190401208e2e483e089972f5442488db0995208614a8b5b108220b2406c9bf0f15200e3ad80048feb1d6c56a47ed97ae0c645ec402b86d200ac1af47db979a028c533404397ae010c3ed47eb94fa2ca20c1cb8903050f261e4862a88ff1d6c23f8bda8fbb2f443bb8a9311d229da3edc3730e7d1f0e3e18bd88ee71dcc15c47c381ba0bf41b447bf93922bc23b3cb710ecd1eee479861c8f5b2e8446e479797be18b461684e28bff21245ac8b4482830cb45ec413f8fbe17fa09ec13f028204f4247452f979e2f443bb884111e214bc3d087928ae7120c2fb832d0ae5013e035804f047917661c48243124513e62ec8c9f09f11e165808bcf008a2f5a3c1cbd90abe017c29e8a908f0329f4598477d8eee2d6431342cf85f20b3a169cbd908be0b4a3bac31b17b11db600b8011070a17041ef4769832e1f0c5ea47679c462f3c70785e5181906c652484dc835b06c40d682b888b72f7c2df894e856b2f5c1b982b4825b2f34096845b023d02ae5eb8bd901560db42c9466797be199c11043b397ba088416e83b28ebf3ebc4bf471b909224ba220c71b17a100ce01984408eab08841bc82f315291d3e4d48a0e8e7b2f543e0867a8e6b1ddc50f4733930a0f7a391cbdb13521e0a38dc5f1069d10ae3d68bdc84832f34093842a803f007c120824717d114f662883608947128c29e471993fe2bfa386c90f13951c2673388ed1d061aa205acbd5051202d228ccbd111d2146237ec68f14821c3237cc06105a51b9e2e483ea8dbb0b5c493432982220ca236cc45f0d9f0bf456046c386322f5a35ecb0115d5001e50183fb1412001a350c76f0f751a6e5e68127131107260e48bce8d2f0eec5cf8b3e840308042f28bce8cd314e443f45738a6621fa00dc019003600742b94667891e0bcc316466588be015c02e82d7124119565ab86548ae32f4c0b785708cab1c6c59f4163933e058a057c6e1015d193e1e88b3e849b0e6c126458b8142162a178c36d05e1193620586ee8a5714ac1b885928c8723643bb86228c831a3443c42f185e20da231eca4d07a918d649884da8c630bcc11041af97a21dc431181af0cd118be4248ba50755186e5ee8b0114fa11ca30cc4fd09ee2fa230bc3f308ca0f72309c84913d90f961f28220847f08fc458461184420de402b836a8c071b9c4af407797be16f403b42ad979a017c15684d88bfb2ea44ff8a348bf3190410f45d797be16f443945b98b7211a22c5cbd30b7e05bc11845618d12179461c400f97be16f40074517979a049c550450b97be059c27787f2815702440558a9489b32f34235811a86c7015c1b98362885b117c21644cb8c9a321c30c44c991b61b4c32644079d260c1a194c7850ed21eda171c25905c502e605c8bdf0abe2f62190cf610b390b8e3448c3884bb30445e7424d86522f020fccbd7063a317a05cc9a917be2f4c203850909922f742658485179e2f4405c81f912de1a3c520824d0ac22e7c5b28841069e266c190847902221f14368817517b22f3412e877f05460b8c0ac838e88f324043e08478899b29845bd890d0c350e9e19483a689972f4c203883717a113260858a3c8173101c5e98bd1173e1a8452080b888fb2bcc1eb87c50579101e284800486031a5c203425384a60c020fccbcf005a11f40fc8bd888fb2f4c5e887c11076240423cc8db166d10ae04c81208853085c15f435d82720d721a8cfad06a1109e21483508217142408540c9819226421dbc9bb1e950d667d7835085c72f4c3c388a305c50cde1c28954800f001c5f540b7858a088a01ec0b7007906163ba818486170c2c19b434f97aa212446d86fe868f170442342e3880e31fc33342c59042208c5f5429791b61bf213ac2570ad509be7b0858284bb2f5c5ea821b043a0c945ef8bcf04ba10942eb4267813a18c212fcbd503162312085cb9f021507e65ea80d317ae10f40fc410b979e042c5eb8045000a099c12f843d17b22f5c4e483470f82212a133cbd917aa2f5c08589c9000a00b45e78267087a034c0fc426797a22d9c5e78bd5051201143cc8bcd09962f4c062896f13fe22e461a8635130e1f1c4e941f986322ed41a78353085a182c171410b800a07e412f8a7d17ae27245e78bd906321f044258af117a2236c347884914ee2a64085833b009629041db425f96ae27245a08a410da625944b183dd0a160f445308a5d16da279c53787c11862234c46b88f683f3001453e8bd1113200b45e98bd504262f3c5ab825f061a2f341f681f90f7a05d20fcca7d13922bc457b8afd179e2d5c5e8825f17b22f545eb884b063200b4002889917a6084c1868bcd0d1e290423d89f30d8e07e459d83c084bf2f54002889917a61a3c0168bcf0f3229045e682650d92271c515896112ca2a7c4eb8b1084bb2f7c24f8bd517ae2f3c212836504cd00b628b802c849b145c01641b980aa01ea0dbcf9d1f6103a64248919170502f641d86648167298c37081ca805b) (q (ReplayFast.packedGroup 6 0x289c2be859101922f441098bd312c625945108a270b32161c10a8a7d16b2271401b8bdf05fa117c49683de8b232f742c88bd104262f4c2cc8587042a117c4b9878b014a1cca2c8c2bd13fe09a414881d502c22f3c2a28ae5098103262cc859117ae289410a89670b6e10f4064867b17990ebe5ef82f9075d16de5ea85b68e1f2bac4b3826a8ceb216433a46ed94ba2172174c31b03420ba2371c015002630022ebc9cf0bad1b0e5ef816909de0aba15fc7df057e0862327c8350e1d189610a829717a1183e4e4806104d5047e5e68461023d07563c483b082770284410823c826f04ec09b813903ae07544a08ab68bff052445a45639f46280c7d245438eb6066a133c7df04cd11fe4d1861287a32f3c58082b886bf3cfc5ec86d70dd62ebc2f442d18252015409242bb97b211ac5ef82fd0f062f5a135cbd908be0b42106cbdb16ca18ea0bdcb6f1725054616a847f17b904363e289650ac5041e71185e511fd039e0df817f100d01960a781510c49018e4b387ed12ad00d64df860e804b1bb4348400180022f7a00bc8d711c22faa000cba9002e00940008b2b02f62f744e485550f8230d44b283d10b6d005e0328035041a009459582fd02f62f743da83f301ce005c18b8bd6802f29f400b8011002a1b8c015835f00c6041c5ed856b1352193c4ab406380220054031406585fa1ed41f980650f5a2f42032cbcd0f062f5a01ac17b17ba17245e985bd0af2150c5e84025804a259c37186c312ae2f6a012c02501be2f343d68bd0804b05ec5ee87b5004a27242aa8a7d0f820aec4b1896514320f440328b3f17a208343da83f304d61eb40a388b7179900960bd8bdd14fa00942bc85bd0bfe2f42012c2fd0f6a0fcc015882b041a0bf426e87b507e600d45958025179a262c1698bd3028e2f42073c0df179a1eb45e8406596b22f42012c89d004a04340f4806380c601940734915965a2f723b6cbdf05e613b43cb46d78dae3cfc7a5456b84320e145e442f788d6028c17b876c88f309642b54127975211e204cc12701320492481c99f12ed23fe7158c388c3f187c5ee48f7978a2f4a479c2570d8e367212fc21304bd237e14982a117d123765e68461129122164078885102110ee5ea89030875003e5ef855f001d13d618d84f4829b04545e6890b0a0e298c0a64639903618e245bc0db01ae2f4c45b80a302da2442468ce811d2d216e47f891517d5009e5ec82fd0b7a00d401346338f0e18ca415cbdf02f62f7442d80df01b6035c3978a4f17422a34371864f12ae2f6a327cba112c62594327882a90b72f343d68bd0804f12843978027004a0d7a1b3cbd906ce0d844e4885a8f032e843c048c588be0bc234bc9650d2d230e4b38892917f2f6c35889a9145d072e07e8a4112ca048c0e548b797a617045cb43ef96020fba43bc9a91482072a42eca3b0395216e4b3831b18691ed63da8bcd0f5a2f423dac6e301be2f6c52089a903951e164d586748e871e1422e874317ad0836106884917a108363da8ba910b62f6c0bd8bdd1976031c1068bd090b7271c5ed47b5979a2ea446e8bd08f5f1ed459b477980aa0d823a1cb270e851a2e0b8804c838b1a2c0e2474388ba1e1419d470b974a2bf44708a4b16a21872314cb1b15ee2bba30fc61f191e18a2300c7770fcd023e3008bcc804f023c01382188b6f2f445ed89a916b6060a2adcb070b6e1de20bdc17b17b513d6298887688df0fb415e42e98a62156c293404b86861ebc5eb833f0096164c38542d993ee2c42138c531049f1424293420d96ce060a0e2c74313f20ba20bdcb2b02f62f3c53a8a4104e21b8c1278bd70a8a0714025894317a105ee3718b2b148226a416c8bcd01be2e944ab84f507ba237c3d389d111a205ec4ee8b9882f729bc34289eb12fa0834237817a89eb217442d89fe85b3237c3da890512760b62184c30909ea13ec49147e39c6e38d47448e8b115222dc2dd447785fa2f7a01fc2210e5600fc23b458b8b162f4a3c8c7e317bd18ae3c8862a8e1b22a4386467b97aa1f0433d454d97be1534274879691772f7c2aa84970cf122b64c98219070a0e4e16a8bc0804716f41c940218042008c5ec831b06f20bcc2aa8a94912f2f7424284eb098d1c362e6877917a6000c58382208ba7033c01d870c8b73179c2dc410992c625945e14105821204142e985b88c0b0a3430244c597aa065420c448997ba056c24484c484bb2f3c0c5825c8f372f3c3d588070f35198e5e88b5b0d1e198a08dc29f0235195610d8b3881ff26bc32a405380a603fa449cbd908d60bf4548488397ba1ddc58081c091030294351823490cb2f7c2df848512e9196632c822089c32f544b684e0878f2f5448783c68e6b1cd45ee414d8d4605323b3c6e511860a022a1ca7d0a851a4e4d18a7d17c91a0617e846b07d517ae2e48af483072f6c3698a4111b61a3c0c185ea83e3012c5eb41c9979e057c0f881c88c1f1a04349860e85a72f7c17e86ac8283050416946ed84b21d9a070c6ed01c22f3a425c2fd1045211e4e4855514d520fe52b875b0675066e5eb831b03351b2647888db08410b9e1738e35019609cc7088e0f186e38da2e5cbdf0b962df2073c6c901cd05d64cf8174879304441e4470d80221c32040cbdf17a605a449580810fe520f646d8bd0835f06bc5e740c39966030a041c9b501051eb642487ac8efb) (ReplayFast.packedGroup 6 0xed4158c72f05a509b62e98218849b2f3402d82da844b259413641f797ae0db415d419397ae22c419f413197ae0db416e833e824323c446c842080d304845ef82fd09060fdc034848f0b9215543618bd706f22e7c5ed8bd905fa00ac54a848108be1d3c5e6412186362f5a08fc05506d501a620084f9032601ac5ef85c908022f543e08ba9013601a4372852b12f2085437f406983ee2f7c5e682b1032601a402c85c908be1fb45ed809b090621cc2aa82fd05a61534098811f02420fe4112805b0bbe26a42ff82d7043210b41268a430eb60d245e84193880207dc22f87ed01362f7c2e4855509060b4c17e83eb0736108c1cf8193179e0f342528bcc880307dc5ef84830bee100427a8bd6880307dc5ef845f0136155424182d305fa1d4c0d486e700b2284410c853517ad07de2b48bdb0802267c5208527173e1e645e6846b01362f7c2c086e1179a026c0338bd112e22d6c34781f7138d1b864d2889917a115a61a78bd08a4f2b842b4440197b6026c5ef855505fa120c16985c908022f34235884b00d2149c5cf86e112e21b944ab856d17a11b861a78bd08d132a6c43a86888a4f2f342aa82f70de21292200cbdb01362f7c2e4848310e605c42c38b9f13522f5c18d86e100d6149c52089590d8e28ac37c8ae115ce2b64405858108011b865ed89a9173e026c5ef8959109513e65ea8ba90f82241437084f917a1149e5cf8bd50e7a21245e8448d8be2123429347af97b20dbc22c83688f4b24c44294581842a084c5cd8bd088f3290c21e886c80a72f34094805282472f6c091847a84b3096461c858114f611e2227c44f07651e2e72e8bd115a21a442e68e7517f51d9e1bc873380821cfa398cbcd1b361d2c2d7472b9872226c12b40e197f6226c070470f97b20c6446243f797be15543cb41f38e560fdc1fe81f28e132f6c5b3864680bf017c40546e38b7a0bf437846d78eb6030235fc2fd08d61292321c643179d17862f088068a33032c47644a597b20cac2528218898f2f443478b670a310c5616e83148987131c62384c28b0f161c5ef425784ae30e42c08a7b04e90b8e0ae8e2b0b02041c708827485832f3c70785e505c5002e00580cb0d7e23b41604039826600e2130c15d04c1160e7b185828b373d8c2cd459d9ec6167235bc9bb0dad1aa64dd8f4c8bd317a436b469d8bd23d32183ce95060d1a4674a8be285cf0b9c73640cb819639b2005c0cb0015038607086908d130384734425984b21a2233dc2590d6d095e12b86888b4705142d142039526080a33ac6770e1d19662fb8753085900fe0c5803e8afb19645ec42bf802a15f2133c96d057d0416006826682030404082418383062f4232ac3b511590ca642b83288adb32cc2b644b189622f7a0eac7a503a9193e5e980a3134918961098624824f049c5ea40358db600d212fc25f17a90e4e18b83928c5710f445f43ef94fa0fba097c4950ca90426659810881ff04bc07f411b82362f32304c2150ecd174e18e85d28187030c5ea45ff873e1b8a2e2c9b10ce916de5828b9514961eea264c4c917ad16a609c85fe8b47201c3b887e68b2f2e843f542c191220b02148c0af1e55057612b86b6815f0a4405782730196002c5e88e5d1cd61afc2d1870902ba095c3d68d9c8b0f05bc52d455b97a639cc2e688d0862722a400c88330ab5071645281c485770b742c94291815e09cc0658ea10b0e0c4a0ffc9a90cea0eb45cc40af97b207fc1488e11015d0a4675083130576002c35f8e5d1cd507fe70881ff0d6e032c00582910b2e041c73686bf0b4623b43848e5f1076384446c89010f5d0aee06582e70d6e388c12b8d9b0575161e00586bf1cba39aa057c0af0b522f4c18c89670b0e2f422d4cba913a9161e2c38ba911e6255c5ed45878d6e041c26782ac815f16dc2d480af1b3a17146ce82570d6e032c2c382ad1ce5171612b85a30d6e17122dbc6091cda16dc47685a28c13032c35b825711e636745548bd08b8b032c2dbc00b1cda1afa057cba9015e2f422d4cba91c460b9c0058e6d0d7e168c4ea88ec8b2f0a442d48bd10b2e0a422d4cbd3028e2f422cbcbd91c22133c15645879cda3a04354429183fe1adc065800b1d420c4c35f8e5d1cd507fe47982571b3636747088bd115523a8418981ff05ce388c4498bde83ff002c0ff86be84070af414841ff9cba39aa0fec20303fa07fc62b457d8e5e1cc20c9c5330326149a20ecbcd00be1072279c5c509e5145e5e680c7053e145a2b6cae10211132e5e680c707e912c62de84b088ef0e7401143c9852a2b545e842b7857a2e6a148c21f0ed618aa014c0291e7e15b201cc1d507922f3c0b082890a8a00e2064cbd1056e03242cc8587042a0a4436689bf12de1e2c052846b07be0bf45ef4291869e0adc06485970afa25944b189c504d227fc15e8bd717ba07541488bcf02c210942a2836505aa130215bcbd304260d3c5e840c9979a16dc15b821317a603244858bd104262f4c2cb857d042a25944b189ff057a27145eb82690f122f740ea82910b522f3c0b08b330a8a2b9426040c9979a16dc15b821317a61a8c05280c90b32161c5cf847707be0fcc3a78bda856f2f545d282b7099516de5e685b70d3a2f4c109834f17a116de4df8bcd0d8e08543c58bd08b23193c0a986088997132c5e840c981922f441098bd30b2e2f5c4b189651442))))) (q (q (q (ReplayFast.packedGroup 6 0x12445d3817113fe12ac3b789b3159a11cc313875b09fe175461440f197ae174c5e7818b01e2175409e4141824e2f540a085f317b6014c4d48a4110d905060938023179e2f54144825f17a62f6c0c5805302822f5c248896312ca27fc5ec8ba70456174c1c2813b072607b45ee875b16ce12ac3b78473159a2a1a0a0c12717aa2f6c0298bd713522f640e88a4110d904ee09d8bd4827b03ac32a413b891609e203dc5a10c09015e36d82c6807b2e540f1402380462f640078bdb06562f7c0938bd5053a17bc1d7858d091601ec1e3402397b2003c5ed8b5b06562f7c029812717aa2f4c420849100462a34242849f0b1a2f7444184db09161ddc580893104fa0aac0d7402397b6014c5e98491173e26a40938bd5004617cc01e8a8b057a27fc45c403d80a62f6c4d4812717aa17cc2488b9f17b22f7c2de829b02e221041cc89ff148219aa011cbd917be16f42af867917b6014c5e9849105fa003c195812717aa0a9c01e8a7d057a2f7411385b3070a008c2d084af096a04f402b403d97a62f645ef85bd053605c45ed8053092221045cf8b5b0656049c5ea839913fe00f40d0827703ca05045eb82e912ba2f7426d87a501f900f65ed805317a612445ec8bdf0b7a0a6c0b88841073227fc5cf8b5b02762f6c0298bd309222f645ef85bd053605c4420839913fe2e7c44c855f0cf201dc17e800f0656049c5ea85b3007a033c066865517ad00f6274812717aa16f42af82a7173e26a4029827d051a0a1c3e6845903f613a417e855f0b7a0e7442f866508ee00f41b041fb948219aa09dcbdd09b624c4360407b82de16f42c583a50276021a02bcbdf0abe1be427485bd090a142c0078bd7059e09b42ea86a906f2015c293804100f607ec54742a7854e11a222ac52f05790cae0938bd506562f745ec845517ad094662b82510b55115610e821b0b350c96192845486571eac195448d806a2502195ca7d024e2f541098bd317b62d9c3bb805309222c0410e8bdf06561214397844d044e2182195c215024e2f541098bd317b62d9c402805309220cac580877717be2f642af8679150e13c4433844d0bf106be4788289035d0cae580812717aa087410d8bdf173e29f43be8bd90abe1be406484b315d6068c195848c85930b241114243a05e153a11fc243047d17e64ff82a48a4f149c5eb4113822612da297c6df0d7111365ee8a7f0d750d161b7844706890ab651482bc854b214c2fc41e3947e23ac4d041ad979e23a40d687a10d9d014e0938bcd089a2f3c0298bdd16b229f444182ad024e2f342268bcf16022f5415280c703c60e5c3d5852e855b2f4c1568bd889bb27fc36041e394fa2e7c58081a311862f7a0f0c1e103c61372029c127179a2f5415280c700a61a6c5ec444f97ba1514227469b97be157c5e686f908d61a6c247452780820dcc19c42619f2e149c5f7425784ae226c13046158e2a185235ac4f51f2e1b542618711139a0c3e19b8b0b04a6409c18746b38e222c2c30ac337204e0c2c187c54f06510ace1878faf05650cd67d683348b47254438944f59f361bda261cf9b1f650cde82c86b486534164359407197ba13bc26180710fe507fe36381fe801b003419b42258da20892180c1490b4500fe01f8bce857f18545ee40839082020a0a6c30117a50446366880c820b0e8c15f40d781ae0412087c10f02220532081c48309e904060818100826704cc19445358a6a2f323b4c4c317b900d64288034825f064409740ff822a03fa2e9c00d0ba519ce3398bd88ebb000c1d9890908ba1e32354cbdf0abe1aa2130c26118711cf620586f4875f2f7c24f83ae8c2b24dc5598614835f1e843ae81af044510ae2158bdc8dff05ac14d459b8ba6195211fc23f06f107d617e85ea83933e3c2cd40f1979e2f5c2a281f7039201140fa83790fee03c439f46af87e6117c07e459b8d5e0b6c7cd441d9f1e1bdc7cd8f7906910b6e16d859a858b12fc2b182c482af12840ab42c5858a209a18fc31f0e79049e5ec86ff10921f0409380010f5a10720fac37903ea088239ec0450a8a0b545d14733873a0e84390472b97be067c48787510f210dde3e083768dff051c5e946f997be121433c46f180ee0de22d4ce8b0b523a22373c67113fd0c0645283008a7b2f641f9853d113900a60148f828dc338ac39545879cea161a1f5cbd706320dcc1f546cf8f2614b411146bf982a166a354c50b0ccd020e5ac80828ce70edc2c1431395a20c4c3c543499e660d222c3ca9b0ce512565ef85c90b0d0d263548348860f39d473e8bd3080e0c1c1898e5d17f510ae24a842a8c832f6417e846b0f0505fe5ed817f0c810ad65e38413056905e60df8179044516be4d48b488a6b388c6cd8d870e9616bc29a458384de22ac2c146739cfa1e2a04bcbcd17a6025c33946179482185a34ecbd90aaa1afa209c9670d62104c51541f583ea015c03d46899e661a7202fc06100bd19ce551840e8bff2f341528ab885eb123c11082f50f2d177e10e88f4852f2f5442482968ad3194c189820a8a9b0e1401144e397be137c63284e2833306643b48bce8a6b2f346cd86730d1114ae2de86ce8a4f2f5c2e88bd889f30b6c2ce44a597ae08841bc83ea879b2f7c27783cc880321245e8425984b2041c70843eb887a1cca1e6c16909bd0dae051868085c7388c17143498b060b6e79f8f468577) (q (ReplayFast.packedGroup 6 0x2f420f0c2fd08be17aa0efc93105d905fe0bf8bdb17be07845ec817f17be077c5e98ad701460a7c1cf839b15961a720f0c1e103ce2f4c2e485810c9e23dc5ec80a317be2f5c17e846b0aaa0c6c425806b06f22a520f3cb9f1352284c5ad8bd083bf2f6c0bf8bdf17a20bf45eb83230bee26a45ad88410fca28f45ee8483090e09c43a98c0311e905fe5e88bcd17b6079c5e6817f17ba077c5ec41e7935229042b6886c83bf17dc5ed8bdf00d2077c5e9829d179d05fe5ec8bcd17b62f7c51e8bd300d22d6c53e817f147a2f4c2e48bd7063614e453e855505fa1a3c4d48a410e462e7c2b68959075a304c23d8701126221b40158bc30a0e18fc0cd87950822217a0bfcbcf11d21ddc58087ab1352220c33083d1089a230429b822310322074549852d02fe1f2c39081db149a29540f38bea86eb0c6c334436382d2137c269835b89f6237a00cce751cfa2f4c2c38ad117a200643f4835a8673206c3258600865f1ee44db432b92ce09e2194ca7d1352063214ec8e90d1e1b1c5c2864505390c5e5d08376861f236c59b40db81b62f3217dc2c50b5623ec40942eb8dae0862174c751079d0b663a283750c710b1e2028b24856f27ac32b42ab8d1e2e12153c1e117350a764208785056d0a6e2c38800851b16f404f8680850f194c3f1820a843f112c10f428391be0a0c5f4427d90d22f6a13ccbd905fa25641b440e581ca20a41c882ce84d72f6417c831705d501765ec855f00ba0cbc135426d8eaa2f6212fcb530b6d097642a84d684b319b411141e3876a078a06dc0db049907d60fa8013024d07d622f848703e907ee213830e83e72a2c15e86d1173107be5eb853106360b741b6834283db018440a41e99392296431041e58c1e20520f1c05b077107864d48cc515c2169445c82bc81e33e3c7c181c901e1077e24185330ae621fc4b38b9f0d8e255a0eec46505fa1b720e0cb4d05b106ee151805e8317361c0c541af88260ce20d1cd870e61067e19084f90ba2229a071c0e301ca049a0c5cbcd1b361d2c012416b845223d2078cf9701e1059e53e80d482772f3414f80df0fb5049e243826681ab2c043d58af081a3403c38a40918cf6096201fcb7702d5008e011812717aa059c5cf81a317ba29f45ed803f17b2145c0488bd9007e008c0d18bdd14fa2d645cf812717aa059c14e813b0512062c58188f901a220b45a287df0af2026c50d409193520424520866a807f2f6c0d18bdd14fa049c5ea81670b022f6401f819f0bdd00fe09d8023173e068c5ee8bdb165e2c0c0938bd50512062c4578bd7008a29f408489a901aa1ac40b38bd9053a182407e84bd160211743a18079007e097404881dd03be14f20d6c2e711d9068e5ec849502cd05ae4d18b4282cf008c5e98bdb035a2e7c5ec8bdf00462f4c5ed88371082049c5ea81a314b6059c5cd8a8d15122a2c22481af0922214c15b89ff0d5e07fc1138bdf14b6059c54682fd088a05ac16b892107d506b651e8bdc83472e7c0118bd317b621042bc8b16833f14743d1413b82762a340118bdb0212049c5ea819f17ba2e7c5ed8023179e26a43ce8bd3053a2d6409d8a8d167e2c043bb844d03462a3410a885104ee1474360419f97b2067c24a8bd2833f008c5ed813b151a21045cd416f88c617b4279413b82762f4c2f78bd882772f3c0cf8bdd0eee2d645808a7d0c4e070430d813b037626fc1558841035904ee5cf8bdf033e008c5ee8b59179e1ddc30d875b14fa2c04313813b024e2f54529818d142615e410a8851109a2f4c14e816f04ee01344ff855709ca13fc25e81ef0a4614442c9419f8046067c5cf812717aa2f7c5ec85ef05fa157c5e983bd10822f6c5ad89a917361f941d68a89053611240d7849110a62f5c4ff80fd03d214f20e3ca7d0d7906be5e680c7071217fa0d0d02f0c29067e5eb812717aa008c0cf8cc517be2f6c5ad8bd908be174c18c85ef05fa157c5e983bd108220dc0d080230bde2f4c42084490af22c5a0d0c61103421b644d487e483432f7c1d082d70fca1bfa0cfc02317b22f6c0cf85ef17a5067e4208b9a833b1b44481400996e600220a0cb9f136a294a09dcbcf0046049c5ea81a117b62d6c09d81410bde2f620a0c02317ae049c5ed814117a606745cf89a9075a2f540cf890f045227fc45c82bc82772f743bb8b011352113409d419f97be26a45ad88410fca2e7c17d81e117b219042af8bcd0a7a124422a419d80462f7c4d48b5b10821f94224883717ae049c5ea819f033a0b5c5ec83190a161b64252414197b6008c4d48b9f16b6049c5ea81a1179e2e6c0848a1314a60854535857913922f4c6198bdf0ae205bc050872a827729f45cf83ad18261372078c35106221aca029c32904a5008e0a08023024e2f3c5ea828903162f5c5ec85d300a60a741cb80cd0e5e2f7a029c1270276008c5ed80f117ba014c5e98491114103c64b38bd501e22f6209dcbd7028204ec2c4857f024e2f542ee85e70bea2f642e981af17b6008c5e7805317be0bf439785d5038e07cc43186c701f9071e0118bcf008a049c5ea82890316050409d85f10bea2a340e3854b097904ee0938023179e2f540a08bd90ba62f540c58bdf001e127c09d41af824e2f540e88bd882832f6c0938bd5004605044b38bd901e22f745b38bd70ba625944b1805317be17bc00785bd0abe2f4c14d83630cf2) (ReplayFast.packedGroup 6 0x1b4c4c1846b0dc6028c2df88db01861bf4000829f15961c7c126856a82f724c4384417997b62f445ad89a31092060a0accacb0709006600c8bd0802f1f0400b8b8e81ff2d2c5b68b4681cf0be410c401b97b618f40734019803600645d08bdb13460eb423f85db12322f6c5ad868f13462904588817b13ae17f206fc84111461fea00dcb9f0035029e4748338812f2f6c34782cd09520e3a028c8f50205006e5e8801900362f6c4d1868f16b601444b585a503e6294c4eb8b1080a3268c1d68b5b12c625944ff82ed152604441bd89e70f95006e00d8bd0807f2d6c420803e80372f645ed801913462d6c347801b10a205ec3e5401b80322f6c41b805117be2f5407f8bd302b22f3c4d180a7053e119406f8bd706322f745ad868f15ca2c444fd801b02f2025c20885c906d505e65e9806917b9029e5ed801913460eb41f68174812f290400c89a3075a27fc04b8a8902f20af204bc25f148223a400c883717a62d6c34789a317be2f5c52985cf097a211c2c08b7316da117457d8097068626e42be8707079a110c053417985da0caa053c34d014d05665ed801913460eb45e683ed02e901460288bd8824f20fc323405197b6006441b8bd317be03fc5ee8bd517ae056421280510452049a028c179057a2f5c5ef801917aa056407f8bdb106e2f4c546842506322f742a289a3075a2d6c3478ae513fe0674588845713ae2c5c10a830d082a108c1678267068602744c7805106f105ee428811113be2c42028c051134905e65ed8019106e2f4c5ef815917aa0a7c06f80ff17ba268c5ad882d0b9e085418681791346304c1d6817482f3025c5e98bd7084a0c642a28ae5082a108c16782670686027403a837882b32f6c00c89a3075a2f341f68174824b2f3c474832e81ff00645ed89a314822d6c34783ad138603fc391863b1262275c176890281ff29f408440f195162a241f689ff01d30fb410f40b78cba0b6200ccbdb01fe2f443478b5b00321f0442488db0f5a02dc5e880190f5a2f345d08bdb17be2f6417e80e910921f04480830e81d32f4c04880e8816f26a45208b370c5e1b4c37e83dd120e2a240e986950aca0b92048c29f01b60e4200ccbdb01fe2f445ad868f17be2f741e98ffd02fe40bc7c7900f17ae361c33d8ea101222e7c5ec845f17ae0c645ef82fd17aa2f440788bcf11d22f6c00c80df016e2f5c5ef801900362f6422f80f117b22f3c5ef8bd110820bf45ed8b5b1352284c1d687e51512062a05bcbd307221724051829f00b6212c1dc8125006223dc11982150cc502467dc89a914822e7c5ec8f3f0ba225640bc8641012206244d48b9f12b20bf41d68a4116b61a3c4208a13162e05ec3f28a8903e62dd417685a5022210bc56d8ad3158a2b7c443888b07c20ea40ac8813037e18ec50180b683132f4c73a85190016028c44886eb10963de40df863b07fe102c3868e5d1cce39f456886730d6a3e0c5db417997b626a45cf8bd901fe2f441d68a4116b61a3c5ee8bcd0e9e07fc363886d17a62e640848ad3092a015c56f87250e5205640c48178831723a45ad868f14820bb45c4877b0c8a080c56d83e10f2a18ea00ccf3f17b23a840788bcf0bca361c1608e0f17be03fc5ee83d317a23ff40bf902f1f1e403c33d8bcd1b360c143a5829d153600647958bb717a639d428c800b060e1adc79983b705b6072424a84f909ea388c188820b0e22319c0fd40f1973e2f7c0f28bd301fe2f445ee8bdb01e21eb45e680a301d20a7c4d48acb02aa15ba074c84916b603a459f8a4e81e307945ef8bd717aa2f6417e80f1084a0e42078cbd717b2174479f81e51b0e19ec7508bd301fe2f7424a809100161bac71181ad1122117c18c8bdf05fa079c2e48e7507a62f447fe817f205e2f6c7c7900f179a366c29a81a30e9600641db819f03163cfc1db8bd717b20c642a2868f11d23cac5db8f33083a290457286c707862f1c5c489b917ee1054078418b9c2239740c582871e6a2fb416d84f515ca001401583cd0f862e0421180f19ef203c20f3c9a917b507965cf817f17be2f6c07f81e703ca08945e88b5b10821f945098a8d17ae2f6418c846117ba15145e88b5b0d1e29045728457000a1c3c08f863a844b26a45ed41e597ae2f6418c8bdf03ce19045e8884117b62d6c34787ab11d207944d48bda83cb2d0c131814310f621f43e781e4823f0bf46118379023e08820f3cbcd17b6171407f8bd1108205fc5ef829d03ce2a3454482bd04d2197c5ec845f17ae0c645ee854517a22d6c4d48ae5044a1f9422b8005067610443e141e783ce2f6a14ecbdb053a2f42195c6450ef503fe5ed80ff17a2077e5cf89a914fa0eb4609872303be2e620eec7ab16021af433b832a81ff2f6c5ef8377078e2f3c0ee8ba117b2100442a80ff084d10065e98ad708021cca0eecbd908922f545ef837717a6028c14f8acb078e05fc5e78b010f5629f40ee805b173e19d2224ca3d17b5111640c881d0bc10f1e53e8bdb078e293c2ed8bd0884f215448087570666119a1e3c37717b62f7c5eb8bd517b20bf42128a3d07210ef64d88c12872311845e980a3053e2b2c36e425784ae02421bbcbd1179a05fc5ed868f14fa2d5c4d48a41173e1b1c4598109146a12f452f8a6515ee2bf41bb88e517d6076423d43778d8e290434786fd1062076423d41e583ca204a0bfc17f069e))) (q (ReplayFast.packedGroup 6 0x2d8c08f40df83d60794129406d8fe2061201bc003179a00645ef8bd717b626a401b8bdd17a212143638a4101be11043ba8271033207ec0cb8bcf0e7601b206fc01917b626a401b8bd10d1e2d6c06f8a41037e18ec5ee8bd715ca000c5e686c710822f7c24285c503e61e645cf8b9910ee21b45a485c317b20fcc52f896716de0b943c48945073215645e780050a8a115c15a857d045a101450640df97a2000c5e68bdb0b8a038401b8bdd01be2f6c087c019073a2f7c2de8bd7064612144d48b9f0a1209e45ec80770db20de206fc00317b62f342e28bd101be03865cf810f1335037e5eb8bd9063200645ef85bd073a0bf4105845f10be2f7c00c85bd17b600dc5e8868f16b62f7424289a900062f345eb8a4115ca18ec0df81d31416037c002406d97b61a3c5ad86c7148206fc06f403780062f345ed85c500322f7c5eb820f00da125c22080370d8e2f641ba8bcf06662e6201bcbdb000603845e68b5714fa00da08bcbcf100e1dcc11140e197ae01b4191801917be125c2de839d17b2155417e845f03a501b65ed8b5700062f342e2801913522f7c5ec80e10b0a16540368a7d17b62d5c0b1814a80db1e645cf86c7148225645cc82fd07be0fa405281ff040e242c3de8117093601b41114185a04607aa0a5cbd917b60064070859517be29042c28a7d16ae000c5e685c51352217c17e820b08be0f7c5cf80a517a2210434780c5034a228441c863b0a0e09a44e28aeb1406052c47e83ca81c32f6c0018bcd0b8a26a41218003179a242c5ed8b5713522f44420868f018a03843518b7713ea0714112823281c32f6c5e8868f108200645eb8bd90632000c5e6890b16ae26a45ef85bd05fa082c1ce845f098e038442f83df03fe029424d81d30c1a001432e875b0309090e5cf807117a108ce3c982230f0e227a0ffc1ff17b508961ae850f148202f206fc8e901be096210fc1e503d60c2a01bcb9f0d8e00da0b1c003179a082c5cf8037948200dc0b1420f97aa21540018bcd0d8a20f421d420b80061b1c5e6420797e22f6a0ffc937140a10ca014cf2b17e600a20f4c1e917bd02de32580b683f72f545d2825c82df1574150816e82bb0b8c0ae86e083df40a412141eda04e090a0f5d02f17e9079e817833683cb40bc2b341cb8b3a13d20e4c40b09e9070619086ee8363167437a419f953616b20cec2a303d607b20c4c431064905660f782068203179c080411f972a047a061c0c317a904d62f881c881c31ce45e8402583822f6a009c0e100490036009800c82672e7409a4111841e30aa004ca69001100f6582803c820b0c7c5eb40d790a20442008c0110209005600a80d6822f045c099401794fa2e7c369870b0f82212438d86ed0c5205445b9801682030aa4080415196962db45a44135963a133208fca4b15fa1872061c285189502f65ed8b6716d501c65ed81a5114222e44e2400397b62f443478bdf17ae2f64061801900e2000c24284a117ba131c5b38bcf084a1cbc1c286e3051a27ec588400397a2030c001896f17b61a3c5ad8b1113b62e7c4cd8965033901c65ea89010da60d2a001cb9f01862f445ef801903122f6c5208bd90d1e0bf423585bd0006030c5e88bdf17ae00640388189028e2f6c5208bd90dc61a3c26380c5034a2d9c5e782ed084a0dd405e8bdf0b7a26b44d588a104d20792001cbdd023e2f3c3d588e913522d6c57288410c7615d461180030952123c22e8298823f2f745ed8bd7003229045e8868f17b22f7c17e846b0b7a062c2a2821b03222ce45ad89a902ae0b8431d84891846123c26883790ef102f623d81bf02a2056410d8191155d01c65e88bdf17ae2f640618bdb003217d405e85f300e212145ee84c7036204d45e7407181862f4400c85f5017a2f6c2f98071133e25bc08f41358dc61094397411f96b607ea038cbdf17ae030c5e880190bea02f45ed8a410d1e2f6423585bd023e04d43d588e900e22f445eb80c3003217d405e811f026a2f745ed8a410a8a067a038c9a90aee163c5ad826300e214ac0df875d0f2504d65ee8bdf17ae00645e88bd917b62f3c0c58545135215dc572842a823f030c5e88bdf17ae00642fa80bd17b629042f985f10d1e2f6417e846b0b7a131c06281a516ce0bb40e5811f135609a40f3411f826a11ec1708967023d07ee0f9899683632f6c34780c5034a2d9c58882ed13b60dea0a8c21902a230a208fc02d03620bc408f412392ca2f6c52089ff0d0a048a0f3cbdf0b7a26b450c81e5986a078e5ef8bd905fa11ac4e483cf03a606c4628892100aa0d9a0e9cbdf03621f0a0e4c49706e906965ed8b67134e29e20cfcbd111d22f6c26389a9108215dc3808331098104d65ed8bd116ce290409a8a2a83171b8c2128654826b29e409a418997aa20ec46d86d3082d06165ed8a410a0609f449a415994822f4434781430dfa2e240c240c380322f7c5eb8bd30b7e030c5ea829f04260564051864f11ee2b2c0518bd9031211ac035884a83132f6456b86e308d60de40f183848307308c25b415982b22f420bfc8e91482025a0bcca7d0f562c0450e87dc82b32f6c0bc87991482267c5ec868f0032030c5ea8bdf16b618ec4fd8bd3053e16fc051868101b605620bccbdb17b229043478bd300322f7c4d18b5b0c76028c1ce81a4818705e45ed8bd917a200645ef8bd315ae26b41ce8b411966) (q (ReplayFast.packedGroup 6 0x76a0f3cbdf0baa0bd20f0c2bf1175076e152822283b3123c22d41cf80b60c9a0e5c31d057502ce4cf80b2838b2f3c5e68bd9084a145c14f80c70b7e1214075876d02c621941c4837300aa103c13583be82ef2f745808b670eee113446c896513fe2114338817710dd002e5e680a3053e16fc10986e305fa036c235872f10462444265845b02da002a0d7c0450a8a07dc16e81ae80f711442a085dd00f505ee0c8817a8377206c2fd402d884a00b20dcc6c708961ea2003cb1b163a0f3c2748006836b2f641d28bd30b82084c063829f11ee06c41c283b500b6026423641b184ee01bc11841a591be02d2054cbd30b82084c14f80a311ee11ac0c4823705a20e9405441a39cea2f4c7118bcf1c1e043c13a831280e32f6c2d280708313031c14f82f7016904a67398bca823b1eac7d18fa50222282c50283cf124a201c21b411782520622030c7ab1f463e940888a0b140a0f3c4928807022e20444098061121a047409582508333031c21282c2815302a41f2418980820dcc0dc418596022f6c5b387ab17ae17c45ef837502ff2f6c4cf817e805f0d942ef802e82f704bc0ad8171039e207c4094125824a2f320bccf79069220047bc84c304c105be265816392ea199a06bc72d01ad057637482bc82972f7c2aa859e824b09040dd8208823f140449282fa822f23ec1ed411189e218cc280410f85c6388c5e78e0f0bca09d45e5410b8136212a072c15d05cd038e0bd8bda81c30b8419f40db853e036a065c23f0471012e3a280b7009502fe3d580b7095211741a140b186162eac129409789260e8c1c9406385362fba029c1b10b8e072a013cb0b0b46009a01bc68f0fb900b610d821d0ca900a631a8bdc804f079c0f68052804b2e4457e83a880332f1c3ca400b816208f2001cbd100322f3c0018bcd17b626a45ad868f004a29040df86c711d21bf424d800b0f560b34567886c804b00645e78bdb1352000c5e6802507da1b1c531811f030900960058bdb16b61a3c00c8bcf1352000c5e686c71482043c39d81bf02962f7200ccbd100162f7c5eb85390032125c2208775069e065c127401b8aba006a005cb9f17a2002c3e28bdb0f7a23543d5802517be006401b8bd30b7e000c5e68bd70d1e2d6c013800b006e2f4c00c87c117aa084c3d58bcf0f8e2f7c5eb839d0be609fc014800b006e2f4c00c8025073a2f7c2df8bd905fa117c1ef80a5034a035c134402997ba121407185b10efe0a845ec82fd0632117c0078bb8804f1d3c3638a4100c62f645cc87010c760bf406b8005014a12044738b250b2a1014378401d81361014425400b97a200645ed89a9001616342c785f5004a2f7c01b8bd30b7e000c5e68bd7048a1a3c5ad85f30e9e1b1c3918a4117b20fcc47380630b86255c3ad82fd014a074c4b280d7005a1c64549850511d2047c3b58b5f10f1006e15085b880270b4c1c2400f97b215441b88368801700dc6c38003179a1d2c6cd82570cf62f443d68ea10016032c4768891052e00645e98625004a3e3c5ef85bf1cea2f5c5ec8f3f06be174417e8097073a003c18c845f02de388c1a381a3002600645eb803717a600940018bcd17a21eb414b8bd9012e006c5ed89a90d1e2f7c17e845f068e16fc1ce885f02de0c645cf872314821d6c23d83a7080625b400e802717a206945cf8bdb0d1e05e2013c10b03a609e4013837113fa10b2009cbdd1ffa0f4c2428477090e25d42d881d31cba16845ed8f790aa21e3c00986910ce6072401480e3022225b40c482828053361c33d8003179a1d2c6cd8257019600dc47688911cea1e3c0d180130d2219cc0128f8f17a6403c5e78e0f005217942b48f971e562eb426186a706220d643888b0b03da087c81187f1066a0acc2d4893c80372f4400d409797be00945ec82fd04162f440018bcd052e006401b8bd30b7e2f5c5cf809701c2082c5cf8bd100062f345ac8a7d0c522f6c34789a910ee29044ab8a6514be25944b18a930b5e11ec0ec80bf11ca1d1c37e40e197ba12144ba854502222f6c391868f135221dc520806312b21d6c1068347182e07e41bc809b058d02fe5ac8beb11a623bc12a4097973e2f440018bcd179e23a45ed87230d1e2d6c4d488771482255c37e81b5065606fc38b849b01ae141200dcbcf11d22e7c5ac8a7d024a1ddc06a86bd01c20f4458e89630fde2a4c1d887b707761a0c41c887903b6006a012c01917be02fc5ee8485022e2f4401b8bd300062f345eb8bd9063200943d587c10f8a1ef43e38bcf17aa10a42a282130be605bc072827f17b61b2413d838716b60a2c3638a4105560b840f8833b032610442d8402597be00640018bcd006e2f4c5e88117017e2f745ed862517ae2f641f68297135217cc012811101ca058c363835d14c60612012c003179a2f445ed8b5b135200243478bcf11d21b1c52086fd004a025c3a487470f3d06165ed8b5b0d1e2e7c5208903071e25944b1850482c70a8c482877e82972f3c58087ab1559047e474866c817f29f45e88b5900062f341f686c714c62e7c4da8bdb0d1e29040ba8b11017e213408f85af0e8a277c2c8411f936a2e7c5ac890312ca258c282838d044624dc204411780062f343cc8bda81bf2f3c5808116805300dc73a8bd300062f343a58d9b1b0e2f3c70785690051017638a81ef01bd003e5ef8bd900ba0ebc00781e081c3) (ReplayFast.packedGroup 6 0x14c36a8bef00c63e5c4e68b0b00720dcc0ee403980721fe409b8bf6807326043f8805d2046029c5d940338e9a0b22003cbcd17b22f7c00c8bd7004612140038bcf01d60a24022854517b600cc0038bcd17b600e45e68bdb173e1d8201cc03912ce2f5c075801917b2025c2458bdf05fa26a45e78545008a121403d8029173e2b944ac8005068a0d1c00785b3034900e64d48a4110d900ce5e98841121612442de809705fa122c025896712ca258c06489ff03ee0af41348a870f1200e40b0814d027a0e140e180950b7610dc40a89c90c4200cc17f404b97b626a4520886c805f12444504007979a2f6c05c896512c604545e98bdb179a02e44b28963022a2f5c00c8bd9004600bc5ed8bcd0172259c4b28963019203d47bc8bdf090a006c03d85bd12ea3ff42e882911e7e1bac5498f2b1f1e0f4c6cd82e30052403c7508fb91c4606b44488af904de072436a871102521ac4003854513522d6c363868f15ca23a402585748253403c5ef83d3179a00bc5ed80b912ce25944b1801917b2032407a8ffd1f722f5c01189a91ef217441488f3f0dd63e3c7958ea11b360b8c71181ad11222be413781c90daa1c4424285bd12ea00a408187b1139a2c2c0f681e5016207ac81187f113023e5c5f78801034601142a28ae5067504562488202821b1d6c38e40079e563cfc6cd82e31c4606b44488af904de00f47c787ab07a62f3470781a304ea20040318bef139a3e5c58581ed03ca02c40f590230fe226047d18fa5127a001c40b8771086e063c16f41038ff21d9c5c040f595262f645ef82fd003216f43d5848517ae01ec0148b9f14fa2c043bb80d5119618841e780770b661ebc0b884e9096612ec3db859300ae12441bc80a517a6006c46f86a509d502e65e68bdb13522904436402f979a2f6c5cf876080532f7c00c8bd70be22f6418d8555026a2f3c5ed8b5b01722f7453e8b0109b61df43ad84c901ea22ec25182fd09fa1ebc0178bdf01722f7453e8bd700322f6409a8bcf16021df445d84fd0bae05c45ed8b5b09b61d6c25184c90052008c3d58555092e040c169848b17ae0c6c00c8135179e155417e87af09461ddc3d585f10426006c3b18a8f0f9a1264086827b152605ac3db410397ba2f3c5e988411216053408a402f979a00bc371810111ea1f3451140f581722f745eb8bdf00322f6409a8bcf092e061205ccbdf17b215545eb831b0032125c2f88531020606a40d3803100a2177c24588bb00ee15341c28095096a0de42c9403187460b54060402792f61e84116867f03c1006600c8bdd17b6077a00ccbd700322f345ec802717be05045ed803114fa2a2454689a9173e0eb45ad82fd0a8a011423580e517a621043f280b9179a2f6c42089a916b62f7c3f28a7d151a15143478a4115ca07c44748299041a115c4b384ed023902e63478a4115ca07c4176820d08ae02e44b3893f18460de2039c15f09de01cc0e140e597be2f3423580c709960a7c0518ac70a2e17244ba816307120464098403197ae050400c8bcd17b2009c5ed89a916b62f7c022846b018e2e7c5098b3f14a62f4c10a857901462b1c42588f7071200c416e80f51631009e5e78bdb007a26a45ad80271d42008c71180191b3a383c13a82e301ca17940cf889117ae2f642e881411f1e2e7c1488fb917be0bf40a58a8d14fa3ff47bc818310822c5c3f28b751e7e0d7c0948f2a8307008c5eb8ea1028200646ce8bd9004e2f6c7bc8fb905220b8c2e88bcf1c46383c13a80e50bca067c448814b14fa3ff45cf81a30d6e3cfc7958182825317345ef87ab0bca2be413781c90daa07e44e687b1098604441628f97079e24945f78813100222240948ad0829726a45ad87ab173e388c08486bd14263cfc1af8f2b1ffa060c7bc40d783f207ec53e8ffc804f2f3c00c8bcd17b2031c5eb8bdb16b626a418d87ab179a11ac5ef806909060bf45e988410fca169c438814b154e05c42768125096d00660a08b9f1d422f5c1488fb90046388c5ec85d103362f6c5ad89a9075a3cac01380450a8a3de406b8a8d151229f45ef8ffd05fa3cfc37581b917ae2f641488bdb13522e7c1d680d7151205045ef82fd10a6008c750819b004e15140228b5b03e6259c4b289ff15ba1a1c02b8127014a283c57288e90096006459241f397b607c406b41b99c2207c44b3896513fe07dc56e86870922049c5e986c3023a366c171827503073e3c0d6889115f209bc0e480630daa27340fc411d85fa11ac0c140d797b626a40848a4110d9018e7c787b109861fe45bc8f970402018a013c9a91e562e7c2e88f8f1f72388c5e78e0f0bca09cc47f8f79023a2a3453e8bdf201e3ff417e8f3f0dd6009c13a8d9b03e6035c507411d93522e7c1d681090371009e1e98e2305ce17945ad819f11222be413781c90daa009c4e687b109863e5c5f788010b0e21043f2811c83f72e7c0fd896312ca2a4c5ef900f07a60bf40138ffd16b2035434b8abf153a07a20fdc7ab0d7a3ff40fccbdf201e0f4c013419b97b626a42b68a4110d90436086819a828326d45cf8bdb075a050454481f305da214428f887713ce2c5a0f8cb9f03e6290421f4141973e2f6c4da8141021227a44b541ef872a188a0f0cbdf0fe60fdc0b4863083b72f7439a8543051d04b6051812c822b1ddc5ad849112160ccc0f08895100e045432f8065104a)))) (q (q (ReplayFast.packedGroup 6 0x367434382e7021e23442038ad115f2200435f8053006e2f747fe807b090a0f4c36a80610e221ec44e68b0b03da079405881eb20461fc44c08f9717de3de201bc7ab17be16f40638a7d01aa21ac3df84a70e5e078c31087c900de0e1201ac02f17a6006c4b28bdb173e25bc4cd402f8036258c4b28bdb000e2f645ef801917ae00d400c8bd9003603244b38007018e2f7c5eb802f084a09942c785770b1a00dc00380c700320a7c0178289072e1f1c132858d17ae2f7c2df8bd9003603244b38bdb13522d6c0148b9f14fa020c3df80810f3229041708517119a09b201bcbdd0062010c1338809089d00d63718ad700160bf423580a30312163c0da8115179d00be003829f00322f7c2df801b12ca259c5ed8bd900522e7c5eb8bcf0f5600bc00d896512c62f6c01b8bce805f2f74242803112ea00d43d58bdf0b7e25944b18a930192259c5cf869f022a0ab44ff87bf07321a2c01740358a2e00bc1bc88cb119e1cfc15e80410452123c22d8218805f2f7c2df848512ea1d9c0b1401b97b600a45cf81f1097900462bb844e800f2f645ef8019173e2f5c5e6800717ba29f45ac8011179e01145ed89a90096259c4b28963019200bc5498bd3157e017400d803508ba018c22886b100fa127c250848b05fa163424f85950ec61384050808707c60a541e48a570eb6100c0c9407d97ae018c22386b108a200645ec800717ba00445e68bdb009600bc5e98035159a11745ef82fd14fa2e7c5ac896512c62a4c2d78abf0192259c4d48bcf051200e404d80850cfa05c41bf804d09aa154412388de80732a4c5e7804517ba2d645ef803906f2164c3ad847503021a1c35087b70ca225045894063800e2f745ec80350e861d6c391403997be05a403e8039055d00d602e8b9f000e2f7453e8bdf16b2012c4b2896315262afc5e68bdb005e2f4c4b389a900222f64014801917ae00d4358807f00c6033437280cf0c561cbc04a4063973e00a40038bdd16b200445ed89a9009625944b1805d006a1ac403f8bd7088e11445e6802f17a62f6400c8bdf00360bf453e8a93157e0324053809b010a1ef403140a7806a2f345ed800717ba012c0178bd317b200645ef801b173e29f45ac896512c62a4c55f8011179e0a240148bd7014e1f1c3de82690f92214c02b80f30c55029e22386b108a22f7c17e8b9f17ba29f45ac896512c62a4c55f802f17a603244b389a90f7e018c4ff885300ae18ac49f80a511ce0de42ca8076812b0fcc009408592c626a45cf89ff10a61a1c31582c714ad01fe4e48005021a30c2009cbdf05fa004c0e9406397be0bf45ee8b590ede19f4313817106fe138c2c687630c3100d65ec8bdf00ba2e7c0038bdd14fa2d64025896512c62a4c55f8bcd17b600bc5e98019019226a40088bcf012a033406780a7000e2f747fd8fb91ef22f5c5ec85d10522012c79f86eb00ba3e3c01480231e563a846cd82e31c462f345ed802f035a224457c826f03921b540088e1104ea018c4e6900f1616034473a8963179e01fc1348035010a02ec0f6858703ca20040588bef03d63e5c81187f113021d7c7d18fa516f21a9c5028c670e1a194c72e8bfa80ff006404a80cd17be033c3978bd905fa2e7c0038bdd14fa2d64025896512c62a4c55f8bcd17b600bc064896700222f3c0148bd70f7e1ebc258867900fe05c43ad867d0c3e12344ff40a78136029c115816d0322085c4ff823502c21a1c124865a814f25642b5409597b22f7c17e8b9f000e2f7453e8b59009625944b18a93157e2f345ed802f17a626a434780950136283c52083e7164902560038bdd1ff63ee47bc8bd717b21744148804b1e7e1bac02e8f8f0052008c7958ea11b360b8c7118bcd17b600bc0d6889115f209bc0e486d50022384413a8063139a403c58580d117a600645ef801b173e29f45ac896512c62a4c55f80c913522f3c0228289012a1f1c3de876504d21f2442985dd006a015c04280bb014a07b42c388e703ca200451780b117de07ac7cb90230fe226047d281fd1382073204ac011179e2f5c5ed8bd917be0bf45cf800717ba29f45ac804b12ca258c5498abf179a00bc00c80c912ce00a43df87af00fe1d6c391407f97a62f7c00d82fd008a23341a0853f06760db41bc854902d2134c1ad84e280bb2f6c5e68b9f0ec1012e5ed89a9179a2904436403980fe070a008c0290046001c5ee8b5914fa3fec6cd8bcd17ae2f642e8900f17be00645cf8ea105223ee43d58b010eee035444184db038e18a479f877d0f7e287458e875b12ce258c06486eb15262afc5ed89a9005e16bc5e981d70022001c5ee8a7d16021df40148b9f0f5628740e3896315262d645ed85af03ae2f340178bd3007a2f7c55f801917b2032406a8b1d0c52136c441877717ae298c34f87b70a0a05c43f787fd0ffe00cc04786070dca285434c89df0a262204111829305420b2c1e0824b0c6e00e40b986010f3615240d98619024216343f9403992ce1d6c4ce85928023172c17e801b00222dfc3d784391ef200e4025845100ba033406782b1091501765498bdf00ba16343b184e10c3208a42828ab680bb18841e7817109fa13dc3db88df045202d2025c0450512004429f833b0a9206f40d9821718b6122c2c68397079e13f446f40399f1e3cac79f82e31c4606b44488af901aa1eac58085d11c1e068c13a88010d7e) (q (ReplayFast.packedGroup 6 0xa245ed89a916b6031c0148bdf173e29f40418693157e2f4c14f8265072e163c2c687c7032202043df803717be2f640038bd717b6004c00c80c914fa020c063828917a60a7c1cb8b9f12ca258c5498b5b157e09942c6808100962f4c14f8b9f12ca258c5498b5b157e259c5eb81b3035602ac08b80410a2e0882025c761038900de01b867d122a0e041754037840a27fc28b822906f2086454a80358116030200dc029173e12f40f88bda801b109406389db005a04f422982950019004606382650996145c008401397ae00145ed89a91ef21ac42288007018e2f642e88029201e2f7c00c8ea105223ee40118e23179e383c2f2803d04e623fc173801b1f1e16f417e810108d6004c22e8b01006a2f747fe8f2b17a639cc2ad848507a6173403088910bd2193436a8711006e36744368043092207544ff40379f72043c56883490f62273458581ed03ca02c40f590230fe226047cb8bef1e7e2002009c00717b2006c235801917be040417e85bd1f1e008c7118e0f04e62f3c2f288ff05ce2f5c0028bdb007a1eac4d48f7908a2031c2e88029201e3a841488fb91e7e1bac0098bdd1ffa12141e98097006e00645ef801317ba12145e787ab0052001c5ec801b08d60bf42de8bd7000a2f6c56b800b0146012c2c7896512c604540da403797a639cc2ad85cd00c2224432686d50e2200dc4b289631e56045457c8d9d04de043c3d88ad1139a20045858bef03da3e5c0f2898100da02c201bc46b17be0bf45ed844708a2031c23c83d713920f3c2d984ed09d20c243f0851b11c6082402a86aa80272f3c3d58b9f0052001c5ec801b08d62f7c17e80190b7a1b8c5eb8bdb16b629f40e38a1d0f7e259c4b184a715261cbc01b80130d0e22845e9401b979e00145ed803d13521ac45cf804f15f601645ef801b17ba2f5c0028bdb17b21ac45e7804f08ba006424289a916b62ffc0038b9f042616fc14f897500a6259c4b28963158a07dc54988990082145c1bc80e080b32f4c420813316ee22645628a3314ba1ecc15b405397be12142df897517b626a45ff8b9f08f2103428b84cb0442058c0178130809f2f3c5ed87ab16b605fa025cbdb13522e7c23c83d7081a145c4e4816e803700145ed8bcf007a1eac4d48b5b0d6200a45cf8a7d1602071c31480d50eee28744b18b1d152605443478bcf17b6295c0df89f3088a07ba002c007018e2f645ef801917ae001422e801b0dc616f417e846b00960a24212872f009e2f6400287430eb61c8a027cbdd0316025c016813d025e06440ad88c902ae02d43d587d502e21f242bb819d01ba24cc1b0404b800e2f6400d846b00322f7c08082fd0b7a3e3c002845d018e2f5c2e88029201e3a841488fb90046388c5e78e0f0bca2c045828bdb04e623fc5ee8ffd1e560b9c03d848507a600d45e98e730ab6173403088910bd2012c4b289631e7e045457c8d9d0382043c36a8ad10e22200435f87b1139a2c2c0f681e5016207ac81187f113023e5c5f78f78809700145e78bd71d42008c00c8bd9000e117400d8b01006a11ac5ef85bd17ba12140638b0505fa2f6c03d810117a601847fe8afb005207c479582911c46383c1398bcf0bca23fc173855b112217a45e988410b9a39cc5ef83d316b60bf42de8f8f0ba2403c5cf8fb914d616bc58e81e91e7e2dbc0b88af903821b54388804b17a626a43d5886d121628dc3d983d5078a1c9c40a404b9b3a043c56888010d7e1ec44e68b0b03da079405881eb20461fc44c08f9717de3de2021cabd15162a243d5890b09220454283865f0fa6203a01acbdd012e2f7c242846b0b7a031c109829f12ea2b5c051857b10960b441d9809900b2013c02d816d0a8d006e002845d17ae26d400d8045006a259c19d8ae4806b2f5c00d800717b22f7c00c8b9f006a00145ec87430eb61c8a01ac03517ba12140638213053e09942c78577059e02d4404809d089e11ac168403597a62f6c0f888988037001422e800717b22f7c00c8b9f17ae2f3c5808bdd090a2f6c5ad801b12ce25944b180c9158a07dc5498899157e2f4c040829f0082145c1bc8034803700145e78bd700322f640038bdb16022f7422e8b9f003600145e78bd700322f7c5ec800717b62c045ee8485018e2e7c5318a2912260ab44cd884717a6084c2df829f12ea0bf4235809705a6010c18e8bdf090a11ac05186f905a6072c168848f070a2022021c4a70056079c10c401b80862f7c24285bf12ea145c1bc801b005e07dc01a404397a607c444c404192ce1a7c4ff839902e201340898230806b210c39f402f8a2e0a7c5ef8485018e04641ab809d099607641da401b8a2e2f7c2df8485018e058c23583f4800b001c0638bd917be00645eb801b12ce00d43718041008a109439780430032001c5ec8bdf006a1b8c5eb8041084a1cbc14480c717b61a3c00d846b12ce0bf400781010b7a00bc5e9896512c62a4c06489a916b600a45cf8a7d018a00dc025800511961d6c3e387650866030c3e485dd07f619ba025c46b17be16f44b382f100ee0474091404397ba01ec018818b0e7e066405a815b06de15dc3f087688083001c5ec803508d600645ef810105fa16f43718f8f005e2f4c2e68e7317ae1744148801b1e7e1bac4b2896315263cac4b38bdb16b6031c014900f173e3a847dc80231c462f3c70785e5007a0454101827311fe) (ReplayFast.packedGroup 6 0x5f408882c5140a282c1e7888502a61e6a00ac9a916b62e7c5098a89151a28f45ee88410f962f7c3f283ad106e000422f80230f5622244478975002a010c0c38bcd00be046a00acbdf05fa000422f87ab002a2e7c248811513fe11f411389c90d5a0b5a00acbcd01b2046c16989c900bd004e5ef8bd30b92008c5e78e0f04e6041c71181ad17b20bf43d5800101a62f5c795843d0ba2074418c80af17b63de401e80151f1e004c0108bdd0052133c75088910bd2006c57d8f3f15f209bc0e480270ac612fc0be810310b600b41e6401b9e562f5c0578023179e383c13981071c4606b45ec800101a607445ef80150052133c75088910bd21eac5ed8bd3002600845ee8f8f173e3de418c843d0b920bf400d81031e7e1934013402d939206ea014cbd305fa02445e64027979e1eac5eb8bdb00423ff45ad8319085a0e847bc85d11e562f7c5e985c91c1e09cc0838e23035a0bf422f84cf1d42224457c826f0f620c4400583511f2e2fbc40081a31b36028c4748ae514821a3c05f84710c7500865cf8a7d0212071a009c00101a62f645eb8bdb03a22d6c5cf8319087a10b41cf839b07422f7c2e482fd08be2f3c3d580510aaa00145ee801716021ddc399859714fa24dc10a802b0c4e004c0908026802b00045ec8bd717b607445cf8bdf17a617240108015179e2f645ef8bd30b922f5c0788020802b042400a40218002034c18c843d085a0f640e88b9f073e0e6c1d08bdb17a62f3427380db053e184c16b87df0361006e4ba83cd151a1efa00aca63002900664ba8bd706320fac0b184a5139231640fb401797ba1ddc30d40158d8e240a009cbdd14fa2c040008bd7087a1eac06985210a1a076c210400ba01e2f7c5ee8ffd07a6002a006c90112961cda005cb0b0341001e4248ba10eb21b2c2ed4005865a1962000c00510922e945ef800705122f640008bdb16b626a4009800b05fa1f940068bdd165e1b8c00a814717a5005649482f70b1e0232006c005028e001c5eb854517be00145ed89a902aa01145ec8bd3001a0392005c00517b600545ee89a917ae001c5ec800b002d00565ed8005174a2f5c01080191132180c00a8a8b117a27fc4634019800a2f6c01086b1016626a45eb845100362f7c0aa800717b2004c212800117a60a7c2e4851712ea006410981c50aba1544626802f0062099c04e838b134a103c26885d9124603bc18a4021800a00840028bd9000e2f5c0228bdb17be26a40aa85c912ea1eb428b837915ca2c62010c14717a5006e0038bd70a8a2f7c0028bdb135205540098bd9099e236400a8bd30a2e172400d89750d620de400c805312ce164c34787f4803700142678bdf17b626a40aa801317b200045eb8007008a145c2e489750036185c1fa401b86f2088416e8b18803326a43588379174a0eb42ed8a89129606bc1be8413096d00565d288990c06057418b4013800a1eb45e6401180e62f7a006c7ad0009002e5ef8849026a0a9a003c005028e00145e787a717b600340088bd3000a2f3c2678bd9179a0a7c003805509b1001e5ec8bd3000a2f3c267851717ae001c4328379001a2f6c5ef800b0b7e2e945e6848516b61e9c0b1848f04422724626802f08b60c5418181f70062117421a83d7151627fc11486870432114c467401197ba0fbc3c08b0102ee190c3f7841e801b2f7c5e7800717a600142678bd9179a293c28b85bf04260a7c06388d90f4e21245d28bd7093a0c6c2aa81cf0be20084040826d07120de402a8117081e09ac40f809d00a223d407b852517b9001e0028bcf099e2f345e9829f018e2f7c5d28bd717b2145c527859717ba2f6c1d685db0c2605542e48a8912ea001c17e846b014604b41f084cb158e058c110812b0aba046405683fd0a75001e4a589e901fa27c4373400580322f5c5ef8bd9000e031c0028451088e004c0068101002a006400380c700262f5c5ec8425001a00445ef86e30e5e11ac17e85bd015200145ed89a90d6200a45cf8a7d0036259c45081d30d0e272456a80d51005006e5ec800d000e031c009801901522f6c4d48b9f00e100565ee818b0a8a00b40c8815b1192030c2bb88968023163c2cc88c9070900360038bd717b2004c212800517b6031c5ef8019173e006c01a8bdd001a259c562803111322f4c00a8264801b00d45ee801917ae2f6400286b117b6004c4d48b5b000e2e7c519800d17ae00145ed8b9f00322f7c5ec8007002626a423c803517ba1214206801117a621043588a3314c2297400d8b5b0fae1f6401e8afb0f6614a201ac01b08ba0014358800717ae2f64009842505122f6c4d480c700522f7c00c8b9f14fa020c5808bd3042616fc14f8265072e179c2c7858d0f8e0644040803712ce25944b18a930d2600d45ed868f152d00d60208bdf17a616fc5ed81710702013410c80350071010633e820513fe145c11480e7007100de5ed89a908a2031c5ef8b9f08f2103461a851709962724110826d05e60ed4316809d061225c200dc00717ae2f640098425051200145ed8bff018e2f7c00c8b9f0046006c4b38965006e2f742a2803100822f6400d896700262f5c01b8bdd00322f7c0188007084a0014063801504c901065e9889913362b7c5698229043202d407582a302f50056133858f01f2005201bc01b12ca258c549801917b203244b380050d62001c5eb8013084a))) (q (q (ReplayFast.packedGroup 6 0x5c04480930df61bcc07d801f011e019c1518382803300045eb80450d1e001418c8545187e1d6c56a8b5b024e2f4c2f685e30a2a2c342e4821513ae277c00c86fb0de60fc200bcbd7008a10f418c873f0a8a2f4c14485ed0bc6004c00b815f0b6a30640e1402788be2f7c17e8bd7063217b42f18b9f004e10d400d402797be003c5e987af0e1e00ac1b1822080370cf400bcbd306f205a403c825b0195001e5e98bd700022f6418c8009008a2f6c21e8bdf000a17b42f1801717a62f6c0028b9f000217cc1d68bd717b20c64004843d008a1a3c5ad8bdf000e006c2a2873f024e30fc3ad8ad505fa117c2e48021151a2a243618013080a026c47480b70e06212c1c680e9158a0c0200bcbcd0a2e314c14f8017020a151439f81f700261f7c133837102d202744c685d90475005e1448001000a17cc5ad8b9f01a62f7400b83290b2e1d6c10a8c3f03660a02010cbdf0b9200045ec845f05fa2f5c0048045087a0c6439f83710a8a00145ed8b5b05121a3c09385ed0bc61454586821513c207d40ca860b11f20d4c14983cd07f6042c009401997ae011421e83190e7e0dc42a281f7020a2f4c14480d318a60a7c133809f13c601d42ec80190025006e00080050be62f6c2fb802117b9006604480fa801b098c43d887d10261f443e78142801700040828267044e11ba004cf2b000200142f98bd70522008c7118e0f04e62f3c2f288ff05ce00642ad800b0b9a39cc0138d9d021e101c2f48bcd17b600245ec8841002a15e45cf832917ba117c5ef82fd0ba23e3c2f685e30bee034c01e89a917360eb45468a8900c200347508ad10d12070479f88010d7e1ec400d83511f2e2fbc7bc402780462f3c5ed800917b2000400285f30016210400a8579173e0ca45ee83eb17be17dc5cf884106522f743d58423135212445cd86d9075a27fc5468043091e059200ccbdb00122f6400080050be6002c4208015173e2f3c1948bdd07d6117c5ef82fd0f5617244478889004e2f7c00485c9000a2e7c5e78bdb000217cc005884106522f745ec87ab0bee108c4d4849117361b641d689ff151a0062013cbcd0a2e046c49480db091e017c1cf82e8802b000400285f3173e2c5a005cbd700022f7c0048bd3001617245ec802908be0bf418c8bcf0f562f6c00285f30bee2e7c21189a908361b641d680a500ae27fc00c8a8d108e0f343e1400b80022f3c3d580050be62f6c2fb802117b900265ed800117ae10f45ef80050be62e7c069803f17a62f6418c85c90012121c0058bcd11ba145c06d829f01461f7c56588f704320de450880ed0e7d002e0008005173e2f6c2f989a3075a0052004c005173e00042f9803f17a617245eb831913462f3c3d585f717ba00244278a7d16022f3409d8517042a1efc47b826c8013000400285f30012268c5e787ab16b617dc5cf8bdd0016005c4278a7d02ce071c580877701fe24dc4988a93163601940a7881b100e247c1c6868d0d3223ac17780330c91006e1aa80d6800b00045ec800503a22f5a009cbd7087a011418c8b1e800b0004009896717b626a45ad800517ae1a3c5cf8a17021211d456f8ad30eb620bc61f401397b200140008bd7063200b400d80270f822e845278bdb00262792013c001000a1064262819105ae009a016cbd31082293c5ed8b9f165e2f742a28ae5187d009e00080d317b22f5c18c843d0859006e5ec800117ae0c64002828901a6006c3e08ba1120a2f3428b888d149e165c5ee810517b604fc4f28613032e2a342bc801880370a8c5ec800117ae0c64002843d01a613143bf87df073610b2009cba11092246455d400597ae008c00980050f0e08bc5e787ab0002034c4208bd90632002c00d845d03ee12940e8845f17b62e7c1d58abd00860492002c00500022f5c0e88bd880172f3c0a4814502721eac06f8bdc800b2f6c5ef8023179e383c13981071c4606b45e98013045e1eac00080d317ae3cac21e8291000a2f642e88319085a3de44d48b9f00420eb45ee8ffd0206006c22e81f7094a145c0038ea1112217a4013829f1b363cfc0d18af91002160c5f7873d036e0c4400583511f2e00547c7402797a6026c4d4800117ae10f456582d700762b9419d401587da05d2002c00117ae10f45ed8bd300262f3c0698bd900d2001400a8bdd18760484330401b979e1dc440b87ab057100565ef855500022f5c21e8bd300462f3c0098817045e1eac00a8ac315922c042c085c917ba0fac24181590aa6145c0b88436802b2f3c0098771102e1eac15c4013802617345ec8bdf05fa008c7118bcf1c1e09cc08382e70f5600040698bd71e5610f42e881d1063202bc2168bdb1ef22e7c4d4803d10820e6c1cf8837147a2d6c50983ad0fca1f2c7c78bdd1ffa2a345448b7500a2003475080151ce6156c44885e900362bec02181871b3a047c087864d15a20d243d8831100160d447cb8bef1e7e200200dcf2b17ae02bc0118bcf00262f6400081d101a62f6c4d48b9f075a21045ad8a13151200347508e231c1e09cc08382e7087a0c642168bdf073e0e6c51e8bdd00a200542ad88910bd239cc3e58b75151a3ff441b8f8f0fca00f47bc85d10b9a1eac79f8af904de072400d801317b200045eb81d117b62f3c4d48b9f075a2d6c5098a89092204544ff844a803736740878ad102f220041888bef00163e5c1a88fa31f4a) (ReplayFast.packedGroup 4 0x17cc5ed89a9173e001c3ce8bdd07d62d6c4208bdf0fca284c54680150d1e008c24783cf0019002e20283e10092011c07d400797a62f5c0008bd9063200245ed8b5b000e1eac3e387c10f8a002c2a28b21187e05841708705129a0af4010400b800e1f145e98bd900120a240008bd7087a2f6c022868f000a17cc5ef8b9f17ba29f44e1818d077a1724549893108be002c4f78560801702f4071801d0f56085464c8bd706322f7c2f685e30bee2e7c005845d142e11f2005c01b17ad001e5e98bd900122f7c0028001000e002c5e6851718a6003c08287df002d003e005800117b22f4c28b8007000a2e7c2f98bd700120114144843d17be2f7453e818d0b920854013400b800e2f4c5eb800117b20c64004804505122f6c21e8bdf001e151439f8c3f001607d417e85c9123a182c25c84ad06a618b2007c00717b600145cf80010be62f4c5eb8bd9063200240228289087a2f7c2f685e317ba29f40c685c9042a0bf422f800f004e026c00c8001000a17cc0128b9f138629f41d68319008a1a3c5ad80ff13c227c44f4812701c618ec417850f149a1bec58d860f10b61d0200cc84b07f201ac149838280170a240008bd7087a034c022868f000a0c642a28c3f0eb62b5439f836f06e22d6c0938bd30bda178c4fd8019001608a410882bd0cbe)) (q (ReplayFast.packedGroup 1 0x34c5eb843d17b62d6c0048289008a1a3c5ec83191352001c41b884114261e745468bdd05fa117c3f28545024e002c00980110f5600040048bd9000a) (ReplayFast.packedGroup 0 0x2f441a7800317be000400285f3173e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8084008005000000080002000000000000000009000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8084008005000000080002000000000000000009000000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8084008005000000080002000000000000000009000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 84, 87, 157, 175, 204, 206, 219, 230, 235, 243] 0x8084008005000000080002000000000000000009000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
