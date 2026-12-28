import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1328b4)) (leaf 0x1822c450841)) (.fork (leaf 0xde1a433863) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x13a66d280)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2744a885) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x139842)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x106a0b) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0xe21842884f) (leaf 0x14f86e)) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1822c4578ad) (leaf 0xf0dda3b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x113e2026a)) (leaf 0x1da3346588d)) (.fork (leaf 0xe21b42682d) (leaf 0xb6d662ca))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x14785e)) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x1c629c528a3) (leaf 0xe55c3250)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x12d6534a4)) (leaf 0x1c23746c861)) (.fork (leaf 0x12621441803) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0xc21742d84d) (leaf 0x18c7112ae)) (leaf 0x10a20c02803)) (.fork (leaf 0x1822f45d8ad) (leaf 0xfb5ef3dc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 25 1 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 39 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 56] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 35 6 (by decide))⟩,(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x10de14266)) (leaf 0x1ae32463887)) (.fork (leaf 0x1d21e434829) (leaf 0xb0559232))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x146685286)) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1ba2844e89b) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x128e4a276)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1538f6)) (leaf 0x5d03a)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1378be)) (leaf 0x1151d1)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x14b866)) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13365f27c)) (leaf 0x1f23a464869)) (.fork (leaf 0x15a27446885) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xc217c28821) (leaf 0x13225c0c817)) (.fork (leaf 0x1fe3045f8b7) (leaf 0x1308b0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 42 7 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 58 1 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 30 1 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 37 4 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 95 [96, 91, 127] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x133836)) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21c434865) (leaf 0x1fa3b45e8ad))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1428d4)) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1762744d893) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x124e42274)) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfe1f43d85b) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0x1a21c430851) (leaf 0x173ee05be)) (leaf 0x2023f4788e1)) (.fork (leaf 0x16e2d459893) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x13683c)) (leaf 0x1a233c6588f)) (.fork (leaf 0x1de1c437867) (leaf 0xb956b2d4))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1576a7290)) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1c62cc51883) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x13065927a)) (leaf 0x1de39c718c7)) (.fork (leaf 0x18e23c43883) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x2bb)) (leaf 0xda1341680d)) (.fork (leaf 0x1fa3045e8ad) (leaf 0x12f8ae))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 55 7 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 47 6 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 36 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 15] (by decide)),(start h 5 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 94 [96, 86, 126] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x110e1a268)) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xe21b43582d) (leaf 0x11a884))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x14c69128a)) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x13c848)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0xf21842c819) (leaf 0x1558fa)) (leaf 0x7c078)) (.fork (leaf 0x1f62fc5d89b) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x11de34270)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1ea1f43a835) (leaf 0xbe57523a))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x14d86a)) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1da2b45582d) (leaf 0xee5d5254)))) (.fork (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x13f84e)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a62cc4a893) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x19231c24847)) (.fork (leaf 0x1822fc5c841) (leaf 0x1318b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(inc h 27 5 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 44 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 60 1 (by decide))⟩,(filled h 59 (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 96 [95, 92, 32] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x10960b264)) (leaf 0x400608be1782c050040)) (.fork (leaf 0xee19c31827) (leaf 0x13a25446885))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x13e6754e8)) (leaf 0x1161ed)) (.fork (leaf 0x14226444819) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x122e3e272)) (leaf 0x1f23846c859)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0xc214426811) (leaf 0x1706d95b0)) (leaf 0x2023fc788c1)) (.fork (leaf 0x1822c456831) (leaf 0xf25dd3b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x114e2226a)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b42682d) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1546a128e)) (leaf 0x1f23d474879)) (.fork (leaf 0x1c62ac538a3) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x13d8ca)) (leaf 0x1ce38c51863)) (.fork (leaf 0x3105208c11021441004) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x2b3)) (leaf 0x11e21c07807)) (.fork (leaf 0x17a2ec5689d) (leaf 0xfc5f13e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 25 4 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 40 5 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 54 7 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 28 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 46 7 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 38, 62] (by decide)),(start h 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x134838)) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3182b) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x14968b288)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x129e4c276)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0xb215c24819) (leaf 0x1548f8)) (leaf 0x64048)) (.fork (leaf 0x1f23045c8b5) (leaf 0xf75e73cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x11b62f26e)) (leaf 0x1ae34c49853)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x14c868)) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1762ac5182b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x13466127c)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xe21a418829)) (.fork (leaf 0x1fe2fc5d83f) (leaf 0x102dfe260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 43 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 59 1 (by decide))⟩,(filled h 35 (by decide))⟩,⟨(up h 92 [90, 96, 124] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 37 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 95 [93, 127, 31] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x10c611420)) (leaf 0x1aa33462885)) (.fork (leaf 0xf21c434829) (leaf 0x1a2334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x143856)) (leaf 0x1e23bc58871)) (.fork (leaf 0x1762744d81b) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x126e46274)) (leaf 0x1b634c6589b)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xc6d8630a))) (.fork (.fork (.fork (leaf 0x1a615c29813) (leaf 0x152874)) (leaf 0x42004)) (.fork (leaf 0x1ea2d459835) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x117e2826c)) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc28831) (leaf 0x11c888))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x14a864)) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x3483905a0ac15029451024) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x13165b27a)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19226444885) (leaf 0x123896))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x19e23c2780f)) (.fork (leaf 0x1822fc5d8b7) (leaf 0xff5f725e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(prev h 26 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 1 (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 114, 18] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 36 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1358ba)) (leaf 0x1b63346584b)) (.fork (leaf 0xe21b43284d) (leaf 0xb4d622c2))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1468dc)) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844e891) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12c6514a0)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x14621c42883) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1887092ac)) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0xfa5ed25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x11f637270)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1ee1e43b837) (leaf 0xc057923a))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x14e86c)) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0xefdd8256)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x137e6827e)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1a62cc4d893) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xe21b42884d)) (.fork (leaf 0x1822e4588a1) (leaf 0x105e04262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 35 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 61 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 53 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 38 6 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 96 [92, 88, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x108e0a264)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xee1bc33863) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x13b66f280)) (leaf 0x1fa3b45686d)) (.fork (leaf 0x13a25442815) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x121e3c272)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xc257d23c))) (.fork (.fork (.fork (leaf 0xe214426849) (leaf 0x16fed829e)) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1822c456891) (leaf 0xf15db3b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x11462126a)) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43282d) (leaf 0x11b886))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x15369f28e)) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1c62cc528a3) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x12de544a6)) (leaf 0x1d639471863)) (.fork (leaf 0x3105209411822042804) (leaf 0xd0599244))) (.fork (.fork (.fork (leaf 0xc21742a84d) (leaf 0x158880)) (leaf 0x11221404805)) (.fork (leaf 0x1fa3045e8bb) (leaf 0xfbdf03de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 25 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 54 6 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 46 5 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 35 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 94 [93, 96, 126] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x10e615266)) (leaf 0x1ce32463847)) (.fork (leaf 0xf61b435863) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1448d8)) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1ba2744d895) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x12964b276)) (leaf 0x1c23746a89d)) (.fork (leaf 0x1fa1f43685d) (leaf 0xc958b240))) (.fork (.fork (.fork (leaf 0xee15c29817) (leaf 0x17e6f52a6)) (leaf 0x43)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0xf6de625a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x11a62d26e)) (leaf 0x1b635469853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x161ebc296)) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1d62ec568ab) (leaf 0x12a8a4)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x133e6027c)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13a2344280d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x14226410819)) (.fork (leaf 0x1fe3045f89f) (leaf 0x101dfc260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 26 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 58 7 (by decide))⟩,(forced h 32 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 50 6 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 37 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 95 [96, 79, 127] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x10be10266)) (leaf 0x19a32462845)) (.fork (leaf 0xf21a432829) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x14267d284)) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1762744d88b) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x125e44274)) (leaf 0x1be36c6989b)) (.fork (leaf 0xfa1ec3583b) (leaf 0xc5d84306))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x176ee62a2)) (leaf 0x2023e4788c1)) (.fork (leaf 0x1762dc59833) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x116e2626c)) (leaf 0x1de37c6788f)) (.fork (leaf 0x1de1fc3886f) (leaf 0xba56d2d8))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x15aeae55a)) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x16a2b452885) (leaf 0x1298a2)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x130e5a27a)) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19222443885) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x2bf)) (leaf 0x13e23c0f80f)) (.fork (leaf 0x17a2d45689d) (leaf 0xfe5f525e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 26 2 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 41 6 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 56 6 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 29 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 48 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 36 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 43, 39] (by decide)),(start h 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x111e1c268)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac2682d) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x14d69328a)) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822844f89d) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x12be50278)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xccd92242))) (.fork (.fork (.fork (leaf 0x1b216424819) (leaf 0x1857032aa)) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1f62ec5589b) (leaf 0xf95eb3d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x11e635270)) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1e43b837) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x168eca29a)) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1622b45282d) (leaf 0x12b826)))) (.fork (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x136e6627e)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a625c49883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1c619431823) (leaf 0x19a32c2684b)) (.fork (leaf 0x1822fc50841) (leaf 0x105603262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 27 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 44 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 60 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 101] (by decide)),(inc h 52 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(inc h 38 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 96 [95, 80, 32] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x10a60d264)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xf21a433829) (leaf 0x17a2ec4e89b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13f6774ec)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x13a844)) (leaf 0x1f236464859)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0xc214424811) (leaf 0x1736df2a0)) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1121b1) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x11562326a)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1de1c43786b) (leaf 0xb85692d0))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0x1488e0)) (leaf 0x1f23d46c879)) (.fork (leaf 0x1c629c51883) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x12fe5827a)) (leaf 0x1ea394718a5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x2b7)) (leaf 0xd212414809)) (.fork (leaf 0x1fa2f45d89d) (leaf 0xfcdf23e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 25 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 40 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 55 6 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩,⟨(bitC h 23 1 2 (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 28 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 47 1 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 39] (by decide)),(start h 3 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x10fe18268)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfa1c43686b) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x14585a)) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x12a64d276)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0xb215424819) (leaf 0x181efc2a8)) (leaf 0x73)) (.fork (leaf 0x17e2ec598ab) (leaf 0xf7de83ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x11c63126e)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1d432835) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x10c145) (leaf 0x1656c3298)) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1622b45582d) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x134e6227c)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1a22c44888f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822fc5c8b1) (leaf 0x103e00260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 27 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 59 7 (by decide))⟩,(forced h 56 0 (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 5 (by decide)),(inc h 51 6 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 37 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 96 [95, 92, 88] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x10d613266)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a424829) (leaf 0x119802))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x145683286)) (leaf 0x1e234458871)) (.fork (leaf 0x1422744d895) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x13b8c6)) (leaf 0x1c23746d89d)) (.fork (leaf 0x1fa1f43d875) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0xba15429815) (leaf 0x17aeee2a4)) (leaf 0x54028)) (.fork (leaf 0x1ea2d44a835) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x118e2a26c)) (leaf 0x1e2384688c9)) (.fork (leaf 0x1e21c434851) (leaf 0xbb56f238))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x15e6b5294)) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16e29c51827) (leaf 0xea5cd252)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x13e84c)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x19626c4788b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1a624c29813)) (.fork (leaf 0x1fe3045f8bb) (leaf 0x1005f925e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 26 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 42 5 (by decide))⟩,(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 57 7 (by decide))⟩,(filled h 19 (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 49 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 95 [96, 93, 127] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x11361f26a)) (leaf 0x1da344668cb)) (.fork (leaf 0xfa1c43684d) (leaf 0xb5d642c6))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x15069928c)) (leaf 0x112a23)) (.fork (leaf 0x1822844e821) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x12ce524a2)) (leaf 0x116a2b)) (.fork (leaf 0x14622c42883) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0xf617c2d853) (leaf 0x15787e)) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0xfadee3da))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x11fe38270)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0xde17c2780f) (leaf 0x16c6d129c)) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1de2c45788f) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x140850)) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13a2644a885) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xda19431825) (leaf 0x1ae34c2b853)) (.fork (leaf 0x2023045c841) (leaf 0x106e06262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 28 3 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 45 6 (by decide))⟩,(conC h 8 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 35 5 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 62 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 53 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 96 [92, 128, 32] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x108609264)) (leaf 0x20230450841)) (.fork (leaf 0xd219c31827) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x13ae6e280)) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1aa2744a885) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x12163b272)) (leaf 0x1f23646a899)) (.fork (leaf 0xf21dc34859) (leaf 0xc1d7c23c))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x14f8ee)) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1e2304588af) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x113e2043e)) (leaf 0x1da3346284d)) (.fork (leaf 0x1da1c43684d) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1478de)) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1c62ac528a3) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x12de54278)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x14621441803) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x18c711620)) (leaf 0x3205404805)) (.fork (leaf 0x1822f45d89d) (leaf 0xfbdf025c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 25 2 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 28 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 35 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x10de14426)) (leaf 0x1ae32463847)) (.fork (leaf 0xde1b435863) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x144858)) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x13a26c4a88d) (leaf 0xdedb636a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x128e4a492)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0xbe15c29817) (leaf 0x17def42a6)) (leaf 0x60040)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x119e2c26e)) (leaf 0x1ae35469853)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xbc571238))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x14b8e6)) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1762b4558a3) (leaf 0x12a824)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x13365f4bc)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19a27446885) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xc216410819)) (.fork (leaf 0x1822fc5b83f) (leaf 0x1015fb260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 34 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 58 6 (by decide))⟩,(filled h 31 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 30 2 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 37 4 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 95 [96, 91, 31] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1338b6)) (leaf 0x19a32462885)) (.fork (leaf 0xe21a432829) (leaf 0x17e2ec5b8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x141e7c284)) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x13a26c4981b) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x125643274)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1f43d83b) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x151872)) (leaf 0x2023f4788c1)) (.fork (leaf 0x1762d4598a3) (leaf 0xf3de03be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x11662526c)) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1c43782f) (leaf 0xb9d6c2d6))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x157ea8290)) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x15a29451885) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1306594b0)) (leaf 0x1de39c718a7)) (.fork (leaf 0x3185309611021c41006) (leaf 0xd2d9e244))) (.fork (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x2bd)) (leaf 0x12223c0880f)) (.fork (leaf 0x1fa3045e89d) (leaf 0xfddf425e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 41 5 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 29 2 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 36 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 111] (by decide)),(start h 6 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 94 [96, 78, 126] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x11161b268)) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1b43582d) (leaf 0xb3d60234))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x14ce9228a)) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x13c8c8)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0x1b21842c819) (leaf 0x184f022aa)) (leaf 0x7f07e)) (.fork (leaf 0x1f62ec598ab) (leaf 0xf8dea3d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x11de34466)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xea1942a835) (leaf 0xbed7623a))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x14d8ea)) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1da2c4568a5) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x13f8ce)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1a626c4b893) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc216428849)) (.fork (leaf 0x1822fc588a1) (leaf 0x104e02262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 27 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 44 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 5 (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 60 6 (by decide))⟩,(filled h 62 (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(prev h 31 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 96 [95, 88, 80] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x109e0c264)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21a433829) (leaf 0x1422744c895))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x13ee764ea)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1b22844c819) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x12363f272)) (leaf 0x1f236464899)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xc3d8023c))) (.fork (.fork (.fork (leaf 0xe218428849) (leaf 0x1508f0)) (leaf 0x2023f47c8f1)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x114e22442)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1c43786b) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1546a1540)) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x1c62cc538a3) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x12f65727a)) (leaf 0x1d638c51863)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x2b5)) (leaf 0x1322240c809)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0xfcdf225c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 25 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 40 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 56] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 28 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 46 7 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 62, 110] (by decide)),(start h 2 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x10f617268)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf61ac3182b) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x149e8c288)) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x129e4c496)) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0xc21642a819) (leaf 0x1816fb2a8)) (leaf 0x6604c)) (.fork (leaf 0x1f23045c899) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11be3026e)) (leaf 0x1b634c49853)) (.fork (leaf 0x1ea1e43a835) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x14c8e8)) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1d62ec5582b) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1346614c0)) (leaf 0x1de3ac718cb)) (.fork (leaf 0x14224447889) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xe21b41882d)) (.fork (leaf 0x1fe2fc5b83f) (leaf 0x1035ff260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 27 2 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 43 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 34 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 59 6 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(up h 92 [96, 76, 124] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 37 6 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 95 [91, 127, 31] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x10ce12266)) (leaf 0x19a31442845)) (.fork (leaf 0x1d21e438869) (leaf 0x2023f47c8f5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1438d6)) (leaf 0x1e23b458871)) (.fork (leaf 0x1b62744d81b) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x13b846)) (leaf 0x1f636c6989b)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x1a616c29813) (leaf 0x17a6ed2a4)) (leaf 0x4e01c)) (.fork (leaf 0x1ea2d452835) (leaf 0xf4de23c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x11862926c)) (leaf 0x1a233464851)) (.fork (leaf 0xe21b434851) (leaf 0xbad6e238))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x14a8e4)) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1111a5) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x13165b4b4)) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19623c45883) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x3205c0a813)) (.fork (leaf 0x1822fc5d8af) (leaf 0xffdf825e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 26 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 57 6 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(prev h 36 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x112e1e26a)) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43282d) (leaf 0xb55632c4))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x14fe9828c)) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1c23045089d) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x12ce52278)) (leaf 0x1fe37c6785f)) (.fork (leaf 0x12622c42883) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x188f0a2ac)) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x11f63746c)) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x14e8ec)) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1622bc5388f) (leaf 0xf05d9256)))) (.fork (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x13866927e)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13a25449885) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1822e450841) (leaf 0x106605262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 28 2 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 61 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 31 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 38 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 96 [92, 80, 32] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x108e0a412)) (leaf 0x400608be1702c050040)) (.fork (leaf 0xde19c31827) (leaf 0x19231444885))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13be704de)) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1b22644a819) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x12263d272)) (leaf 0x1f23846c899)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0xe21842884d) (leaf 0x1706d929e)) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1e2304588ad) (leaf 0xf1ddc3b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x114621440)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1942682d) (leaf 0xb7567236))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x153ea028e)) (leaf 0x1f23d4748b9)) (.fork (leaf 0x1c629451883) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x13d84a)) (leaf 0x1d639c71863)) (.fork (leaf 0x3105209411821441004) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0xfa1842e855) (leaf 0x18ff182b0)) (leaf 0x6a0940a805)) (.fork (leaf 0x17a2ec5a89d) (leaf 0xfc5f125c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 25 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 39 7 (by decide))⟩,(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 54 7 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 28 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 46 6 (by decide))⟩,(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x10e615428)) (leaf 0x19231c43847)) (.fork (leaf 0xda1ac3182b) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x148e8a288)) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1ba2844e895) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x12964b494)) (leaf 0x1c23746689d)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0xc21642b819) (leaf 0x154878)) (leaf 0xc3)) (.fork (leaf 0x1f23045c8b7) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x11ae2e26e)) (leaf 0x1b635c69853)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x1626bd296)) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1762b45582b) (leaf 0xec5d1254)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x133e604be)) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19a2b446885) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x1c628c31823)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1025fd260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 26 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 43 5 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 34 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 59 0 (by decide))⟩,(forced h 32 1 (by decide))⟩,⟨(up h 92 [91, 96, 124] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 50 7 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 37 5 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x10c611266)) (leaf 0x19231442845)) (.fork (leaf 0xd219424829) (leaf 0x2023e4608b9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x142e7e284)) (leaf 0x1e23bc76871)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x126645274)) (leaf 0x1f636c698cb)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xc6585308))) (.fork (.fork (.fork (leaf 0x1a615429813) (leaf 0x1776e72a2)) (leaf 0x2023e4708c1)) (.fork (leaf 0x1ea2d459895) (leaf 0xf45e13c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x11762726c)) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc34851) (leaf 0x11c808))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x15b6af55c)) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1ca2b452885) (leaf 0xe8dca252)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x130e5a4b2)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x19224444885) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0xfe1842f857) (leaf 0x63e)) (leaf 0x15e23c1780f)) (.fork (leaf 0x1fa2f45689d) (leaf 0xfedf625e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 41 7 (by decide))⟩,(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 56 7 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 48 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 36 6 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 43, 63] (by decide)),(finish h)⟩,(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x13583a)) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1c436865) (leaf 0xb45612c0))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x14685c)) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1822844e899) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x12c651278)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x12621c42883) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0xbe1742d853) (leaf 0x15687c)) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x11ee36270)) (leaf 0x1be35c69897)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xbfd7823a))) (.fork (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1696cb29a)) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1da2b45282d) (leaf 0x12b8a6)))) (.fork (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x13766727e)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1a626c49883) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xc21742884d)) (.fork (leaf 0x1822f45c841) (leaf 0x105603404))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 61 0 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 52 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 38 5 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 96 [94, 92, 32] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x10ae0e264)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xd219c24829) (leaf 0x1822f45089d))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x142854)) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x17627c4e89b) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x13a8c4)) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfe1f43d86b) (leaf 0xc458123c))) (.fork (.fork (.fork (leaf 0xe218428811) (leaf 0x173ee02a0)) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1762dc5a8b3) (leaf 0xf35df258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x115623444)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1c437867) (leaf 0xb8d6a2d2))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x156ea6290)) (leaf 0x1f23d45c879)) (.fork (leaf 0x1c62cc558a3) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x12fe584ae)) (leaf 0x1de3a4738e3)) (.fork (leaf 0x12e23c44887) (leaf 0xd259d244))) (.fork (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x2b9)) (leaf 0x11e22c0780b)) (.fork (leaf 0x1822f45689d) (leaf 0x12f82e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 25 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 55 7 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 28 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 47 5 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 36 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 63] (by decide)),(start h 4 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x110619268)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21b43584d) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1458da)) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x12a64d498)) (leaf 0x1fa3746689d)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xcbd90240))) (.fork (.fork (.fork (leaf 0xc216424819) (leaf 0x15587a)) (leaf 0xf3)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0xf85e93d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x138840)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x165ec4298)) (leaf 0x1fa3d47687d)) (.fork (leaf 0x15a2ac5282d) (leaf 0xeddd4254)))) (.fork (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x134e624c2)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1a626c4a893) (leaf 0x124898))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1822fc5c8a1) (leaf 0x131832))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(inc h 27 4 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 34 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 60 0 (by decide))⟩,(forced h 56 1 (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 51 7 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 37 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 96 [95, 92, 80] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x10d613424)) (leaf 0x19e32463847)) (.fork (leaf 0x1d21c434849) (leaf 0x119882))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x145e84286)) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422744d88d) (leaf 0xde5b524c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x128649276)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d43685d) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x153876)) (leaf 0x5b036)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x13783e)) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xbbd70238))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x15eeb6294)) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x16e29c43827) (leaf 0xeadce252)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x13e8cc)) (leaf 0x1f23c474869)) (.fork (leaf 0x13a23445885) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x1322540c815)) (.fork (leaf 0x1822fc5d83f) (leaf 0x130830))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 42 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 58 0 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 95 [96, 93, 31] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x11361f43c)) (leaf 0x1da334658c5)) (.fork (leaf 0xfa1c43682d) (leaf 0xb65652c8))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x150e9a28c)) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1c22844e821) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12d653278)) (leaf 0x1c237c68861)) (.fork (leaf 0x14624c42883) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1578fe)) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x11fe3846e)) (leaf 0x1f23646b899)) (.fork (leaf 0x105177) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0x16ced229c)) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1de2bc5588f) (leaf 0xf0dda256)))) (.fork (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0x1408d0)) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2744c895) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1b634c2d853)) (.fork (leaf 0x202304588a1) (leaf 0x107607262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 28 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 45 7 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 35 6 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 62 1 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(prev h 31 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 53 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ca594cacb0ce12bf657e8648964f2bf43234af395e618da592caf30c692c8e4e48620964316b413e4b1f8b4a05aa58ec40d0b452c6e095859e963303242ce4b178a4a149c08b4b15879a2c4e2ab8572961b03cc07049db849a09445624ad391e22b4c4794ad18f9e2b443e84b0395fe1c5c58189da95ff2bec57f8b0c96072bfc58186e895f72c4457d86c895ff2bec57f86cc96231b043618b0f8b360c140228598961b1b9437c86fb14861b7a57dcafb15ea1ae257dcafb13be1aa257dcaf715f61a6257bcb0b15ee1a1a585c67f0d022c1e2cd82e500561662582cb01160a1d82580c75315ae1d52582cb0516062bfc3a7873d16122c0437e86e70dd21b5c36580570d812c065678b0515ee2bec4ef8aff15ea1d3c58487510e721c74394871516021a1c34c8b070d521ae43664b098e7e1cf42f286ee960f2bdc57d89df15ea1cfc38a87170e0e1be43728b010d0e1a6435486b90d921b0c18e859a96031c1c39f8681063e166a582cacf160a1cea567c72d159e1cba582cb050e3a1caa4edc9db0df92c0e57f8b030da12bfe57f8af50d752bfe57f89df0d552bfe57d8aff0d352c1657b8b0495f72bdc57d868895ef2bdc565867495ef2bdc57e8af30cbe198432b86590c9218d431785c50c612c165828afb15fe2c0c57a89df0e36276c37e87190e0e1a2434d86ab0d761b4437486cb0d9a1b0c35c86a90d321a1c34083230b35276e5818af715962bec57f89df15ea290c4ed8af90d9e197c37386750dfe1a24371869b0d961aac35d4b0396062bd435e4b039606277c3564b0395fe2c0c34e4aff95f62bfc3464afb95f62b2c33b4afb95ee2bec3324af795fa2bdc3254afd8c862b243224af995f21bba582cb0515ea277c5818aff15962bec38087030dde290c37389db0d9e1af4356869d0d1a19dc3318af98cae172c32c49db8dde1b042ef86c294871bbc36b85e10db12c165828aff16062bd44ef8acb15ee1bac37686d70db2290c33b868d0d3a1ab435e86cf0da21b0435d86ab0d361a2433a89db0c96197c02c865693b7190c4ed864494872bec57b86630cca19643258a430c892c165828af513be2c0c57f8acb15f62bdc57986d30daa1b0435e86ad0d3a1a2c346867f0cee198c33286570c9a0034317863495ff2b2c57f8678959719b4565866e960b2bd458286be95eb1ac456a86b2960b277c58286ae93bf1a8456686a2960b2c0c582869e96072c0c57f868f0d2219fc33c866d13be19ba582cb0516061a4a582cb0515ea19f2582cb0515f219aa582cb0515fa1952582cb0516021902582c9d513a618b2581caf515fe19ea57acaf915ea19a257ccafd15f2194a57ecb0115fa18fa580c9d313a218aa57fcaf515f6199a57acaf915ea194257ccafd15f218f257ec9d1139e18a257dcaf515ee193a57acaf915ea18ea57cc9cf139a189a57bcaf515e618e257ac9cd13961892579c9cb1392188a577caef132d2bc64ca8aef8b5a264a572cae511152bb6572888895d72b944434ae995ca2212573c88315cb16944404ae3801218140054ae18012180c0054adf801218040054add800a17fc0034adb800a17f40034ad9800a17ec0034ad78012179c0054ad5800a17740034ad3800217640014ad18002175c0014acf800217540014acd8002174c0014acb8002173c0014ac9800217240014ac78b5e169c2df4ac58b5a16942de4ac38b4e16bc2dd4ac18b4a16b42dc4abf89de002a55ec4ed00152aee275800a957313a40054ab789ce002a55ac4e500152ace271800a956313540054aaf89a6002a556c4d100152aae267800a955313340054aa78016132c0044aa5801613240044aa38016131c0044aa1801613140044a9f8936001a54ec499000d2a6e24b8006953312540034a978926001a54ac491000d2a4e2478006952311ec0034a8f88f2001a546c477000d2a2e23a8006951311cc0034a8788e2001a542c46f000d2a0e23680069503001c235800494ff001c234800494fb001c233800494f7001c232800494f3001c231800494ef11540014a7588a6000a539c451000529c61bf800294df0df40014a6d86f6000a535c351001529a61a7800a94cf0d340054a658696002a531c349001529861a3800a94bf0d140054a5d8686002a52dc3410015296617c800694af0bdc0034a5585ea001a529c2f3000d29461788006949f0bbc0034a4d85da000a525c2eb0005292616e8002948f0b6c0014a4585a2000a521c2cf000529061158008947f08a40044a3d844e002251dc225001128e61118008946f08240044a35840e0022519c205001128c61018008945f08040044a2d83fa0022515c1fb001128a600481f90015289e00481f70015289600481f50015288e00481f30015288600481f10015287e0df8004943b06f40024a1b8376001250cc1b90009285e0db8004942b06940024a1383460012508c1a10009283e0ce8004941b00140cd8006941700140cc8006941300140cb8006940f00140ca8006940b00140c98006940705f40004a0182f600024ffc0f1000127f6077800093f703b400049f981d600024fbc089001127d6043800893e7021400449f1810600224f7c081001127b603a800093d701cc00049e9807600124f3c0390009279601b800493c700d400249e1806200024efc0210001277600f800093b7004c00049d98022) (ReplayFast.packedGroup 6 0x16cc2cf852f0af132ae5318ac6995301ec0f24ca7862e2ed2652c5b305261682581ca5117692c96188831715852bce085808d02312c260a083eb0b3d2b3e19f859a95970cec19f815097272e4c2ce80f301812c2e0898119007e30dc521cc190b652be657c86f4960b2c14580cb0114862bec5888af513be2bdc5858acb15fa197432b8acf0e961cf4599805b0dad290e5218aff159e1d2c58486f494872b3c3a68b3b0e3a1c9a57ccaf914862ccc37b4af995f22bf432e8acb16162bdc4ef8af51622290c36e4afd95fa2bcc591861f0c3a2c9431785c10c612b3e567871d1605328e2ce87df01fe1f82650cca10b42328c2d18861027a217a650cca10b6621841f4885e99472184616885e99432184615885e993f243c56c8910993b166c49c84b1126d326e4ac8adf12b532664b58c5912d12b8e4b88ae312e532564d789b1192a325e2af85a0992b26c460b89ae98ef266463b826b0b6131de293899898e3267c4d08c711827304c2d94c7198e231dc2d84c938206045a648cac11832074c6204c8f958a2ee41058260951f1544547842e96bb2ee45ae4c8d943e2b02645c88d082a223a644c89b113a109c20f85b6990f03240608c85842630ca641c01701813206025804f0b6931fe2d885a915862e1c2a88a8f085931f61d0859e98f705542d14c798b560b8c209844c98ef267c13b89a098eb0c7c1908c3c98e726fc4e04c71933e2dac4d04c6f98ce1672636c4af0ae531ae2d881b1050d31a65498ac298cf30cc0634c65814a02bc5624c63848a2b12630c113023609bc0838ac098bf03dc04880e698bb03ec11f80e6945f098c517825e98b703a42e880e698b3086c10f85b109c216a262bc5ab089618642244c55835e006c0324c53858a1662628c5b31826312a5c9c4df172616c2627cacb161531362d881b10511312e2bd85b29843040c6104c4981220462623c88d0836223a622c4130b31310e07185eb01d131062be85b2987f16cc2bb86150af930f622585aa987715dc2d94c3989c22dc42ce4c29881a183c2034c2d985a30a261bc3dd07c21684081859e9833073c0eb8ac0984b30945cf8c1900a2019a61ac03f022d30ce05580a31589306660880650bb63062618c103023130be21b843b0b6d30b60a383df0b4130ae0a181490b4630a61f1859e984f16cc1d98365075a15ec2958ac6984b012401e806c97df10742108bee984707040e781ee975f01bc5d78ac09843024408d4c1f814e02a42da4c1d8b320b3430382c69827304c29d859e98370ccc2cd4c1980862b0260bc559053216ca60ac33b03d5304e5b582790b61304603385c300d5303e094859e981b04d42d04b0d81262c32605c3cf070e103a604c5b30b0e14bc1f0857a980f01fc19b8150980b166c19786090659300e07080e913e628f45624c01848203825ffc13f027205042d985a10aae15ea5fec5b30aae0f742c1857a97f705bc2d44bf9827605725fbc50d0a162b1a5fac1270b3d2fce11e824316292fc62878511158d2fbe18783150b6d2fb61c083850b6d2fae2cc82e308260b125f4c18504bd2f9e1058ac497cb03ec11f80e097c712340da85a897c304942cf4bdf8b36129c19d832897ab2f5448e4ae195c225925eecbd5123d2f6e5ea892097b32b844b34bd78b36127418b832c97ab246456d891a95c32584570896297a72f4c2ce4b8b86ca2e2a5e9cb190bd203125e8c1cf038607aa5cccb9912612f3e5cc8932979b2e6449a4bcb928207744a14bc9930209544c14bc787b20f741ef859f0b6609d40924bc5971e2c625e1c5250a4e044a5e0c1c3052208fc1534bbf95b62b025decadf03fd2eee2cd831b09420cb25dcc24f04962b125dbc3dd08192ed61dd85a0976704b42cf4bb1818a16725d7c31900e216825d6c5a3066e10125d5c38916312ea613485e904c52e9e2d1833b0b2e10125d2c4ff158d2e8e0d681a915812e861e083d908192e7e0d581a715812e762d1858707c210325cdc5250b612e664968add125d2d6e1b48b5a972f04fc0ae4b958b4601ec0a84a41947228fc0734a3b947629040734b93844216725c8c4a109562b0a5c7c0f90b392e362bc85b297170d8c5634a0f93c62e1450781e4952f16cc2ba8a970af527be2ce80c1018627bc51a8ac497130b8c2234b87890211f45614b8583ce07945098a1715812e0e00d80c09703140c12185aa96ff28f451f826696fb07ac2fb81e696f71434288821916f3099c2fc826096ef2a345614b758aa6142c2bd4b7389662b0a5b8c23f16df03dc12f4b6d859616625b5c5370a62167c13d85b296d307242cd82e90b552d9e00b804100c92d960738b6381a2035c5624b618912121c242806516bf006c2d44b5d856616ca5adc36b01a62b1c5708ac496b30ac42d94b57880a168a5aac9c713ad2b4e56988fa96a72b4c47c4b5195a623da5a7cad311e92b4656887dc969b2b443ed4b4b95a21f625a4cad10fad2d1e56887d4968b2b443e94b05960a1dca580cb010ebd2d0e580875c96832c043ad4b3f96021d6259ecb010ead2b3e567873896772b3c39b4b39959e1cd259bcacf0e652cd6567873096072c0c3944aff95fe1c4a57dcafb0dc12cce57d86de96232c443634b3196221b1257acaf50d6d2cbe57a86b493bf277c3534b2d93be1a9257bcaf70d2d2c2e585868496572c2c3414acb9596)) (q (ReplayFast.packedGroup 6 0x2f3657e8bcc99bf2bf466f4ae195fa2b825eccafd17b1336657e8cd898ef2bf463b4cd195fa3342638cafd18e12cfe57e8b3e966f2bf459b4c4f95fa313a57ccafd15f12cc625e8460962314f41ad4b45829e05b257fc28104fd2bee57d8afe9a1b2bec3874b339666343257bcaf70e15343657b871095f32bdc57c4cd399a626ea577c98915dd32864c48ca099cb261c6504cdd99ba25fa671cce319c9342e671894895a7236c5694cfd91b633f267cc8d919f933de45788c297b722b44614ceb915e2312572cae511312f565ea889899e333c46754c9d993a2f6a59dc7ff101d2b463da8ad099331ed464c4b05960a1e7a57fcaff16752bde57b86f299af26f44e04b278c5e2c9a667c62f199d326e64d897c99cb33944a54cff99ca251a64fcc9f12892bde57b86dc95f72bdc57d4cd3935a334a64ac9ab19292bbe4c88aee9943263c5774af1931a2bc266ec95319b9338e4838ce295a723bc5694cfd91da2b4a5a9c8eb16a533a64748b5296a3239c5a84ce791ca2d425a7c8e3169d33564708b4e95cb21fc5724bd590fa2b92576c87b15d92b9e43c8aec95d721dc5754ae990ea2ba2596cb2d15cd2f764388ae6965b2cb44394ceb909e33aa5edc84d19d533b64258cec973321246764cef908e33ba5e7c84519dd34064218d009a0721046804bcd979a340a67dc83d1a052cb65968cfa979b2cb441f4cf1904e33c264ec82519e133ce4118cf299c320846794cf5903e33d2684c81d19e9341e40d8d0699bf337c6844d05902e3422596cb2d1a09337e40c8b2d965a200a570c807165b2cb43f94bd9965a1fda568c7cb15a132663e68ad0969b1f245a64cdb8f8e2d325a5c7c516952b8e3e18b4a96931f045a44b478f7e2d2266cccd9168d328e3dd8b46965b2cb46514cd98f7a2cb659687a498ef1ea4596cb2d0f1d33463c98b2d965a1de2638c77d165b2cb43b34b3f965a1daa5a1c74916852d063a38b40966f2cdc59f4b3d8e862cfa596cb2d16792cde596874496771c9c59d4b398e4a2ce2627cc4f166d2cd63908b36965b2cb459a4c4f8e462cb6596870895f32cb43864afb95f62be2599cb3315f12cb63788b2d0db52bf657e8c4e96ab27145aa4b278c3a2c9a667c61f164d2bbe5778cce95e32bc46384aef95de3342578caf118ed337666e8cd89937326c5714cdd99ba336a64dcc9b1931337666e8bd89937326c5704cdd92ae337264dc9551935338e6718cde99cb33946704c9f993e3272671cce3179933966728bce993f327c5cc4ce399c624aa672cce51251327e64f892699c7338c5ed4ce599ca2f7264fcc9f17a9338e4868ce299cb242c6724c9f9212327a675cceb19a933b66768ce699df33bc6744d019a0233f2681cd03194133ee67d883b19fd341640a8d0495a32b4466b4b4d969a33da5a5cb4b19f12d265a48d0a968f2d1c6864ca399461ee45a24b3d8e822cf259ac71f16692bde57b8b10965b2cb45984af795ee2bd2596cb2d165d2bde57b89de965b2cb434a8b2b0cb62ca2593cb27164618ca60bcc17192d35ce4e189c516a9309e1b18c269a3308f468c4cc999921672656c13b195930e626e8c3897432e842d14d71960e00b26b7c2850b6130a661485a29adb04dc2d04d6b8816168a6b4c4090b45359e1db85a09acb0ee42d04d63850a16c26b0c5750b65357e197859a9abb031c2ce4d5b818216726acc39f0b3d355e2a885b09aab0ef42d04d53874a167a6a8c3a30b3d353e195859a96432dac5904d4d889e16aa6a5c4490b55352621785a895932b241694d47855e16ca6a2c1330b41350e15a85b29a8310d42d44d3f858e1662566cacd006534f60a985a29a77056c2d14d3982b2168a69bc28b0b6134d60a885a29a67055c2d14d31865a166a697c3290b3534b6198859a9a570b342cc4d2985921662693c1790b552b6656c819e9a4b003c2cc4d23886616a2690c42d0b512abe21885a8957b2af45574b5b81ba2d6a68fc0fb0476038268ec109072a167a68dc5a114c629941de4d1983920a9a68bc18704bd345622385aa9a2701240288ac0996704e409f85a10aae16ca609c5150a2616da655c27519792abe5578caa96d72dac6094a838652306c5418a95196534460e48d0f830e079257ecafd0cb9328e65187e29a1b328c3f24d0b99461f9a684c8291059341e414882e9a0b20a44154d0390a22152680c85110ad33fe4288852994332844324cfd9942219a67dcca110c5327e64f8912993b327449d4c9b9936257264ccc9912d92b8e571897498ef31dc4cd4c7198e2268a64acc95136533e665187e899ef328c3f54cf5905220c2679c829106533c6414883499df214442c4ced90a2216a675c85110b933a6650886899cf32844354ce5993e2452671cc9f122d338664e893c99bf327449f4cdd9936257a66dcc9912dd3366571897699af328c3f64cd5994221b2669cc9513692c06580877099a331dc4ce4ccf98e22692582cb050f1133361c3838904bd332e62581dd0afd332610680ab018d331e045809715892dae13b8b6b0b61331615e82b90b6d330e00d801d085532fe2ce805b197d33062ce806d197f047c0644a8984e2044a543c5b3150e2a242bc4cbd851216c265dcb07065132e65578ac6996f2abc5338ac6996b011c5604cb394b22b0a658c59d0182025c4f74caf82720562656c139027a) (ReplayFast.packedGroup 6 0xb8407e8dff17ae12cc567833b1876098a736cb1b016e045261dcd811c7a34f41568c3a9cd7167407e825e9bff166c6e18dfe9cd314040c385aa9b3314942d84e059c0a36642cc4cdd92a23372733c7771b7a1dd2732cd4f176a2c3c7294d678b4214d42998b251716359a717c0fd1c5d398e10c8d6299432544650894f193539864c58bc919c9397e44e84231135397609c815c9cb714042d54e599772098272bc1d703cd395660c81e69ca7347408a4c638466318a728c2390422097a727c2fd0b352d0e130825f04722ee2696cd2f1c8e306a6d9cb911a612f5e5eb859b1b8636cc2528d2c95a308f468b4b2d8b56116462b8d15153a10445614d858432167267cc5b30a5a12e42ab8b8c9c5314845fb4e279c4e38a467c4def9bde36145964c779b0a37bc63b4b05960a2b4264ccb0519312bf66c28afc966736145994b3d9bde2cf257dcafb168534366c28d0c99c738a46714bcd9bde2f3266ece2719b9326e7138c9a99ff38a467f4c9f9c52327a66ccd851bde3362726cdef0ed9392e6f7876e96032c043c34e4981e61672723ca53152a2b0a626c26b16d6150c6264e458a4e09ac2d84e43961e0c040894e41803a167271fc0e101ce27744fd85b49c7b0fa41ee8d3c9abf166c5928d5e9c77116422d825e961b00a45864e39830e38ba71bc5b30a5e3582696c59b1a5a18346974d678b4235943098d669c6b2c1c17480e09c67093c105826695f3033c57c4e3199aa2d3c668cdf319a138be10c825e9c5b128c2ae85729c572c3c1ce8dea9a3b043c68e85a0960b2c043c68b0495f7361438e8afa9be723746f988de9c53248c0d989249c4f25ec5c0897896032c046f7c763013e1d926c2cd850b3936666cc8def0b5138966c08c4a9c4714b46ab4e21911a05844474b5d96ba16ca70fc441087e34a251fca2f147e098a70ec50d1895386e2d08b8b1aa938666de8d509aef022c6bb4e1782120e6408b4b0998562c2270ac1050229384e2998d56984f16cc2d08d65176a2e2c2888c269bdb08546f64e0f848e300a6dac215041a36d47074e1194ae2db2707c215041a2d926fdc599161e37ea706c59b05c230146978a991b85382e2cd82e1060234ba6bfc25f04c208ec1188d7e9c13260c6c0898093b723fc0c888fc941f283c0334d819b02276a6edc1c51bb5381e44e85f1113538164468169111d380e2fb81ea9c0300fc08d89e900d537fe5928d4e9bfb01046fdc09b022537e609c8d329bef1c1c18c87049bb3376425481e49beb1b5c02986d89be723242fa88c6964f2c4c2d94ccf999e0b045934df1812a044a628c50b18a137be4468417111d37b61068ac49bd702440894b1387962c4a6f4c8a1116d379e66782c3164d28fe51f8ac49b5f156c2a98dae9bcb04ec2d94cb9996605046db4d1b9a3632e26f1cb071a5d37864648173118d377e689806a9bbb14bc6a84ddb83822b026ecc4b10b35375e0838c349bab0b542db4be9843a2fa2641c0951905374e01280270b69374617083789b9f166c58780411a5e0b842cc4dcd964a35926e5c1870b55372627984fd158d371e5348d5096132c242d94dbd86c236f25c9c01500ce276458c4b5f812213745af8b9294c316642098a6117d537164648171118d370e17d83031585370615f8c1c981f28446074b2b8b662ed46b28a6916552dde54c8b769b7f074c0ed8ac09b7b0d745634dbb8826330a6dcc5a300f636aa6dbc10902062ed26dac235158936c62d1859d01e636c469a4db38b362b0c59282fb183536c603d85a29b5f16cc09d85a09b5b2c1c1718c010b5536ae2d180fb1a6936a6020809b023536466c8811a9b4f04e42d04da580ae303a6d1cb250b422b0c0818313181936860818b169b3f0c6c1898ac29b3b060c0f64d938082364a6cdcce519a53666446815f111d365e3d180d90f4136565878d2e9b27026c5e14d91808216626c7c36b06d22b1a6c6c59b05c20bf46974c8587122eac6428d5a93c7167c14b81031862046c136826f18662ecc58d89e3142a2b026c5c59b07862c9460d4d89843a062c5b84d8780be044a6c2c657003a19626c1c777015a1dd25b9c4b516e5360656b8bf09aff28cc5624d7d97ee314252eca5f14ba355252dca5f14b63542530ca6116d92dde5298b7694cb29946ac4d7b8a5e31f26bccd570a4614d45614d7589b235d26bbc105023535d626d8ac695eb2bd42d84c9788ae16da591c94115ee250a594c98317e22602595cac717ee14ac6254af789722bda4f9c59d01ee039c4f98d5c93bf059c5de4b2f83d617cc0f44af58a5613646ab4af7896e2b0a627c0f302b92d6e2d08b5b1aa9342e4648439118d33e645588a719f222fc45d88d511a233a467389051206342c67f895119b932961ec83e119492be60668ac4966f0a3c14a8b3f8b660f742d049f393e62b141058a3504cd2f165c7859d178a17346ae4a478b3a006c10e8d5a948b29145238bec956f353455b8d1496ff2dfc11880e698e322d44674cd1916a232a5ecc891113d2f7644888a299f733ec5ee4d05900a341266cccd90fe9328e65187f495c31e443d34cdf8f221eb25e6c7690ef52cf63b48780966b2cd459e4b2d965a2f3466f8ae117b2336666c8c7798ee33446388b3f166e2be46274caf995e168a57ecafd15ed2cce57e8b3295f72bf457d4d0d95fa3432596cafd1659))) (q (q (ReplayFast.packedGroup 6 0x2bee57d8e218e7e291439e4c47988e38842cc4ee995b62c924edc8bb1142235c45b8ad313b53b9e7308cd29b9712bc6e58dd89dcb156c2b94abb957e2aec6254c3d8322061c2d582e91879381e45588bf118222c470388a49dc7202c6844e3d99fe327c4a88e3c9c67105c7194ee18206312276fc22d046e2b1276ecd1d1891351e2cd84af1a8d31ee47f819111f937966f28c7a9db72c246598b8c9a4f0ba42cd4dd39ba6349a76cc09f0225392e1718e4a9daf006c7208e74945728c40708a2b18053b5626e85a900361672769c59d01e62e0a6f8c0411be13b464508ce7117a2342767cc590a92358a766c0f70496099a6fccdf90b453b0e24381b3091616a40e48ec297cb2c1c1748be49767167c5d985ef17e93b2e0d38ec093cf279c6064ec9948a01ec5ab4ec78416357271ace350b552f8e1858be29d8b2dfc11f89f29d87060c0f24ec183ae07aa75fc59d01ee291a615c1471856167c1f585b29d7b0c0400b85989c9f2c1c7278d2e9d770e9c29a8d569ceb39d42d44eb993ba16d25d0c3a717412bfe0d58ad8992f07a40f281ab1831292e08e8d5c97632ec408f806c9a9316a42098d491a82292c16a8c9697c72f8c0354d4785d234ba5aecbb916ba28446a34b21855627b4590814b15fe053275bc4b10b353ace2928eb29d6b2e3c6c28d5a9d632c1c7584eb383623aca70cce190b3d3ace2ce8e450432358a758c4b11a5d3abe4598e0711613a9675285a09d5b16842d98bfd1b1a14445c54eab81ee02446004ea78a4a16c47228ea715613aa652283f51a672c246994ca78b4215746534ea784321672752c55707ba2ed2751cb8f1b0a320a750c1d1039a16d2622c01b188a16a274fc5b30b3e35ec2978b771719314e6298047007e344c5cf8066967f0a4414b8b3e98a701940368049173d31167208017188a314a55ccab91719377605780ab1bb9330e00b8c451985392e12485aa95df166c2588d5e9937326c5774b0196021e7257dcafb1c9529162cd833d00fa168a547c47d151d278e14a89e295072a0c2cd4e99802e3a62747ce8f0b353a2e745859a9c2f391470b4dad85c236b253aca751489379e6f385989d3b16641718c529cef22dc45c8e7711653a6e0e181c71a253a66720801b17d616a2655c5b1036232aa74bc4f71d2b11645c44e9384ea32f2748c4f70b0215ca65ec5251c8a32f2747c3011d1b0b8c6974c8b9c0a322c2d54e8b866e0bfc6974e898b3a006c055820f17612f6e5ed8e26970716740488b829d0f2c3c69e4e8584be333408085a29d0736dc08d4b598b6630ac5ac4e8187c235aa641cc830b3939fe3f78d1d0fe139f604b827302c62ef25a1ca2504262d0a73cc24b1cf139ee04b808b1772323c73cc22f175139de4588e0717b1276e4698b531b62276a73acd490c323482739c5ab05ce315a738c2131779276e73089db1206338a737c5011607127c2b94e39845e38e2532c59f0a5e29946bd4ddd9bba167a527ca4f16052c6e62c8d851aad31061258cb098772d4c67189031b63339c5a88df3119938360838114959f076c5674d7b9af6167a567c1d315ee2b545604bed85760adc5f64d8d8b42155c6aa4c0f9426303a5b7c24116dd309e0e581c90b3616ac1718ab6956316c40d88d62971316ac2098b889cc7398c2d84e2b9c8a38aa5c9cb930b392ab65568ab1189532466a88a911aa530d6254857296572cac2c285b29a7b166c19d83d31a792e8e6898ba300cd389672080669acf09ac2928d36980f12a42cd4d3d895234ba5d7c7070e0a37dc5d785a09c7b253c726cc9b13092d065a08e4c97d301f46984e3382d2166266ec7a306ce1e82671c90519c633fc66e4e2f9c5e227272bc10d023530fe5028c3f173e395a735ca0f00c939a62b58e689c5f109444d4e6989f214142ce8e691c5e16c407e861109fa158c2918e6b1752097c109859b00f638cc5f48adb1c7a34f40eb81a703cd2fa6719807b09f216742828e691c5e16c4735859b01fa097c10985010b562ea429185630c2213f45f48c071c7b38f45dc81050216359c2cf4e3d8b6614bc2cf81030b422c9471e4c07980e34f62d98d8118962c2461b8d3c97d338cc03d859d09f203f473485051cd6097c1098c590a0216ac5f485a9175238bc2d8856309fa11f460385b10b6614b46ab8e2516120fc469e4c079772044461f8a058382073c0f44e3380f613e42ce85051cd238bc2d885251cd603f412f82130a0216ac5d485230a4e15b42b1861109fa38cc2cc8a05180e30d461f8a07038207a460c85b31b0214b46484c078b360b846038c35187d38f671e8c26987f2b045cf81c503c9301e2cd8add0382370c5618dff03d2353c18985a1143a074c6568c0c940b28145058c07034e079c5c281d703b6284403385b3017a360461f8bf4980f166c6038d8c9c67025408c4e6b89f214142ce8e691c5e16c42b680fd0c2239ac2d98e331752092c663859b1596373c5e14e6b89f214142ce8e691c5e16c429285271cd616740208df09cd7166c27c85050b3a39a471785b10ada158c07e86110b3239ac2d08acf096a383419d8db0959f32b403d815c9cd7167427c84fd0c22141473485630ada39ac10985991c5e16c42918acf096a14b461d8c410afe2c241f38ba90b3e092c1548bb91866041458d4c3b8b3a084c07e8d8104c52b3e2cd859d0426) (ReplayFast.packedGroup 6 0xf742c1840e9eaf2e0411f8c6c9eab171c08b4f53879e166a64dc2191561340e6818c9b10723c3c5e64c7b90123c0463d4f5196c6316a746c59b095e3a327a7c1c1038a3d3665a8ac1022204527a5c9e9022934ae2a78d2a97f708646f74d2b8b3a39147864e978b5612bc74b4e91895e3a426e3cd851d09298e5318dc6981b16646d68d2e991b01ec0ae4c0f985a30642d983e1186e0f746078c8d181938462cc859b1b862b0c7088d4e941f315400d8a0e9a7f16a469f8d2b02be39045fd49ef971e27ba766c2311d99399e733859f1b0616725f7c5a917de3502703c8ab1c0d3c862c78f209c0706c460c8e03187d3d262d1833507ca35a274ace950b553d1e1098f109e8b390418480649e872e1c6614f418a32312a4f7cadf1ab936f66ba8cc295bf319456f8dbc968302845a04a2d84be098451689ee97b714942d8821917b5319e633859c9e7f06c45cd49df813208e44ef4f3d93523b9a79dcacf1b0235825e3cbc70b4128ae5158d5a9887038411d8c429e732a2c6a04f3787060f6c58e4f35817e01924f6ce4118a528060f581e5140227b42da4f339c8a14946b14a2b94562c62798c33b098535066a085a89e5f05142d949fd98be03dc4fe82670416084c57c4efd8a6a0e445614a2b817628aa77dc18702c63c2a77bcb791c7237a25b2c23104c5289e5138b649deb2ee45d4822d191d3bce1e78bac969b0a9c09880e696ab16cc2c785230a822b3c7634f138b3e3c4c62980b51c193b9e7738b5498e731cc5aa4cd799ae2d52620c25704b231025b2c23116c93b1e2ab83dd17193b962788ee493e716ac2578b8896ff2e0427b8b7f13e535de6bb8c331d8e2b1259dcb3b1b1d2d661488d42942b30dc5ae4a13942628545ac4bb19daa356a660ccc10bd22ec2789c59f00923c4a70ac08b1c293c861d38f20969f167c1258bb9049e331c628cc331e22041402d8bb29dcf3b9c2d94daf919205d44634c2b827630ac6d78c510b6527be51c89ee99a333546688b4e9dff04ec0ae4c4396c6310a5a7cb4f1dfd2c065808b4c99b72c0466d4afb95f61e6a59ecafb0f313bc67788798966b2cd459e4b5396a63bca5a8cb511de92bb65768ef6969b2d3477d4cdb99b63bea5a5cb4b1df92b8e5718efc957b0f1455e4ead87a23ab2777c3871ddd2a3e54785b0964328445904b5d96ba16ca790cf210b453c0e5c78f0297432e842d14edb827e3b6a75dcebb0b613cb604f83589e57064422f4f29971e0e2a793cb810a0d2f865f0859e9d9f39147674f25973e377a791c7a301ba1e82790c3d9078a2c7278fc941159e250a703c8bf1c0e22ca781c36d01ba039a5a4cb491e053b961e28ee4957316cc2978ab91c6d2c0e2aa8b029c3716841e58e1a99d333a47794ae795ce3bda6f9c5b30a5e0f8455a8abb1a953c1e45b8f06999f333c2cc4e3d9bc2338a718cdbd1ab936c66d88e311c792a4e2aa8573152632b2569c3e1081d33f667e8ad31be6235278ac5ab11be3c5278ec56517192af62ab8bfd1d3e2af41df4c3b964630ea644cb29191233926e0cdc10b3138f677a8eff1c792ad65598ab51811388e2d8847f1c452ede2d183c5176d3c6e2a985729e33262c6724f1789e213ec5634e21813a09b40894d29998a34a259ccb391c41384e2d884d91c2535066a086071a413c566e28ce29bd328cc6634d8d9a3a30dc6c64e1b8b42155c2908e1a97bb1eac5a388089917322c5ee4c3b987637a45614bf58b3a024c00b8ed114562c62768c59d002e3b42692c5a91a4235043038e331a492f865f085ed17e93c4e0838bb29e233c442ce4c8b991633ea788cc3317a5322e6458d049e1f37dc57e4ce799ce3bd25e6cb3517993c362d8821915613c2e60c81ee976f168c2c18bb69e03341c7804f09937235ca650ccff193e3282783c8d715a630ea782cb2919c92cee56f8ac499ab335477f4ef98aaa39ba773cee718e5345e1208d1695d72bac77c4def830e2dba582c7a31b1e1e82644c5a9116232245824bdb8a4a16c413a8d6693b716a44588e5f13b52c1645d8b049ca3061c7284b47968e3c0a780cd0315d32ba47804b4196c62d040478c4296832d8c562823101c939de66f8b471e0620246838cef15d63be46718f0115d2326e6818d01106e34146cb8c8b95c2328a70ec5b31c3614e470e4bdd97ba22f464588d11b62233477a8cd519fe3bfc4a88c9f129e326c5e48e4c9917322c73b4e219c422d0263dcc7b17b539fe73f8e211bdd31de7108c76966b388459a4ae599162b925eccc8b17b12f766458bdc97ab322c5ea4cd99c4239fc66c4ca39cfe328a64ccc991cfe2cea781ce7f0ff13c0664588929dff31ec4804afb95f61e12580cb010f653bf673f87fa9df739fc3fe4ef99916225277bcc8b112d3bd663d89029de731ec4824ef195f61e0a6f4ce5f1bd13bbe5c78bc51456356a768c0931ab532d601f8cb49d3f167c1d38e9e9c4f0d5c1a98ac699c731ec45588a7118223546748ad319c6389c4818eaf1da13bb60c38e78988f02445b24be3948a2f8a598cb310a112c1645088b7187731ec61d4e3198e238c261dc8d3187538162cd83d705d2353a716c3cd1c5930d627c859107ae30d264ccb01193238142d08b0519ba1eda702cb011b2e3262580cafb0f1a2c02645cc8b0b52381462385aa99331ec464c4b2f98322cba775c5210b61)) (q (ReplayFast.packedGroup 6 0x16a42f181b3074e167c2ce818703d23b7c26e84591986314c50e8e451a313b7e76f8c53143a391468c4edf817a02e45684baf9d0616741d3859f014602ac58081af0b52166c2d58baf002e02f405c85991dbe15bc71d89f2975f3a0c1d4859b0b5612bc2ce83a70b3e028c0558b01075606bc2d485e318a6070c5d7859908260b8c2b78d151dbe06440f48a1d1c8a0a9a6a2c5a1020635125d7c041012a01b408f811a960326dc74183ab035e22c47be886f075220043c6859d074e167c6c18ef10e3a1bbc6fa8b3316721dfc3ca87af1602203464c881319c233c45ea859b034e06ac5d78afd179a337c5a5880b1a1233b45738cf70b52178c0d98f67129a34ac4d386171c8a151c2918f1f1b8a1edc0488ee1168e2f742d0880915d6341c7038d0315d2229c7c288d71e1e03dc2cc8d91131633f47898bc91efe2e7c2d588dd15ba12bc1718ce91bfe397c4ed8f071142334c77388b71ae62c5446989b919ce325467f8af112a239344a78c9f19aa23344648daf087a330c7a38d5a99fb36444c58e8307520eac1d3859f0bc639144a685410a8e14840d585231e3e37143db8f0f0b323df4437881310021e342ce8d831de21c743778df516662ce43bf87950f5e2c044068ce10b36069c5d78afd179a337c5a5880b1a1233b45738bdd15d62d1c4048d071a062ba40d78ee10b4202444db81b31ece34ac4d386170b66335c5fe8ec716aa334c67e83f914de3adc25785ab030e07a2537ca6f14ee16a42cd8b15180a2acc592830f062a2a2c6ea8d411cea29347938b311e5533f653b85a107ba155c70388a71f0a235c4588f7d10de3a0c1d488010f1a16741d3859f1b063bc438e83ab0dde37d45998b390efe1e543d78b01101a32644098ce119e22f5467b8cfd0a46148472285a91ece166c30b8f491ad20ce478a8b151566346c5348b2506220c5c18a8b77151630ec6728981165214546098cc51baa2b22534c5a107ba155c7b38e830752166c7528d651cca29a453882df19113c5674186171efa16841ee8f671ad2155c2908e450752166c257832102263a946b28cb514d23c547824d919d060ea41d583a70b3e178c72285410a423c3c2cc859d1dc216840d785a91ece166c30b8f7d1d2e3dfc2d98bfd0aae0f7428b85190a162c546c883211655371674183ab0356148c78f8e45136e3df443783a710260ea4400878d0b3a167c6c18ef10e3a1bbc6fa8b3316721dfc3ca87af16022034670859b034e2ebc57e8bcd19be2d2c4058d0919da2b9c0d788b10b52178c7b3894d1a56269c64c8cf117aa3c3c2cc82e11b8a12bc2808ead0b6631cc7898f6119a62e7c46e8e951712398456e8191192e28644638ee10b4220dc66e8dff179e2b8472f8aeb169231ea756ce830752166c25786170a020e9c2cf8e450b3a2c4c77085a09b8b3a0c1d581ab0a463c7c72289b70b3a0e9c2cf8d8307521c743778df50b36069c5d78afd179a06bc45885a90bc6253469589a70b5637140308ead1eff3c4c7b04ead9c8a3a0c1d4859d19ae334c75680910229371674183ab035e16a42d5818711be0ea42cd83a70b3e178c7228f0f0b320b840d585231e3e14842a089b711623df443788010f1a16746c18ef10e3a1bbc6fa8b3316721dfc3ca87af1602203464c881319c233c45ea81a7175e2bf45e68cdf1696202c6848ced15ce33dc4a68d2b134e314c56e8a0d1b8a07047b085b319ae334c7bf8ac31b86333c63b8b491012341c6778aeb1c5e33745fe8cd91a0a34045748ce31b8238a45948f189b8316641a98dc09c5f3b842d04f7f9d0616ac5068f61075216741d3859f1efe3b842d04f7f9d0616cc30b83dd1efd3ab62d98e830a4614842a08f7d10de0ea4400878d0b3a0e9c2cf8d831de21c741d586ef1bea2ccc59c877f0f2a1ebc580880d1932204c6708cf117aa337c5a5880b1a1233b45738cf71ece166c30b8d1d186e040c2d088371d5a3a9470d855719ba2c945e789811c5e38745708aeb114a262c5a488bb19ca20247808f069e1f16740208017012a330408a4dd585ae37526cbcb3316721dfc3ca87ab19be365c5e68f0f0b412f765e78cef106e341c6cb8bdc9e0f22a445088bf1e0d2b3600c807901ea009c0c48acc9d2706c47494f85917a22ec75788a09937326c2d84f8394d20de260aca4518293c7e5e58f1f0b653e062b08bb49b230f742c48d689d0734ac2d84f79870e3a127bec59d07ee0fec69585b1012203f47be8bc3181b166c587804118193df67be8d2b0b6201ec07e83a70b3e2e5c7bc83fd07e20fec1fb80911d6e01ec0ae8e5d0b42166c65984af095a3a0c2d5818703d233e45928d8b197236b46c84f7f992e33e40f44e838b362c3c1928e829efb02442cd80f31efa01042cc8dad1d0d3df67bc8e4502253dee65a8c609ef30ea42d8859d04320ea47bc8e451ac53de61d481b10b613dde00b809301953d0e00d85a9002e16642098ab71a9a35d454e8f429d7b3af41cd8e989eeb06bc0c18a0e9e27283401f8f129e4b071c0e18f249ee7168c0798d389ee3347408c4f6f9be216627b6c18b035e283a7b5ca45007e3d7a7b4c1ef0bc607a27b3c3d30b3529465288a591a9d3d962d88b871af13d8e01185989ec3061c61f4f5f973e39527aec09b00523002569c58715a536ce6d9859a9eb739142c78f0d0b3936ce5928db29eb3) (ReplayFast.packedGroup 6 0x316458d852704ae330c5b5852f175627d408a8047007e32d460c8b58944334fc1c38a451ca23a9c2cf8b691d6a061c0c8859d0b360cdc7b6833517460e041c28b8f14422ee453a820b0a4e096c562828f054d29d61c38b8f047e099a691cd2314ea2db2510c5a90b3a167c5108a2304da084c04b8237190635741338bbd1ab616641298417002a2b7c05880b3168a2c7c023811295bf16ac56f835f09ea30bc63c4eb59d960e1c2ce8b8f192e283475a4b699ca20e1c2ce8b8f03862da40d381e3173e3ad675a81111dea084c11b8ccc9d6b32d475a8ef50116046a75ac26d012e04525b4cd3f039216ac5b48eb70b3a29141c3859b066e39447b685a9066a2e3c5b3859908263ad47098191171235345c083731c3e00747a28c41161e099c60e8c5914ea350270fc3730b5216642098d2314ea387a709c1c703860cdc5228f5f1ed63bd4035826d012e3d2a75acd3f039216ac2ce8a450b360cdc7288f6d0b522d9c2cc8413038e070c5b48eb717462b5c0458eb51b7a06447008f5e9b7b16ac55b8dbc9d6b16ac2ce8a451a7e166c19b8f6d0b52104c1fc83ff1cd63ad40c88e1317122adc5d24d3f8676166a728ce510676166a694c52d08fa355a56cca99153e2e32728ce511746166c19b85b3148a16747228ea715b234a46e685231a7e3cd40894d3f948a0fcc688859b0b3a0cdc5b3859905c20ffc7a98b0f007e34fc6a78eb70aca07ac5f68b8c9a7f34fc5d18e511b0a31641fc83ff1aae11f42cd85b307e629147a98ec51d1134a62ce859b066e291456c8b671ca236145d183351a7e0ffc1c08f531a5216ac2cd859d148a2d9c2cc82e10b66120423e8e331df212bc6e18a731a9d38ce23e84810b56166c2ce8a4516ce16641708ea71c8a12bc2808a731c66353c587811295b316cc7288ba307f20ffc0d98dcd163538ce5b385991a2202fc73581910ae22e22728c59b1a7e2e8c72881b103662e3c6418e331a5316642d5841305c20fe42d983ff15ea0cd41f98381070a12bc28085211b9a315c68a8d571576115c2148d289c67166c5c78e33190616641708d3f0b660ffc72881b117460cd41f9838707020e1456881871c8a37342908ad9192215946258a6b183a3314120826494d72e3c04f8d5b00c2044a719c525174539467288525174539467288e4515b32c3c2ce8091022534a65638e271a512fb62cd859905c20cd469f85b3148a2bdc0e984bb03b62b3c65a8bed15b23d147198b6c9923166c2cc82e1066a16cc1fc83ff07023d4c6a78c910ae6148c53585530a4229cc2d589f318ae11f422b8a4915ea37545308ac6992316642d983ff07e60e041c28387171e2e041b984fd04ca307466285630b6637346254cc597e2144c6624a6b8b320b842d983f907fe0fcc2ce8f53162a15cc29185a10aa615542908e8908fa2bd47138ac7183a299c5358ee1192139465d185b307fe0fcc5228387171e39446a58b7916fa061c74281e50a42148c11d81c51b9a3cea6a5c59d148a166c19b8f6d171e320c2cc8d3f0b56352c74c8e6b032214045c44d4b971e320c2cc8d3f0b56104c2cd82e11ea6353c2ce8ba3066a027c1a983731ab62e246a58e4108ae2a745b68d4917da29d45c3853f1dad39462cd8a451d6e07940c384af0b5535262d584130b360b8419a83ff07e60e047a98d4f1a96292454e8a57157629d45c38d751a9138e6130826703222e045c44ef7851a2de477b8e391ca22df46878a33158a28447a74a1f8a0227ca5d1c59d0b6208647228ab09a7f16742d4821d171e2e0a744c187063a0c7c2ce8b8f1586295c74485a9035e087469f809f148d3a261ba8c1c99f3391464d4a738b3216ac20985011a9634545248a9d14e637547084ec58aaa3be454c85ab1ec22e326e6c52f0b3e149429085230a5a14ac6e68e451dc216726e6c59b1ea616841ee8b8b0aae373276fcf531b9e37aa640c3a91d05392e7258b54976b16842cd8561062e2ed46a78e17961e385a5aacb0705c203826cec1af1b3938f62d588df1c7931de3778df518ed367e3838d9f0e09395e01f8e56969f16745d48b43169d30fe5d78c3f038a079261fcbaf1d060eac1d3859f16fa07940e08ddf007e30fc5aa4c1f975e307c6408edf0392079276fcc81183e3a0c1d483ab1dbe01042cc803f008e2c3c5d78f670b360e9c2cf86170b5612bc1718e8d1a9e0fbc762852303ce2c9460c8cf89903307c74183a907563b7c0208599007e011c587859d01222ebc7b3859b074e167c0c881870b5612bc1718d4f1d8a0c440c585a91d2e27cc07b8b8101c2039c0c0818f13fa277464080671c4a29847a14ec58b3a02442cd85a1186209b414e82a3054207ac76285a900363a245d18b63143e3512762c59d01223a5c07b8ec5188f082c6234bef970e2fba60fcedf0082166401f8047161e2ebc7b38a4500ba3a342d581c9183e061c0f74c1f9d0601dc03c8a45075216740488f67074e167c30b8f7d03c2307c5c78d6916160a746074c1f8b5609242ce809101c2039c58c89dd014e02a460f81d51ef53b7e741859d01222f0a5d7ce83175e16740488edf00c22f0a76fc59d01222f4a660c59d0082005c04a8cc102352ebe5808e83034e178c1d483a70b3e167405380a9175e072476f8187047a07a47bdc1c901223dec0e68a1b03a2374a76fce8316022ebc0e483ab035e)))) (q (q (q (ReplayFast.packedGroup 6 0x2dbe61881191a3a3542518cd5b14622c6258dcba30b3e16740818c489cb30f242cd4a099412283401f8dde9d030e3c7b84bdb81f60572623c213188d2d8607d8c8c9a4f344469385aa93d327a45604d959b2a2d826ecc59b095e37640c385aa9dbf3a4c2d94a278b463a8c7a98b9c9887024478d4d3387b234cc2d14a2998fa294c5c38d569f0b229c7c24d3387b234ca55ec3dd157928965128a289ed7011c7b54ef39d463bca6cfca7b1b3d38e62cd85a307b230a258fc5ab0b32106c58f4c519ece15ca55ec58f15793d0e7a185aa9aef35dc2ce4b7f8a022dfa514ca2918a13dae19d8f6a96f32de471c4d799af216c2643cc870b392d065a08c42945728ac2ce4d299a5216c2569cba315a52c0e7b38b029447288c5134f379e6e168a6c6cf671b1932e67b38cb89d1b3d9c7464f219e42168a4efc21313bd351e7b38d469d4b3d9c7524ca79ece329a6cfca7d1b3d2e8e1d38e829b8f185c7414b3b81ba2cea650c59b1be237ac2cc8b0f1c9634ba649cc930b412ec662c8bb099a3085c2d44d9f9b3e166a6cdc2ff0b3537962c085931bc9347e0508d1e96a316741058d5a9ecf3d9c2d180fb16a138267048d9a96a33d9c5ca4ef39ca23bca638cc7116a233446504b3b81a62cea4f3c1031b5127a64f489e699f3163c7864f1b803a31646ad4dc99b923c6c5634ea39d4616742c78cf89cab017472a4ea39d46167467c8dc71746301c2938ede9d47167472285251e19371e2cd8dc71d462e6c6e380411c8a2f6a6e3cdc71d012d0e77085a09d033a042ce8b43161e39146f54b438b562e8c7a98d469d0316742928cf89b8f16646e38e810b3e2d0c2d9859d19f2373472c8b1b175e344258dce51030e2e8c7a98b0103ca37640e281c11b9e377a72cc387030e167472c8b1b16dd3a065a185b3070e061c5c7859d193616a467c8e5917463d4c1d38e8107c214bc58d8e451d0a2de429182391cf63bdc6ab85211b0230245fe8e370aca154c2d08c051aea39745bb8a649def06c477b4b43870e061c2ce8b8f168639145028e7b9d6636626e3c387030e167467c8e5917462e3c7a985e31b8e39ec6478eed168631441d38a791636149c5b58cbd0226011c01f8dcf18322b0a53cc387030e2dbc2ce4c518b3a31442cf4dc78b320b842ce8cf917463d4c2d98dc714fe29e42968af71a5e16641808b0f1b8e29fc53c85b3070e167467c852d15ee3d4c5d1807b1d02167c0c38a2d0416084c72285211c2a2b141178ba91b022ff461085a0945b167c2ce8b8f1d0a2de45168239045e2fcc02d8c3318ce37a42d04af79ea62e8c1c3859d19f201ec2d98e810b3e061c5c78eb71ed22bdc76385a11e3a3a145bc8a2d047208bc02d8c3318ce37a66f48be09e3b396458d83ed1e39371e2cc8dc71b86128c7bc4d858116041408d4f798b3a01ec7a98ba319f216cc740859f0602370c5878c05062e30842d04dc79ea62e8c1c3859d19f201ec2d98e81030e2e3c64d8dc70b512b0e75b8f689d030e9c7404dc797463d4c2cc82e11a5e306c54a859f1b8e08e411784ad1586295c60e809f06aa3c4402e8e450225371e1c38dc717363de462c83871b8e16cc2ce8e591b0a30b41f68c371aae149c5b58da51cd936162ce83871ef2084c5d48ba31ea616641708d6b0a822e8c7a98d2f18362a542d98599150a2b0c52b8c1d06ae36042b28c4a9937167400d821d031628b272cc59d1cb208745c78b829cb3167472c8b0f193639146f54bdb8b3a02540894c9b8b3a14947228c9a9cb316a41ba8e58943f35ec2d94e599cb22e8c7a98a1f1cb2167404a80411785287e2cc859b05c230746978c1b14ae2a545c34e598b3a391464d4e5187563a0a647ce791686323a69fce45022928b65168d5a9443073c0e181e897472e8c2928a21036634fc2cd83371ca20e1c522859d171e2d9c7b685990b52396c7358e551c8a044c05f808b012e396272dc191030e396c4f94a219a7e166c19b8e51174629142ce8a211eda16a42938a1f0322061c2d58bdb0a023c3c4f98598943f287c6c28b9b0b3a28845c78e51070e287c1098d3f182e3bd40518a451d6a3b2c0828e9b1765305e1ff83f9143e2c6c5b58d3f1746149c2ce83870426082c6c28c59148a166c19b8e5114423db42d48b8f1ea62f6c6e68523140a3c3c2d5859905d2104c28084af18da39cc60b8a9b151e00744f681cf1a86092c6638c84951f16a45478e10943f288472883870b3a2e3c50f8ccd04c228e41278cc7047631ba50fcb8f190616642ce8a451a7e166c19b8f6d0b5206440c38a1f0b55288669f8e51070e2e8c5c78a2116d233341308525049e28e4522859d0476331c6588bb91aba27d472a8e4502293956023803f00c239525b4ca2116d2167c69f859b1ca20e1c5d183f907fe29142ce8b8f1ea636141058213043a2c6c2938b9b0b5214cc2908a050b560ba428084af18da315c55f8ac715ae2b145dc8b64940b3d847768e7b140a28245058f4d191d28862cd8ba30b3a06440c581870b5216ac29285011c8a27cc2cc80950082044a5b4c59f1a7e166c19b83351ca22e8c522859d171e3a9c7b685a916d23ad40c881870b560ba45108ad701163b2c6418d5b0b32390466184131aea36f427a83271a4631e2765c59d011634fc5228e5116d23ad40c385ab03223b2c2cd83371eda16a45d183f907fe) (ReplayFast.packedGroup 6 0x27845b385991eda16a468885ab082602445f2848108fa03ec5c98bdb080608fc7b38e6900ce2f8c7128b0f188a0ddc62f89fb1c22353c54f8a99164a32b42d04e698b3628a40d98a450b3a0cdc605833b012203ec5c98e0117b608fc7348a00970b2e1465449e18032063c7354a0193fa317c07089dd140200644f08e6a940327ac71f8a0103022e160e38b849817166c2ce8a290366302c522833b066e35942d48ed304ba283a6b2c59b01f616740488a290366302c522833716ce166472585951efa3d9c23e84810ae2359477f8cb10b66167c2978d951a9e2b645c38a5914a635ea6cac59b145206cc2ce8b670b3202447228e429acb166c2d08b251c56353a4fdc59b13f6291475b83210ad2280406a8d649817166c2ca859d01223df407d8c0b1b2a2c1c7258a2b002e16626cacf670b3a28a404885951efa103c6ca807b16be31542d4847d090238ac541cf7d01f62a0c6c58d2d0b4204e477f8a1e98ab166c03d859d145206cc7b38c55060e3b0c69784af0b5531565b38c551eea16645878e8d0b55365624284c10b52006c777807b160e3652514c5710b36167407d8a2918b2391476885991c16291419d833715623db42d48c390322061c2d582e308262adc6ba8f1b161e0c046f54f1b8b3616641718a6101223c6a705ca2918b203ec722859d1ece382c7554a299c8a28a42ce80fb1ece3aac705821917353aae0488ca09c17166c2ce80fb1da216647b383011c163a3c69785ab160e3aaa514c59b145216a411f80fb148a0cec6f98a931c7616ac79f8d109c7716a42ce8e3b198602446ad4a938b3a08fc07d8deb0122356c0308a930b5638ec6614df38b3a086452e4a298b3a006c10e80fb1ab602442ce4a9380f634426f1c11301c22c3c6f14d6581b6359262ecb6b18b206cc1418d5696bf01ec5ed4aa180f62f6a774c59b161e32d47748d4e949739145584ac79c8a0a32556caad158d284e1f08a1298c728c458c89f518c53d4e2d18ea31ea62c72658c13917b534de5b5852f1a6d35f62c08d7c97eb2fd42cc4ecd961e01aa75dcc0d02253d667b38ea31eb1348622e84c315163482779cef30b45310e6b48f7d081d39762928b979c8a37c47158e8d0b312fbe188831717de2c9252ec59b067629142d8858f01f629742918eff0b422e5c2cf8d930b3239740d981af034e16a46218061007e32d47b08add0b563a5c6ff84af1d7631642ce8ecd19622de2621c5251c8a37ac2ce4e5d8b360cec52283371cba16a47b6859c9cbb166c522833b14ba03ec2d88b970b3e372c6c985991dfe16847be858f1ece3974587803f008e3d8460c85ab03ce0b8c20981911a9e2adc18883171eca35d42ce8c4314c139762928e451bd6167252eca5d0b6214942918e450b660fd407d8f7d0b3629142c78bdb1cba32cc2d0859d189232e4592852d150e292c6ab4dff8b363d9c25782e31bfd29762ce8a5d0b621494522859b06762f6c5508b5f0b66167c29785210a4639141fa80fb1efa0cdc2c78f6716ce02447158f6d0b3204646d685a91a3a354455e85a1025e316c0738c5d0b562e0454984af1452353a5afcc590b66167c29785250a4239141fa80fb1efa166c2c7859d1da22e0c5af80911bde16642d48d5d023216ac6d68d1d095e104c6f98e18954316cc07d8f7d0b3629142d8858f036606bc2d48e450a4a2a842cf852f1aae167462c80911bd601846ad4aa18b6214945ed85231c8a39742d08a4b1a522c9465c8c490b39292e62c859d189202445254a5d8b3616c452e85b31542148452f8aa3035e16a40d9855307ea03ec7be8337148a163c72285251b9a312c6ab8f0f0a1e316461e4aa389e616cc2a98aa3154e0fd42c78dcd1576312c2878dc894bf16cc5508a5f1cd216cc2d88dcd01f62914550859b067639742d08bfd0aae148c1fa8f7d066e163c7b38dd91626349c5da8aab1aae16745438b671bfe1662555c5251c8a2aac2ce8edd1c35297e2d885210b3610041fa80fb1efa0cdc522858f1ece06cc0d785a915ea2b1c72285251cba39a478785a11c3616641b18a5f1ba12a8673485b30b3e2a846cc8a5d0b3610041fa80fb1efa0cdc52285b10b1e376429085b30b62167c297859b1ece39142928e270a8a167464d809116ce16a42cc82e102262c3c6a78ad9145229447b24e278b62167c2978d5718b2167464d8c83012216a42cc8d5d1aea2bd41708e271f0638626ccc5b10b3e14bc1fa80fb1efa163c0d98d571b321674722852118b202446ae8d5b1c3201847294aa18b6616c42978a5d0b360fd407d8f7d0b1e2a9c5508aa3156a154c55d8c4b17e237240d981af1aae16a462c8c83187b098472d85989b93166c19d80fb148a163c7b38dd91b9230f465482a504c529762d983f50b62163c52e859f0a5e2dd47be85b10b360cec52e840107ea163c2d985b10b3e14bc77584f9148a39142928523154a2fdc5638d6109ae355c2ce851f036602440c8811303ce011c5674aa58b6216cc2cf852f09f23d9c5528a5b14c60de41708d930b3129762d9840107ea03ec2cd8a451ece14846e68e5d0b42155c5fe8bf70a1a142c52e84f90b663d9c2d0855717162cac18f837894c716c42cf852f1dd6298c5634ef7996a37aa65fc0690bc601b26d4c59d01222d9c6d48017008232fc0344e7b80522fd2707ce0f01c13a162d4801b1ab5)) (q (ReplayFast.packedGroup 6 0x62c5074f4b807e3d2c0354d2b9a56024410c80f71ab534ae0488d17036234ac7228f67002e166472180f7178e2dac2d98ebd19f228a450880bd051a28dc7598deb1c02011c6f68e031d4e302c65d8e0e94233acc7228ebd19f228a45b585b3178e03dc50880911a2e06c46958f671bd6380402380591bda35ac7538c5b1aba27dc6da4ebd96d616cc5e380911c8a005c2cc8e43003616a472081b11ece16ac626841314c23af45ef8b6d1bd600fc0238e55183206440f58eb71a9e295c7a1821914952dae07b809116d608646ae4b6b942206c472280bd051a04842cf8d1d1a562dac61b8d5106ba0d844fa80f7002e166400d85a91eb616ac74b8d331e2e35fc0c88b889eb7345c7b38f5b1a56284461b8d6b1cf63d4c58e8bc71c8a00540d88b7d1d662b346f54b6393ee2d8c7818ac4978f0244722805d1d66044a6dac0bd1b6a2f1a508c0911c8a3acc08c4ea19d4232d40ea81d90b6937b65228e7b1c052b360488b8f18b62b340d88d2b1c8a34746f68a4b051a35745088ddd13f2383c65a80251d4137b60488b8f18b627dc6f68db5147a3c0e7818d8c9f0316845fc8f809d4f168c7518b569b1f363c2d04eb38a4a3acc2d84f559c8a0e647b88d1d1ea92fbe5f7859a9b97372c2cd4e4b9c96166a5aacb550b35396e72d859a98ef1c7463b4e979d2e166a7abcf570b353a5674a859a9a07166c38e8d029b2f166c38e8d969d7b3af42cd4f6b9ed6166a60acc150b353cc6798859a93e727cc2cd4bcd8e3a2f3259ac71d16692ce638e8b38986b30d42cd4e2d9c5a166a758ceb10b353a7674e859a97132e242cd4ca7994e166a721ce430b3537de6fb859a9b47368c2cd4a6194c2166a6d6cdad0b35370e6e1859a9cff1c7473f4c6d98da166a592cb250b3531d663a859a997732ec2cd4c299852166a5f5cbeb0b352e9e5d3859a97232e442cd4e9185d2166a7b6c4a30b3534ce257859a9d0312a42cd4c4d85c6166a646c2e10b352ffe1e3859a962b2c542cd4e7b8676166a5b7c3390b3538c619b859a9857182c2cd4d3785f6166a799c3010b353c361ea859a9bcb0c7c2cd4b618642166a5fcc3170b35351e188859a9a2f38ac68b8d4701e601ec5fc85b3172a3df45b08b091962167c6f281b11c8a08647868f331a6e0a342908c2b012238c45b74d178b3639146a380f30b42345c03d81b11cf6167c5ff8091191a2d9c6268e81172a34cc0898e010b3235440238f0d1b5a14842918d3d157a380c7b68e970b512af655e85b2991b39142928f0c97ff03cc7be8b949cf703cc73d8f7d172939ee2cd8d17036201ec7228d471cf63d9c0798bff191a04fc65985b31d2216042d580911d4e31345048acb02263b6c5be80471b7d32360798c8c97ff03cc64681b10b4239146a38b09027e32cc5ff8edd0b6614a465e83931af92ffe6598b090b42351c7b380911aaa166c73d813f0b663d9c6598e910b5616040798c4d172a2ffc7ac8b7b18b6332459d4d179a8e03cc5ca85931451351e10c80f31a8e345c2d54d47812208640798d5d0b3603cc10c8d47148a2b2c69a81b1140612bc56383371eda16a44f08bfb189e3aa44ff8a350246276459081911ede38fc4f58067182216647678d631b7538fe2cd89ff0b6a38fc5c0823b13e63d8c6014f6f8b3606c410c8e5b1c8a3ccc7b74b218432079c6bf8b211c8a3ccc5794a038302079c501826093b300544ec8066958f06c410c8ac6946b166c52280f3159634d419b8f6d0b52086451a8a3716f231ac6c985989a8f166c25782191ece03cc7468d471a5e16645838d1f1eee300c51b8d67172d39ee5f280f31729302e254859a975b3d9c6974b19895a166a586c249161927c64fa89f116313bfe03d80fb07b20f842d08eff0b653bce0c581870b560644291859b0b522c3c020859905c62fbc6a74de39ece391411f85711bc53a162ce8c5909ba3a12514c59b1ece394419b8a291d463bcc2078ec9185a2f6a514c59d14522eb40318e451bd52eb62cd8e511ece2eb4514859d181616ac73d859905fa024455885b11cc60cdc6ad8a31145631642938b071c9e3ac46f58d8718362a147118e471b160c342d082d919a23d42711c59b1ca2355c17e833715b6388c5488cb50b660c340e782d91d0e36742d44c0b8b3628a42ce8337172d398e2cd859d01223d9c19b8307091611fc24185a900362e0c10b820f14562c1c6978d8b0b423d4425785aa956328a47b38e51175a39142ce82190122356c0318dea945328a42928e45156128a62ce8525043216c26b1c1b31c8a08642a68d62975b166c5c780fb17592f965f2859d145206cc722854d1cc52f965f28c0a9c6b166c75b81c91c6a353a5f2c5250b61302e6058b0916bd302e2ce8a290366302c7228e62981716740488a291ece302c11f8be501f63df42ce8e6901c22c1c0d98a470b5211f4245807b090212147008b9317b628047668a829cd33a8c2c7840e97cb166c605859d012228a40d980fb1ece291419d833717b63db46888b671c022e4c2d485ab0b322f9473489fb17c6396c5c24be38b3602442d58be5090211f40d98a4516ce2f8c7128b0f0ae216642d584131c222a6473949fb836629144f08b670b323db42d48d110b56104c240847d047e024462f8a0113f62f8c7128e1118ae2c3c54cca9d1a9d39a62cd859d145206cc522833b066e) (ReplayFast.packedGroup 6 0x290c7b44b8f9d6637f26c4cd2b0b6236242cc8eb31bf93bfe27b8c6c9b6f3d9c6148a5d081d36262c78d891b6e167c77f8b8f0b522d5475b81c90a363a525aace4516a92e3e6c4859d0122163c6db859f1dfe2e3c72583f31d462e8c5448b0f1cf638c45228f67035e006c5e28eef17062e4c0338a31042e312475b81c9038616ac65a8e6b00aa01340c8818d02fe2be46a780e7170208cc631829f18ea34546328119153a10646a98efd1ab12be657c8eb8989339145aa4db78b3a36dc7228eb3189136de544803f008e362473d8e31148a3d9c08185a10ace36dc61b85b31ec216ac74b8c4d0b52148c7928b2e9b6f040c2d08f671b6e2d846f28d1d151200fc0238d891a56163c5f28e7b1c622dbc52285210a462c947928ee91c3a2cbc64b8bd10b5206445d784dd1e6e2fba70ec5a10b3a163c73d8f670b663874543852d183e320c6ab4a898b3a02445e14d899b122a242ce809117852a2673d859d01ee02440308a891ab631645d78c5e9b1339ec6c48b3f1a7e307a6c4ce7b1c6229146c48e4114ae39aa6c4ce7b0b3a36242d48a451a2216ac2098e3101ee02445b38e4b1d362c3c5b68a611c6a2bba52bce7b0b3a36242d480f70122356c62c8e5b18bd38d6587859d01ee08fc2c780911cf638c45228f67038638d452b8e2518a6356c2cf8c591dfe3a8c62f4e25812208fc73d80f71ece2c3c71a81c31d6e29146888d890b5201647a18e25032230e462f4e9b9cf62914718859d01ee02445c98d890b5208fc2c7806b15de3a6c2cf8eff1d463aaa577ce7b148a07942ce8d890b5238c407b8091172608fc72d8eaa977f07145df8aee976331342cc4bf5802e30925aacd2b0b622e8c7b3859d16aa3bfc0488deb1ee22e3c7518bf5161e2ec460c85b307c214bc6ab85670ae2148c5438d4f164a2d0c74f4c1996aa3bfc2ce8091171e37ac01f804702323d9c60c8571194230545cf80610522318c1534b559a5614942d84f11961e045a4efc017012a277c7884f259d6e070c7748f24974f3d9c7518e7b18853bfe77f8ba31ece3b2469585b1174e3acc7228a5d1e422d545ce85a1194a16cc5108f6b022e043464b81c71ebd3bfe5d18f6718863bfc5ab4ca59c8a0f646528ba31ece3b24509823f054d284e0c88a291d6e17dc0f181c3038e284c6088599031616a42b78b8896ab168c5d18b1c974f3d9c73d8ba71dfe310a63ec59d0122291a583cd2b0b62163c0c382411ece2c1c2cf8ba307c214bc7598bc30a46364c7b88b0f007e166463e8b551d0e289c6008d51181a306c6b58eb10aca2ddc03d8c9717193546695859f144e16c42c78bc30482364c2cc8b551d0e2e8c1f0852f18fa354401f8b0f0a42148c7598f67148a2dbc50e8a5d1ec22c7455e8a6d0b42288c52a8c1d14b616747968c47162227bc1c685531e823ca252ac5b10a42148c29783e11746163c52a8a67156a2ae2533ca670b6235d465b8a971ec92ae62a98ab918a22a346344a27974616c47b38ea3144e29745694b07960e3acc7518d2b0b62163c7b38f71023230c46eb8c371b1a16847528c43076a0dc450e8b6118a12c1e69585b10a423acc6008b071a563d742cc8e431a7a090407385b10b1e061c7b38f71023230c40898d8f186e36342d08f811d4a03746a38b8715ea30fc02e8c869b1f039c08c8c311b1e363250ec2411cf6061c52281c91a223da45cf8a1d1c8a0a9a59fc59d01ee02445d1859f19023d9c61683ef167e31845878041181a32d42cc8eb715b6392c60d8a95166e278c64385a100ba01841ee8bd71d8216ca54aca951632368a59fc59d0122320459f8e4502252cfe59f8a0d140e0fbc2ce80911d7e16a407b8f67008230342cc8eb7180e307c72d8c0f1ed13186616859d01ee02445d1859f1902318408d8e211b0a30dc6bb8b3716b934fe69f859d012203dc7288c811746167c6d485991d7e16a46e38ea31ece310c5228e5b03c934fe2ce809101ee39446408ba30b3e36a42cc8e4b1b8e3a8c7b381c90386071c2d58d3f188629146298ddf161e31141b78e450ace2c6c7b88d549a7f3adc2ce8ba30b3e32047b38c2d07de3aec606826d053634fc6308d85142938960e38eb71a5616c42c78a291ece3a8c7648b670b3216ac20980911c9601ac7128b0f007e32d45f58b6d1c6a2b6c1bb8a5717122cb40c88c391ebe378a544c03f1a5616c42c7823f17ca2e7c5d781c31ea62cfc72282a698bf34ac2d8858f1b1216a411f80911ece03845838c5f1c8a069c7598e2b0ae22a2408c8d4f196a2f040e185b3169a148c6948b250b41317e11f80911b1216a45228e3117263aae7558e3118be03844ee8a4513c22d9c68885990b56104c58389fd1d4215c40f381910ade3452755ce451d66044a6f1c0911a5616c42c78a471bc608fc2d98be51ece39147598e2b0ace15c408981191be23aac61b8599148a30a47a98e4b18be27f407089dd184e2d446ad821316c5309e2cc85a91c82005400c80611d4234440f581e70b5606442098c4514c2309c5578aa91559378e5f28f671cf63a9c6f14c839a5603dc62c8d4717f216c40488c831ab62e0c76a85a915a22e1c2cc85ab0826316476a8b71032202447258e2b0ae23c6c6de4de39d66378a509cc2d1a26167c6528a1313d12f1e2d48e970b312fd65838e4b17e934ae695859c941f28a47b08e970b52))) (q (q (ReplayFast.packedGroup 6 0x3cf45148e4517ea279c695809b0082168408a89a717f2157468e8eff1d4a3b9a79ec5931e792fd67468d930b4638b456e8bf51d263bfc29285551dbe16c2749c9b71316391429285290b6226a47498ee71ade335c1088e089e7b160c2c78f3c9d1b364c6c485a297eb178c5fa859c9b27364c07d8e8d176232bc2d04e2d9c5a3dcc74881391b12168a748ce2d1d2236242d14e918b423dcc5848bf91c5a3a447b38ca71c8a2ffc65c8f55022e16645878c4d16952ffe5408a7d194e16845fc8b9117fe16641cb8e05161a1672716cf731d223d9c71684451b4e16845a58db31612364c6538397176136ce53d8f67088a29f45408db3169630ac5c04da79c5a369c7488f730272168c5148b809b4f3dcc6d385a1028a04e42d985830b45369e7b98e2d1b4e3a442228f6714fa2a0456e8a7b1b662d2c5ff8a451b3616645fa859c9b4f27cc2d18bb11b4d38b67b98e9114fa2a045c88e2d1606168c09f8cb30b663b8c2c085b117f61672581c9f31c5b38b45818f2f0b413dce7488f7316be2a842d18b8118a2391450b852519562c0c2d94c519d223dcc5af8aa11702168c53e8a81172227cc6288e451d152e062d18f571ece13dc2228b811a5616c46d68a7d15022e4453d8db31a5e16845878da0970313dc5c08187145e11142808f6714fa2a045c88a7b1e7e29146d98e8f0b422d042cc4f3f9702061c22185011ece29f45408b9115ba3cfc61285991d1e3ccc73d81e51cd605dc72080e1013e3a72612cc251822170c02480511a26376c0b28e4515fd2d7e5af8d890b4536ae2d08bf907ba3992745c5a30aaa3a2c2d98a451cf6375c7b04f739c223dcc2ce4bff94fa2a045c88bf917fe324e6268f331a9d3a467488d890b4603ec5ca4e919d22364c6498bb10b4203ec6574bb181f62fe47b38a7d15022e4453d8e451762357c5228daa97632c3c0898d3501362ec45f44c939d223a3629285b11a2e16726c9cd930a4a16c468b859c9b273d9c53d8a7d150234ac2d88a5d1b2639142cc8c4d1d1a36cc5878c929d233d9c74888dd1a1629f45408b911b3e343459c8a7b16462b742d1886f1e1a3acc40089f31a56384464c85b10dde39142908df515fa2cd47888afb0f5e336c571880d101633cc6788bd51d16291473d894d162e168441b855d1dca2e642ce878d1cce2b9c0488bf51a122f346758e770b32204c62683d91cc92c5e7b3810313ce2c5c2cc8b0f189a353a745c5a31a5616c472e859c942f14942d885831d2616ca77fcf670b263bfa786cbf90b42168c69585b11c8a1494770859c9e231e543cb878b1b062f32748ca7d15022e4456e87b71d223c447868a171d1639bc6988d4f148a3ccc2cc8bf50b3939be54f8d891e1a149473785b10b063aba50bc7b71e22285c2d085a300f637e250bc5a3142e04e42d18f0d14fa2a045c88e9117f2353c50b813f0b662c241cb8f80942f29f45408a7b142e29142d18e491a753c4678885a3175a291407d8d349e231edc7488a7d15022e447b38d8913e639bc722855d153e16846a781031e212eb63db8e9114fa2a045c88a7b175a285c58785a11ece040c09c8bbb0236037c6b64d399cb234e47518e31176e3a9c7418ba31b8e32042cf859d1886364c0488e2b172e39141ee8599022616ac6eb85b3191a011c6e78d3d1d6e2c040c38f0a9d4f34e44f98e311cb23a9c03d8bda976f362469c4e319a72362469c8e7b148a38c45db8ba31602371c640859f0b3a36a46d68599141213e45078dd9164d2ede5228bdb1a7239ec7518bb70b662c742d58f2119ea167c7228dd71ec12c767518b1d0b3e27cc71c4b1d93e634cc2808e911d462edc2d98e59163a31b472283b1075e32ac70283790a4a2c3c76c4cf599023a8c5db85b31e42167c722852519553c867518f2119ea16c2757ce930b6533de759880099eb34ac2d14d099a1233d440888091bea365c5a34ceb99d633dc75788a897cf16745f38c669bc3381c7c288d711be33a42d588a71e46378471e8c8a9b973a045808dca9c2327cc5144a179cb23a446d94f5781ee1672771c61b18a12d2e7b68bf91a9d2f762d98ee71e0e2ba4437813f15412cce5998b390efe365c3ca87af17ba2d2c7714b2397962c8c2d949f39a56163c2d84b4180522d025e1c0f7012239ec5228b0714633d842d94dad9cf634ac2d8858f14523d9c2ce809101ee3afc2d48e450a46364c71581190b3236b45188bc3170209044f985ab032218646998f571a9e2a7c73d8a451ece39ac0f281e71c82285c7088adb1ded2f0e73d859d012234ac7228119146203dc2d8858f1b2616646d68bc3008e3dc42918a5d148a3d9c5b789f71b9607940f38b0b142e3d4c7748b1b0b4127de2ce809101ee039c4fb821304bd27de4fb859d01ee28fa5b7c59d012234ac2d88bc3008e364c2cc85211c8a3afc2d480f716de29147b38191030e063c72d89f31b9616ac07380e10ac627746b8802f168a2c7c7388b7f18b2311c2d08b5b07b63bca518cd2b0b6236242c78d930b3216740488bc31d7e16a407b81b3160201845188d5b13e231641098c5d158a355c1188bb91752396c0ef80e7188e28ec6a180dd1b192ee65dc8a411b9a16ca6c4ce451b112ece02c8bb29b133acc6c4859d01222e3c2cc8e4301ee392c5d68deb0232279452380470b52302e75b8e4318163a342d58187160e) (ReplayFast.packedGroup 5 0x371c7b384bf161e04546af8bd3002e00742cc8d211b852f4e5e9811f197d357e7408f671abe32ec6908a8b1c823492587cb0f0082357c79c8598991f167464080911746167c72280f7191e39e470a810501462ecc6434b739d0216847b383dd0aae2dcc25a8a4f1abd3afe2d88ebf0b4239142ce80f71ece14940488c7d0226395c6f885a9008e16645e18c0b18192f0e5e18ce49d7f16c42928e450b3a03dc7b380911d7e39ec7408eba9d7f16740488ebf0b5227cc2d88db71c8a03dc7b38b871cba16ac7088d6b00f62f6c58381191ee2316c2d9812f194e2b52708c5b11b1216745c38e5d0b56061c120894d1c22024475f85a90a4626dc37789f319ee36dc3db878d1bee343459c8b3d19b620344d38c991c8a03dc7b383dd07b216cc639859f10262f2c7bf8cd31eda37d46c18ee119c22ccc03d85e31d9228945a78afd1b2e2f3441b8cf117322bb443784dd0a3a2d1c5ea8ceb15d620246838d0315d237844ef8c8717ce166400e8e551ce231fc7068efb1a6e2efa5c3cb871e0e16cc522859d01223afc2d4803f00823d842cc8e971b592e1e2ce80911c8a044a56ace110b3a024475f85a913e616c472280f71efe061c7b08ad502222e1c6bc8e85191d3c1e2ce80f701223afc2d48e451e0e01042cc8b0719cb3a5c6d64f078122044a572cc99193a3bc466d880d19c22e645728ceb1bee228478388b719ca234c4c1898116522d4c63885111bce2f645828e7e9a4316a47408d209b6f36dc2d18ea30b1e14945d08e591eae36b46b44f579b6e168c7ab8c2d1a7136de30d8f571b6e2e525d0cba11eae2e525d0cba10b1a2e9c73d8e591b1230d42928e811c8a0ec46028dfd0b312f1e2cf859d18fa3c3c7bf8bc6974336e4751858b1b6e2e842cf8a291eae396469c8525185a30a46218d17148a167463e8cc11b962c0404885a90b3213e47228b151e9628c474a4db79d463d5c7be8d39185a34ac6db4d179b122e525dfc1c1177d3db67b685b11a2e34ac2d14d179eda16c468b859c9edb14947b680910b393db67b68a45150216ac5c885a31cf62b747228dd7173e2df461881131ee2011c5858ca69edb3db47b38e4514f61684770859c97232e4407d8a5d196129ee53d8a7d17f2357c6028dfa996301ec7b68f6714f629f45ed8cb1161216846538e171abd29765228a5d1a692e4669585a31a2e1672540ca7d15022e446c985a31ece3a347228f3d0b3231347168eff0aba2a7c2d08c931a9e2c3c08181169c5b3cf42cc8c4d1d1a38b46c985a3136e391453e8a8117223b9c2aa8d2b0b6214942ce8f671dc202446d54ee79dce34ac4d34f3d9b26168c7168e8d136e)) (q (ReplayFast.packedGroup 4 0x3274290852315fa1edc5ea8bcd19b62d1c599880d10122bac6708d071732340c5738ae919d6381c7c288d71cba29141f78e7b1e1e25342cc8c3f0b56237474b8d331bfe3134674898b14fe397c59188a117ba2b9445b8557162a334c4698e6519ae3c246738bc9192a33fc57889511b6239345ec894f19f6327c6828cd51946233463b8ae11192379c791843d1e86321a61fc187187d39762d88ebf1902148c7228b1b0b4215046e3859d1cba16ac0c38c7307ba155c6b48e8116e6323c5c64d699d7e3df47b38dc71902391458d85a118e60f746b48d890b62167472e85ab030e09042908541174603dc61f8ccb169e37bc5d48bfd04263602665c5570a32146c6658b151d6e3da2639cebf190236242d8859d1cba16ac0c382411efa21bc67b8c991746204c7228b1b106e32745ea878d0b3e360c77885a11b6e1edc66d880d19c22e645738ceb1ca237d43778d97168e20246838d0315d22ccc5758df715fa2f3429189b71eda02444d380f71ece16cc6398bcb19a6323c7408bc7129a2c045128de11846277c6438be70b3239541098e711cfa383477d8ac1177e2b6c6e14e819d7e167407b8c7d0b5216c42a58dc71d022c3c22e8f30961f3afc6408e810b62167472e85ab0a46391458d85a11746167c7b68e5101ee31f4048854b0a8e) (q (ReplayFast.packedGroup 1 0x167407b8f670f1a16c44d38ebf19023df46e38e51174621bc377859f10262c6c6c4809118fa3db46c18df50b4220dc4db85a911623bc46cb8df71b6e) (ReplayFast.packedGroup 0 0x1b7234ac67b8c991c8a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2020000000000000000001000000000100020002000000001120200012000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2020000000000000000001000000000100020002000000001120200012000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2020000000000000000001000000000100020002000000001120200012000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 28, 45, 53, 56, 60, 97, 113, 128, 168, 245, 253] 0x2020000000000000000001000000000100020002000000001120200012000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 122 ≠ false
    have hv : Q7.OrbitH7.ext p d 122 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
