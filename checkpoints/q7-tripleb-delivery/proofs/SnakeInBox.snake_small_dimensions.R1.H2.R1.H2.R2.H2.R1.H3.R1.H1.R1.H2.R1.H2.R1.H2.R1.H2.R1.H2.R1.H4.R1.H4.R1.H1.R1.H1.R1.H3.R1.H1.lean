import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c437831) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0x13a2644a893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11e80c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021fc3783f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2dc598a7) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2744681d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12681c)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1dc39857) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722844c889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd0d9a244)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1c22844f899) (leaf 0x14685c))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xe95cb252)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec39833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x120810)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13623445883) (leaf 0x114621440))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822e45b8a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe35bf24e)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc611421803) (leaf 0xee1cc33863)) (.fork (leaf 0x1762d459833) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd7da8248)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3a473867)) (.fork (leaf 0x16224447889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb8d6a236)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x87)) (.fork (leaf 0x15629c51883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xf0dda256)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61d439863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x19222424809)) (.fork (leaf 0x15229c52889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11f80e)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x18628c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4d897) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xe05b9370)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee19c2b847)) (.fork (leaf 0x1e22c456831) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da394668ad)) (.fork (leaf 0x1762744d893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd45a1246)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e27c4888f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb4d62234)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023fc70881)) (.fork (leaf 0x1c22844e899) (leaf 0x14785e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xed5d3254)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xde19c17827)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x114197) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x121892)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xe65c5388)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2cc51833) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17a2844e895) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdbdb024a)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12e25449883) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbdd742e6)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x6a054)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xf4de2258)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xc357f2fc)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da394568a5)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xdf5b736c)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c4568a9) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x140850))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd259d338)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c48821) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xeb5cf252)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1422741081d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcad8e240)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x15626c45883) (leaf 0x115623444))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1a233c668cb)) (.fork (leaf 0x1722dc54839) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x128820)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x133836))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f44087d)) (.fork (leaf 0x1762dc59893) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd9dac248)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1a224446889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbbd702de)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x5702e)) (.fork (leaf 0x1c62cc51883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12c828)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61dc39863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xde13c1780f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc758723e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846e8a1)) (.fork (leaf 0x15226444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1be2844f88f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12789e)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e43a869) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd5da4346)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11018f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb6d66234)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x20238460881)) (.fork (leaf 0x14227448821) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xeedd63aa)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2b45288d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22644b889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xced96242)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15a2744888d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3ac728e3)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1822844f89d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xe7dc8250)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e634c59873)) (.fork (leaf 0x17a2844e81d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdcdb224a)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16626c49883) (leaf 0x128649276))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbfd782ee)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x12d8aa)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e636c69893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x12620c09803)) (.fork (leaf 0x1161a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc2d7e23c)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043c871) (leaf 0x110619268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x144681286))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdedb624c)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1be36c6985b)) (.fork (leaf 0xee1cc33837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf61cc1d833)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xd1d9c244)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44680d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb1d5c2b6)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x110a1f)) (.fork (leaf 0x1822844f891) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xea5cd252)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61cc31833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62b45588b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc9d8c240)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e639c728e3)) (.fork (leaf 0x13623c45883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822e45b839) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe3dc037e)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c440871)) (.fork (leaf 0x1e62d459893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x114a27)) (.fork (leaf 0x17627c4d81b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd8daa248)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14224446889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb9d6c236)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x4f01e)) (.fork (leaf 0x1662ac51883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xf1ddc256)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61dc39863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a452889) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1aa2744a815) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc658523e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023846f8a1)) (.fork (leaf 0x15224444809) (leaf 0x13583a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2844f897) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe0dba372)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021e43b875) (leaf 0x1328b4))) (.fork (.fork (leaf 0x10613f) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3945686d)) (.fork (leaf 0x1762744d88b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd55a3246)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e27c4780f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023f460881)) (.fork (leaf 0x1822844e891) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xee5d5254)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c23646a899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2b45588d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422644b889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xcdd94242)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4e899) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xe6dc638a)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1422744681d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdc5b124a)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x13b846))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11d88a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x79072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xf5de4258)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea35469895)) (.fork (leaf 0xf61d439833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc4581300)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be35c6789f)) (.fork (leaf 0x14624c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xdfdb836e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x106605262))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x20230440841)) (.fork (leaf 0x1822c456831) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123816)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13e2444788b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11a804)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844f821) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12a8a4)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 13 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x15a29416825)) (.fork (leaf 0x1622b4558a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d632c5586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xcbd9031e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13a2444688b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1be36c678cb)) (.fork (leaf 0x1722dc4c839) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14585a))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xe5dc4250)) (leaf 0x1de37c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762dc59833) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422744d895) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12589a)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a22c448889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xbcd722e2)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x5d03a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x149862))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xf3de0258)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc31833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3b47586b)) (.fork (leaf 0x13e2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc7d8830e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023846c8a1)) (.fork (leaf 0x1922a444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ba354668c5)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be27c4d897) (leaf 0x148689288))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe2dbe24e)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021e434839) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762d459893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1b627c4d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x124818)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x12223c46889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb7d68236)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x85)) (.fork (leaf 0x15629451883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12b8a6)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 6 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2f45688d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1722644a889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x122814)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d639c718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x1378be))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1de3ac738e3)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c4e821) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x129822)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2e45b897) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a2544681d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xdd5b324a)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc0d7a2f2)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14a864))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xf7de825a)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c436831) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x11620c05803)) (.fork (leaf 0x10f1a5) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x13c848))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11e88c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x16e2cc53897) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12689c)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6585b)) (.fork (leaf 0xee1cc33857) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b22844c889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd159b244)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2744680d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb155b2b4)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4c821) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xe9dcc252)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61cc31853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762b45582b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x120890)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d639c728e3)) (.fork (leaf 0x15623445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822e45b899) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe3dc024e)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd85a9248)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a224447889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb956b236)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x4e01c)) (.fork (leaf 0x16629c51883) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xf15db256)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235462895)) (.fork (leaf 0x1e61d439853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11f88e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x116a2b)) (.fork (leaf 0x13224444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4b88f) (leaf 0x146685286))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xe0dba24c)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x106a0b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xa213c2684b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3946686d)) (.fork (leaf 0x1b62744d893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd4da2246)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb5563234)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023fc60881)) (.fork (leaf 0x1422744c821) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xeddd4254)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x620bc1682b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xcd593242)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d639471863)) (.fork (leaf 0x15a2744688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1822e45a839) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xe6dc6250)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62dc59893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17a2844e88d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb035e)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13625449883) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11d80a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x73066)) (.fork (leaf 0x16a2b4528a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xf55e3258)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea354698c5)) (.fork (leaf 0xf61d439863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a472869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xc3d802fe)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x18622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xdfdb824c)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b634c4d85b)) (.fork (leaf 0xee19c2b837) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622b454831) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xd2d9e33a)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x10f18d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb355f2bc)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1822844f821) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12a824)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 13 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x7a0d416825)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xcb58f240)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ce39471863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13683c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1f22e45b899) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1288a0)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12581a)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a228448889) (leaf 0x125643274))) (.fork (.fork (leaf 0xc214426811) (leaf 0xbc5712e0)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x5b036)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12c8a8)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3746a895)) (.fork (leaf 0xf61cc31853) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3b4758ab)) (.fork (leaf 0x115195) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc758730c)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023846c8d1)) (.fork (leaf 0x19226444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1722dc5a899) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe25bd24e)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e43a859) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762d4598a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17627c4d893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd65a5348)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11318f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11b806)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x5)) (.fork (leaf 0x14e29451883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12b826)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23646a899)) (.fork (leaf 0x1ea1d439835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422644a889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xcf597242)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x13783e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ea3cc728e3)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xe7dc838e)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xdcdb2362)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a626c49883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc05792f0)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x10c16f) (leaf 0xf75e725a)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 15 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b2354698c5)) (.fork (leaf 0xf61dc3a873) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x14620c11803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16a2744a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc357f23c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1be36c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16e29c4b837) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xdf5b724c)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be36c6585b)) (.fork (leaf 0xee1cc2b837) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1722d41c835)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2744d893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd1d9c336)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e63ac71863)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb255d2b8)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1c22844f891) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xeadce252)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 13 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc29833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xca58d240)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce394718c3)) (.fork (leaf 0x15623c45883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xe45c124e)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e440879)) (.fork (leaf 0x1762dc598a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd95ab248)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3a473867)) (.fork (leaf 0x16224446889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc214426849) (leaf 0xba56d236)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x5602c)) (.fork (leaf 0x1c62ac51883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xf25dd256)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xda1341680d)) (.fork (leaf 0x1d22e454889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1101e9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc6d8623e)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846e8d1)) (.fork (leaf 0x19224444809) (leaf 0x1358ba))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x144858))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12781e)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e43b839) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x10b13f) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2d459893) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd5da4246)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x139842))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb6565234)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023c470881)) (.fork (leaf 0x1c22844e891) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xee5d53a8)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d439835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2b45582d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722644b889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xce595242)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d239c728e3)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4e891) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe75c738c)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43a85d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62ec59893) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xdc5b1360)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a625c49883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xbf57723a)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12d82a)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a472869)) (.fork (leaf 0x1aa2744c895) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc4d82302)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x18624c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xe05b924c)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbe15c27847)) (.fork (leaf 0x1622b448831) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x123896)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2444788b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb4561234)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0xecdd2254)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 13 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2b4558a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x121812)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d6394718c3)) (.fork (leaf 0x15a2444688b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1f22e45b839) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xe65c5250)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746a89d)) (.fork (leaf 0xf61cc3585b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13a26c4a81d) (leaf 0x142854))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdb5af24a)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x340580a012223846010) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbd5732e4)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x6604c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1498e2))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xf45e1258)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61ec39863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xee15c1b817)) (.fork (leaf 0x1762b45588b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16e2644b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc8589310)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x202384688a1)) (.fork (leaf 0x11e23445883) (leaf 0x11462126a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da394668c5)) (.fork (leaf 0x1722dc5a839) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148689510))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe2dbe37a)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021e42c839) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17627c4d88b) (leaf 0x141852))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x124898)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14224447889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb8569236)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7)) (.fork (leaf 0x16629451883) (leaf 0x148860))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xf05d9256)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc39857) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22644a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x122894)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee3cc738e3)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822844f899) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1298a2)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021fc3b83f) (leaf 0x134838))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2e45b837) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2744a81d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdd5b3364)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc157b2f4)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2b452825) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xf85e925a)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x413c59a508fa09e2cca828d051164d41168288b24a0b72c5c82d90451611423682d8b04a1172774300508993ba1462843c9e109ad42164ee84c8a1072774263508193be021a83fc851155a215283ec9950a2619e283dc7fb20f32204427507793c6011405b507585f2405a839c5c50b8e2802838c72d12022352837cf0b202d41b6810850b0fe213fa835ccf50e9633da834ccd7204a3362833c15d13d1419646188c52031418e4ae88f8a0c32cf459f90418a2a27c281dc52d010a27aa81ecbbd20462efa825cbdb17ba411e4f480f901f627ac30789f2a0872f2c5168bcca07f2fdc5fc904d825627a2829cbe920562faa82ccbab17522e045148b82a0bf417c5cb8ba6a0bf417c82c904916d2415c5ad90531696413c59d904d207e410c823904b207a40ec7588eaf159540ee81d8ad8a07b40f4573504ba0962bc2823d04715fd410e8218b0ea07f40fc58f504da09a2cb282cd04920ae4154827905116fa2dfc5b68b6716ae2d645a78b47166a2c9c82c904520822c1c5848b0315ee3e0c57a5059962e4164589505fa092415c82a8b93172a2e045c1905d16f22d9c5ac8b45167a287459f505d97062e045b58a2516d9416e82d8af3203e2bd282dd04115ed41662cd89e4a0932d748148b5ea0af41548298b48a0ab415482b9049208a410458c8b1b16262c1c5848b0315ee3e0457a5057a0a22ca282ad04f166d414e8299051209a2caa829d04f1671414659090271645413e59790211661413681f9049163940fe821903f1619410e823904315f9411e825904715dd412e825904d1d5e3ab4564504da0762b5a825d03d15c9412681f9045161540fe821903f15f5410e823904315d9411e82390491d5a3aac5635049a0762b52823d03d15c5411681f904115f140fe821903f15d5410e82190451d563aa45625045a0762b4a821d03d15c1410681f8ae92082410c7538ea51581410e81d8acea08340f456e503fa07e41047548ea71585410681d8ad0a07f2b7c81ec9df15b540ee4ed8acca0730024535800aa06f0024534800aa06b0024533800aa0670024532800aa063002452f800aa05f0024526800aa05b00145088006a05700145078006a05300145068006a04f00145058006a04b00045048002a04700045038002a04300045028002a03f00045018002a03b27844ee89fca037277c4ed89faa03327744f089f8a02f276c4ef89f6a02b002c4ec8008a027002c4eb8008a023002c4ea8008a01f002c4e98008a01b002c4e88008a017273400550099396002a803c9c7001540164e0800aa00725ac005500192d2002a7ffc96700153ff644f800a9ff722740054ff99136002a7fbc89900153fd644b800a9fe722540054ff18eaa001a7f7c753000d3fb63a880069fd71d3c0034fe98e9a001a7f3c71b00053f9638c80029fc71c5c0014fe18e2a000a7efc71100153f76387800a9fb71c340054fd98e16002a7ebc617000d3f5630a80069fa7184c0034fd18c22001a7e7c5e900053f362f380029f9717940014fc98bc6000a7e3c5e100053f162ef80029f8717740014fc18bb6000a7dfc545000d3ef62a180069f7715040034fb98a7e001a7dbc53d000d3ed629d80069f6714e40034fb18a6e001a7d7c535000d3eb629980069f5713f40014fa989f6000a7d3c4f900053e9627b80029f4713d40014fa189e6000a7cfc4f100053e7627680069f3713ac0034f9989d2001a7cbc4e7000d3e5627280069f27138c0034f9189c2001a7c7c4df000d3e3626e80069f1712a40014f89894e000a7c3c4a500053e1625180029f0712840014f81893e000a7bfc007093a00127bec007093600127bdc007093200127bcc007092e00127bbc007092a00127bac007092600127b9c003092200027b8c003091e00027b7c003091a00027b6c003091600027b5c003091200027b4c003090e00027b3c009090a002a7b2c48100113d8e23f80089ec311f40044f5f88f600227aec47700113d6e22f80089eb311740044f5788b600227aac45900113d4e22b80089ea311540044f4f880600227a6c40100113d2e1ff80089e930ff40044f4786e200227a2c36f00113d0e1b680089e830dac0044f3f852a001279ec29300093cee14880049e730a3c0024f37851a001279ac28b00093cce14480049e630a1c0024f2f850a0012796c28300093cae13380009e5309940004f2784c60002792c26100013c8e12f80009e4309740044f1f84b6002278ec10b00093c6e08480049e33041c0024f17820a001278ac10300093c4e08080049e2303fc0024f0f81fa0012786c0db00013c2e06c80009e13035c0004f0781aa0002782c0d300013c0e04e80049e03026c0024eff8132001277ec09700093bee04a80049df3024c0024ef78122001277ac08f00093bce04680049de3022c0024eef80de0002776c06d00013bae03580009dd301a40004ee780ce0002772c06300093b8e03080049dc3017c0024edf80ba001276ec05b00093b6e02c80049db3015c0024ed780aa001276ac05300093b4e02880049da300a40004ecf804e0002766c02500013b2e0028023000d3b260028021000d3b1e002801f000d3b16002801d000d3b0e002801b000d3b060028019000d3afe000801700053af6000801500053aee000801300053ae6000801100053ade000800f00053ad6000800d0005) (ReplayFast.packedGroup 6 0x2dc2924d095212e2dda84ad0952492492c8279051248e416a925d061168549269178b52a48f279458884d516254916664902f1995490e681902d1a09490668887791a2548fe4f28dd11122374a91ed23d1c92254c723523d93de48f472389551c9148f64f38e4707c6392291dce7323ca39c2848ce93206e3a5291cce9b20723a7284cd09716f64264917905716ad425e84b923920c2424291cd22f16a9418659e906113c601ec59f503f97ee40fc4f6862b17f141ae67b906b13e60a0467a523783be27aa91ad11320321da4427523381da05ac0b2523198fe07f4640522f969a40ec5a7522d97522eac2ec85d3203948ae6a18d571ab235246a58d3d14b234d2914c4b30b09489e4f7876510d612d43c25225a03a40a480d522384ee0abc134522193ea1fbc8ee521f8ede44aa90ec72b0f19486e438886d1401486634d869921c9485e3ee8a00a42b1eec3e284d1242240743ea8a00a4231f4c9085213926a2abc498518d93c60d5c8c690e0a4231f6480e520f8a9212cc255520d8fee142427f520ba08e40ec34381dea4130bc4903c7d113dd481671383a91c51480e46a8aa111ad3ece4f28fb31f7a16a2900c81d13e147fe0c189fea3fb0bcc174901aa3f727bc01f82f3059147e64f58f0f23ef020480d51f593d603bc8dd51f393ea25ec5598982a0eb0bd483a51f183d227aa8f7c42f13e93cc61868f31062547b613f8396a3d7279c08f83db027d47a645788b12031479e32189e6a09b413431189eca3cb264c21d89f4a3c727942d591c123c316dc80e51df830e062480b51dd931e22944c251db8dde08e44f351d987a60f5c4ff51d78dca1b8c37489e313ce010405c51d58b16278a8e9c9e7022a47464f380e502d6050a8e7c1ef01ca07628e6c04113cd472e07a81dea00f06240384fdb8ed61dc480c4ff79fee3f6c8038a00a39302840529016a38f0e141c19016a38b0f541ec89fe9eb327c439888610fde263c8de4f5ba05a3d6c7ac8296a38727c44118aa1104947064f285ab1f5e169a8dfc2170442292c36d51bd903e27c28ddc1ef03cd3c3e0ef81e51e1e46e60f8901aa36f08ac11e86d2a36b17542eb8a00a367240c47f88fd120240742e785d1140146c671389051c5146be41c883f203946b6459892ea35725043b08930a353074c50d81d6a34f044487651a5874228c41cd51a390f622145005113900a444a8d0c9ed0c3619d4369519f8cd2199c8cec75f2031466e73c84511cf5466635386a11401465e4f686ff0cd61b5a8cac6eb0da5464e5178162a3231aac500518f917a22ec80c516d86020bdc2a6916ca31b143c4f8518b986631228c4cc7f03ea32028c3c5b90b76456a8c2c88710b5460e2908690a30329cc2d8517f904e27c28bec21713d945ee2dc86490e2545e64f4912d146243aa8bbc8f3154a23da8bac5f50bd545ce7d68fb50b5945c672d90331cb945be52182169fe33ecc7f8513193da0924898516d8eb2215a8b5c54d13c940ee81d89e4a2d335b46bf51679bbe40c46f0515f9cfa457a8b2c3750851458e34a89eaa2c327b42ac86d6a27b44f4743515fa27a3a128aec8ff11fa28028adc9ad134628028acc7630f09455e2198a410851455647a89f2a2a7200c89c514f93da086451f9118a2a300b44f1803113de21ac01789e70066251c8a88031229e27ba8a8c7630f09453e39889f0a29b27a41c8838d02c5452e4d68703139d45264f988f1157e23d28a3c54709fd45162fc901ca287062c217514193d20fbc875513f93de1e145548782a27b3a0481a8e82a26f44dc4f2513b90d644aa89cc6770cea4062897c801225d44de2d38a7f0b5144d6339866f203144ce4f186eb0a961612898c9ed033e4462897c7ff203144b60b389e8a2571534894c88710a5449e0c98216a24b1f2c3e68a00a2471d2c4f95121934a26bc5004ff19fe2407288fc7bd15521eea883c9e30dd6441a88ec731131e234288dc21913d9435e86b89f0a23308544f65117873a29441cf51158ff6220442c511390064062888c7631265443e33589f4a21b40d4230510b843e27b2882c9e70dd618848825109885a27d2883c9e310d615642c2510593ce12fc4a38640a2070a7c14c9016a203407487287390f8543fe28b89f0a1fb27a407b83eb20cd434615490d0a1f727ac4db868aa1f303dc1cb50f793ea198c87ac99512f943ce4f1822b00ee02ea878d0230be618742f550ef830a087a876c21f148a0862875c16113d143a63df8aa50f85439e4c189f4a1cb1f3c3e4901ca1c71dcc4ae87baa1c316244f150df86ea43762228428a1ab20b486a50db90c6217450050d986060c1480b50d79fd6208c86ac8312039434e2c689e2a1a30a8c80b50cf93d6111c04181dea19b291c33c50cb888e10a2864c72f1202234a863c7e50fd24062862c42921870bfc17e9016a1830d544f14feb93e2207c7f58822a0f31f8c83c50bf85ba0b8c80d50bd9d463aca834d06919c542ee8348ce0a17341a466f50b7a0d2337285ad06919b5414e8298bf4a167414c5f950b1a0a62fc2857d05317dd42b68298beca097412c5f350aba0962f92854d04b17c5429e8258be0a14b412c5ef503da07a2f22851d03d178d428681e8bc4a13f40f45e1509da07a2f0284dd05f177142668248b66a12f41245b25095a0922d8a849d04916c1424682a8b44a09f)) (q (ReplayFast.packedGroup 6 0x41868b38de4a13f427c830906b1a0141869218d0ea13f490468e50a7a14e427c8358cfea13f490c68650a7a482346a854d0a9214e41ac67e50a7a486342a854d2411a3142c685890a920d633ea854d2431a1142c69208d16a0d341a48589283198d42c69228cd4a17742ec8589283198942c69228cd2a17342e48589283198542c69228cd0a16f42dc8589283198142c69228ccea15f42bc85890a117a642a2857d03f17fd48be91790af214e427c5e8522fa07e2ff2849d093245e41848479045211a491a9d2c4c1209e278a9d1c37b115627ca90bcdc31b82219c4f852119122279290ac6970d361a7434c92150e76407426887bf2422485a907d2531fb64064269920e9e1f3c3c4f550c593ea110c86253a1a046049407880dca73f40943b487410e394e764f6811f249d4e6e4f8898f25254e66810850509fd40de81b89c8a72f408403b8070a4ef27cc2219276a44740949115395a4f227b2906d02124194e4e80f920ea72327c4399898f104145d68119174a36740840418070a00f408480351dda3ba27d28ddc9eb01d646ea8dac8fd11fe46d48d9538fa06220d4450538da046048c07980dca07340e44e75147a042451a8a5d0392295418e13d89f304fa418a9c5c2a5055641ea9c4d25104a54e1e4fa830121954e164f6822b21dd437e86f89f4a7070c4c5288314a70315a432e906ca6ff3bf47788310a6fb3bcc7808310a6f7278c2c38a7721a54de64288a8710b14dde4f6917d146a086a9bac9e7027e28ac0a0537393ea10c452e842ca6e327d42198a45085945ce8b989e4a6df1b544f6536da052027a9b5c43113e94da621489f4a6cf0e5c4f953658d2627aa9b1c68f13d54d8634889eaa6bf1a344f5535da05e1c4a9adc64713cd4d66812871ca6af23c44f9535591f227ca9a9d03513854d4647789f2a69f23dc4f9534da06e11e29a5c0bb13c54d262c289e2a68f161c4f153458dae27b29a1c6d313d94d0641089f0a10340ec840533fa04a09a299ed03b13c214ba99dc82313e14ce681384eea66f40c445053358f1a27ba999c78b13dd4cc681180dca65f40c41b9532da0561862995d02100e14ca605a89e2a64f02fc4f15325816e278a991c0b913c54c8605e89e2a63f0b1c4f7531da03e00aa98dc16313d14c6616289eea62f40b414b5315873227ca989c3a113e54c461cf89f2a61f0e744f9530da0560432819d03308094c2e0af89e8a61305144f35307827e279a982d02700c94c0e09d89e6a60305044f352ff8286279a97ed0230bd54bee0f189eaa5f307944f552f783c227aa97ac1e713d54bce16789eea5e30b344f752ef859227ba976c64513cd4bae3c189eea5d319044f352e78f0a27ba972d03713914b8e3c489eea5c325fc4fa52df930627d296ed039139d4b6e4bd89f4a5b31b644f652d7930a27d296ac98113e94b4e4be89f4a5a310ac4fa52cf843627b2966c21d13d943b687689eca59716b44f252c9a04213fa963c5b113c94b162d389e4a58716bc4f252c18b52279295fc5ab13c94af636a89eca5771b444f652b9a072120a95bc3a5075627fa925c95123ca2342827c045008627bc26289e6a14342848278bb3176a41644f28b97173a2e1c92592b596d6159c5b6504f972e413a959c9ed0dd64682958c13d13cd4abe432855920fd4ab615782b5202d4aae4fa89b50cd647ca954c9f3089627cc07b9096a54f278c372851321c14a964f4812501e2419a951c9e901d605ac89652a1906a20ec500529f9dc6406a94ec935155624ba923d2471629413e8278ba0a47748ec73b529ba47639d2830d061168148be9178b50a53327bc01f8ee505914a5e4f8873110ea207a94ac78713dd4a4e4f8835506b627bc3988826a52339444af8e52a51f35241728d4aa51b31fc34f8c80a517365c4198d98a51331fc3528c80a50f1e343c589510986279c02189e29e6b27bc1638f3505914a163bc82b110a14a0e65e925119754a066468c8f18fe32046398a4918d549fe6a487d11a9549f634589eaa4f70b2c4f752798ac61b4293bc27f074149d607b839ea4e727bc1678a15059549c64f5844b010248da937c4d513c949b64a19212a43b439490e901ca4d705944f45269931a262c5005267a1b62152932cfdb125d498e417882b140149863f387eb21bb43744fa525f93c602fc50a80baa4bb112c91b525b93d607b40f3525993da047c114821ca1f727ac29590faa4af0fbc08a83d0a4ab12dc3c252538c3a189480c5251a4a21c144f2525193da09344f5870913c9493e4f6822d22f949360d481a7202d416e29585a6a2af455c4fa509b823e45f282ed03d235141264f3903d046a04f282bc9ef1f2a3e6c3c15055906627c282fc6270c52406284bc3f323d9426680f84aaa07b039c2ff89e6a09727bc3ad89410f19414e3f887ed2031410e4298ab1109d4926924904320a6412c8518bd9207a426484b905f20aa415c8248bb91776417484d8b6d16d62eac5d48b3d167e02c42b689e2a1372d145ac909b16da2eac5a7859113c9426e5b38b5516ca2dec5c78b971745425e84b8b75213641645c55099a136416484c8b8f174a417c5dd5043a07e300a924cc17182a49246029043180d49268518bd5215642cc828d03f1801428e8519051209e2e949249099172141465db904f172e2e82827d249171a2e2c82e924ba12a) (q (ReplayFast.packedGroup 6 0x53363059364a997258496e545f833e517aa64d03b2589531e4ac94c5927a24daa61c9e30076033499154c1a00a2802a5fc9e71e6a50b498354bda0764b12a5dc9f5088e455aa0cd0e50d4e5062a5cc0d1019e27faa5bc98f13ea47940c591eea96b4aec5479344a96706640cb941ca96314842da85b2a95f12d484c54ad93d607bc07591f0a957046c80b54a9a0764b12a53ca0122ba252c46a54a58e421cd49ac54a38df61c0c8ae54a1a3824afc7cd9458a2ef45dc4f9549f84920882a4ec63d0c72480aa4dc61f0c364062a4cc4b72131525e80b91df2911525646389f529270e0445f89f2a923494481d92c4a91f22b44519157088627caa46c0e301e64cc2a45c9e3014650e2803c2f90146401aa44c0e3021e4cc2a43c9f301ee112c95487c30f7e0a041fa9366a90b27ac0f8948381024beaa40c9f10a162684a3c547f8ac6278c37285b50a1a21ac870547d9f623eec965547b93421cc446951758c3645d2a3cc9f10e625032a3bc9e30a1e16d487054758ac6278c432850f0b6a1bac8705473a03a439439d87c4a8e3236446b872d28df17ec80e546d90be21a48ae546b914e22a480c54698e4a4d62a33c6e328cb188436d521da43a27baa31c5210d3651868b18a8d26c1512e453944aa8bf02a4a15545d888e114496d545ba02e477c9d054599202240c80e54578a3a4e629d1d3a306ea51564c892d2a08341044f15453a4a209249a2545193ce05bca27c03f26e947c64f592f5143e47c28c9c9e9232643aaa26c621128624e2a11c2a5014e508aa25c727273d5126123825113fd511e37d86df26dd511601a80a702264c72a21c27b267d3c167838f0526d151069a186db033e50fe37f89eaa87b27d42239369287706940d19016a873278c11a8077264950de9288249257550d637d86dd268950ce0888117257550c61168241268950be1bf837d202d4c0e9818a33256150b60b5816f203550ae124822d022208828d2d1a513e5401e0418077200d49b6310926ca853279c11a80e32561509e4fa898f115a4b4aa12c0df2035508e01b812d2639502e3a0874313e60fac1bc940aa843156c964541f90ea27c2a0ec2b70572405aa0dc8b5116e4062a0cd1250d424392a0bc8b5282b1cfc9ac54138eee213aa08c86713e13f8e7f38fe326a1503e6d38d8b1ade35daa06c9f110c246f2a05c9f3089603d49b354099c023872a03ce011c2d41866f98dc720c150166ce8db0a2f735cc6c6503f9ae6361a9d4cd4f1ac94ec69208d38a16b349469c52439a4a34fa922d245248542c66428c9aa16f321465053b5a74e31ba9dbcc5918dd4ef662c8c74a13b427462450ada15a30929dfcc0b18494eee8568c1ea783302c60f523fa47e38ac9e08e14a47f48fc9e08e18a47f48fc9dd93bf1be948fe91f8e02a7774eec83093bd1b914eee9dc93bb1b654ee69d993b91b3d4ece9d993b71b114ece9d993b51ae94ece94193b31acd4a0e83592831aa141ae920906b1a75490692090b7216242d46765241a482349a85bd3af216e4ec465953afa75a4ebc64e53ada7564eb464353aba74e4eac63853a7a74e4ea462d53a7a13a4e9c625509da14a427461a50a5a15a429461050ada15a40fc606502f8de640bc8bd522585e61f5c3f082e92449500e449851aa803259426d523b938a245a848c9c509b148f612c8256a12b114c04450a3a1464252917d0a3173a48bc91e8bb0a15b428c8569091173d45c68b8923aa78f4f1c91d53cba2e24f2a9ffd3c727954ff67128e36a7f7388c71b53f99c4a38d29fbce231c694fd66fd8e0ea7e737ec70653f19b7a41129f7cd931b554fb66ca8da8a7d7364c6d453e99ada36029f3cd451ab54f966a38d5aa7c735146ae53e19a8e35729efd09f1a6141a66539068a7bb32a483453db98fa32429eccc7b19214f5e63e8c92a7ab314463253d398a6319a924d24918814f469248c3ea12b2e7485650a3a14642545b950a396de2e2285ece8b2179428674490bca1573a2c74750b39d123a3a9e7d3cf185141469e78c26a4934f3c9248c2aa15f42bc60753cfa79e414485990ab2142428c5eb53cfa15e304a9e6d0af182142f674690bca27b39fc89e523b9cde48ea9e5ce6d24754a6e735929aa79339a494d51719c8a45c29e3ce4322e1491e7209246a78b38fc923508d9c7a42329e1ce3b21194f066ff923fa77e37c2822cdcf2089423e6e6908ea2cf372c8b3923f1bb1459e8b38de6a77f4ef49df8dc5247e37529dfd1671bc54ef66d793bb9b364ee66c293b79ae24ed66b193b39a9a4a0e69b906ba482348a84fccf3213d429e67890a6a15333bc854524399d642c2920d0b52482490c674906b19f1490e9218d06a483490468a5069997241a285dccb7217542e665a90b8a48b32c485b50b5a76242d49228caf250632fa922d24519994ec664c93af99064eb663693ab98ae4ea662393a79862427660e90a5a07e3022856cbaf245d40fe91e903f215a42945e78bad213940fe81f8bfaa47b2e6c848cb6f1709424e5819092a4732c0484950bda17a48e48488e98a47348e475050bda17a48f48488e96a47b48e474f5171a2e2396491e8e4ea2e345c47315247a48e395c91e8e4ca48f45c4730508da11a395491e8e4aa11b45c472f5045a08a48fc6ee5045a2ce37aa847d08f247e376a847d1671bd14186830923f1bad) (ReplayFast.packedGroup 6 0x59a68498df6accf424c6fc56658aa2155480c566381ea4cc2b30c55d100a213ab2fc27b06193b769588edd25fd59760918127202d560e4f183552b05596e07b92f4acb327b49668a272215595e0988133202d59568c48c8caca724ec49f8a00aca31ae435b901cac9f27cc80e94590e764552891c28122454c869908a13269559363a09564a6774d0454e933aa3cf1fd43fb9018a5c326d44c792e0a6b7279c9ad8a8923cd592e9858a37225959266a492251a95591e4959342ac8b278c1aa8037264956d643295b4ac8731fc0fd8c80ac830c7419289feac7f27bc171803d25e158f615082a7202d533ea67844b2c7719ac4f5563993da08ac9bb514393ea111c8a15637975616f45d4563593d6112c07b92f6ac6727b433589ed232e1bfc54786d0ac632294a2c88d6ac5f11d442a562da83657a480c562b93da04a4b14c2492599589e7188e332362384c70d56258e5e4072b11c9e709661bd497456219c4e5774714561fabde548c60d909cac3b22b496b561b85be0b844ff56199102216ab0bc7652c2b2184428561393c64c8c50d9320ac2313342579098ac1f01e40f881d8ac1b27a412480f724d5582e32c865f13d60684b04c2492215581e4f692bd25b2157c89c5605a51e34f468f8d28ac0730b4ac0864d13cd580689e93c922be57aaaffd35f152649f2afec473257557ee82f892eabf3251ca9555f788e647caafacf731ed644d4333867113ea27b4af9c0a9045611cc9bb55f1920a0ecc4f95249928224daaf4c98f2b1b1c9c46853d1aa464f44ac68c19247257a4924558da0a2492291cd5811809424e6f694951bdd548e5e5903d17994a4694889f32a4627a2af7d5ef21264e9491c55ef93ce57bc849958d13c6130c91c55ef93de48e40239092abdb568c4f155eb9d2242f2af4d0af279d579e2ae95e58a4a4b22af1cef31de24d2aaf0c9f304fe0fa49b355df93e2144441f92009f4b3ea47d292c4a2a3012c8a8931ca12f425c4f955dd9226244480e55db87ea0fac49955d9825204ac49855d786c20d32aead37f26fa4c9aae9d03b0a560c42ae8c9b51172261aae7d21111060c5aae6c3f507d624daae5c88713c93e867d08f832031572613f8365062d571e4f295c58aba158480c55c3a032463c30690f0aac327bc4309560ab8322b44c355bf93ce406492985f31f2d56f67c18f81258956ee9658f8f258951c64f7901d28e21cb47f79334ab7326dc2268316a9ff278c2db84bb29fe29d49a3551393d61484a8955b78b7216ec50054ffa9fe278aadac513237956ce53b917eab63279480e84d123c556be4f285b50a424b2aad6d15100924c72ad5c3eb07a156a64f79333266a130c4a992b0a28f14948a35039936240e27f4d2951fd24b9aad3c9e9009e27a41f980f7024e419aad2c279267d568e43c89f0ab4300e498e559f93ca14ac89b553580fe54d2acec5c10b7e2802acdd367262209d478d901aa5c32294970554daa9a4cd2accc4450869565e03e9534aa6327b41249530ab2b26bc81c4fad8e3e4d627dacfb51f5a4b02ac9ce1b1c5956466168177185d563e63f86a9190148be60d93c0a0b330dc61c9581180a4f028c1cd771b16368290cc9eb21ca48648c150a3a1464164917558da472413c849558b9a5234f2ac4cc2d0c9630ba76dd34b264a4df476d901aab0f24ac96955859c4e244c7145583a6963b6c9925581985a05cc617557f9b2e0ca46cc557da03e405aabdce051c3555e6356901caaef42cc850557598aa3172ab9c27f08860c5aaa8d2532aa155c663f86ad190146be6cb91af1b3155be064901aa073258481c556d928e24c2ab5d17f1f7246f2ab4c8ad0e622504a86556784f64d9aab2c72326b1558e1fa89e8aac31ccca80555f85660ab480b555d8336067480b555b831e064480b55598f7e2a8c3e0555789a21efaaaac9ed045a044488d5553915a25042fd911caaa317b497e554fa0760c32a9dc6972a7554f6a9e89f2aa9b29c499954cd93d61a64a66554b93de1cc4825554992c22802aa3c50b2031551622189bf13e543fe87f85132649550e5d58ba92a83031c066901aaa7f4bf480c553d84f64692a9dc69d140154e66bd95379b1e3692a9ac073265554ce67294df19cd54c60949118aa5f013ca22552d9f2a3e3496052eda1ca407439c87c49f2f4ba47cb92ecaa57494c49855299c12549e70f8e30aa4b1d244ae87c4aa4739441fa8e52aa434ffc9e2913d279242cc8af90a0aa3f413c89f551d8e7e1c944579358aa371a6c80e5519849e27faa8bcc5d18e5545694a8a9d25c5544e34d9360aa2327bc872901d0e5a412aa87c507259154364688fd511b1542e2589098aa133f5c7e99364aa0f4b1c53d92beaa0b27bc4a095038e6254069738f99266953fe25d85b723a953f64a088a329d553ee4f88731134246f2a7cc9ef097e254497354f78a4e4b22a7ac9e30a261bd49a454f393da089c12290eca9e31dec3bf88d8a9df1f7c3ed8a00a9db278c2da850d21c153aea2c9470a9d30f6c4f385fd12aa235aa43d0e9290d539ea3189eaa31b27c44d09296a18343041aa85b5231953969b494e3888e27aaa70c0a3014e405aa6fc73313e153764ac893b126d536e394939ea9b327bc1ed8041263d535e97d8a2f25f1535605180a7285d534e0d281a3283953462fd8913119d533e221844d25b5)))) (q (q (ReplayFast.packedGroup 6 0x539632f89f50cc2194ca725435a86a27b2a0bc7ff282d5ea632e850b28415236087948ca88f511c4f657a793ea263c452897ca4eb27cc2229274a50f4a1c4f755c39ee6570a79ec7d723fa1f84b3756a790065a9ab77ce271c524814b7756f9adf227b299dd33b13e1592eb2589e8ab2b222caca5515aa2a27baa5ad4b513d93cbe4f98f2f1e7a0e62bd2c65d0a3a140ca10544b8fda512a844d0412111580eb018c2ea77f4f349df57a3a4a21bfc87657a190ca153442a55ffabfe27aabcfc7770eea4062bcec9b325ad5e6e4a38fe8af331cc44a092e6af2f265496a57959e9627fabc9c3772f230de480b578f8cbe4b4abc6c9f5238e4b42999c4bb26655e2e4c789f4af130dd44f957878e6227babc2cdb9211d5e0e22792d6a1ef27d446290f6af03049cbbfc04f26395df61f0934cab4b50bcad2577b915a263c96b5779815a405abbbd4590bf6234abbac9e7096659fabb9c5f725f95dc67b687e50e8a5cdabb7c9f508e647ba972c99f25c95db60c9976cad972654b65576d84560752b65c6592d955dae2399708aed312b484c55c39ede3dac32a95c2a9f31cc4a7c5767a7e24fcabb2cd211a515d8e3b189eeaec35ccc90489feaebf2974b95974513c95d7643289f0aeb7219442a57599de23bd40ea575793c601e492f57558eee1dd4b13575391462574a2657519b425d3eb348db522cd4a164858e28ae170a74b859284a9af535c4f5574d9dfa3c0c0ea574b9df23bfc0ea574993c6438453691d4ac4f19a43339018abd73b24763954313c658dc4f253fd9bfa381471093fd27fe44f4af5915f2792589c9e25747ae56214443289f0ae8b1db4443884eae875cac83f886113e15d0637f89e4ae7f266c97251db93da476cb9ed2bd15324d0ab9dc76d2e1148266a492091a955ce6a35872126b15cde8f497358e4e4d62b99cd4b1a920bb4b98d27f13dd5cbe6a48a591a955016a029060ae5b5624b24572b8fe627c2b94c77520bd46763b2919ca6d727d49688a5b26d55b764f481292db941669e68c1b184641644f4572793da1be43709344ae4b279444392c4ae47189c45e892eae43221cb8fc86510b5438e3a490e2ae3b279c9848a1725fd5c6e4f692bb15024b62a71c52129c55bee2a985070cae5beab8cc119023a405a990d32113c55c5e4f887f3255d5c5679d901aae27074477d81d6ae2327ac634928d2e1f31cc644570d81565072a94d3c52cce54a2919d23313d14e0e7809382a22b41ec5419114ae1721844f7570990b22a0c42755b5932a56d28dcc1ef23715c1e4f18041046a4ca2b82d3671e664c42b81c5f911a15c064f680a92c715bfe4fa844503164dcab7ec7f90ffa4062b7dc7fd0a524b22944cc7f19024a243578a00ade304cc75a82a9006e5bc2940cc8f250231a463956f9a59a288488c56f793664772b7ac38707120c32b0ac7ef2c295bce1bb9442ade3405c8e4931cab1f563cab8901caddf0ebc4ff56ed8fde5bae4328850aca331fcb288c80add3279c1169306adcf3b7c7719328adcb05f40c089feadc70d744ff52999e6a4a62b70d39f20314a6694c901aadbf599c70456dd87de419ab6dc6e7129a4b92b6cc50f20395b5e4f983eb26cd5b561d8890513e55b4e2b5856920315036820940cada321844f856bd93da15acb5e56cfa07a233ab66c66b2d9726dc4c356c98626293c188519593da526c8ca5031a0622802b5ecf6d1ed25af44f656c7a8222142b62c98f114a5ae2b61c6e50a264d22820c07b20815b064f383db2d615afeaee902720355af6371949b26855aee32f8995130d5ae64698a8911b15ade33589b5130d5ad641f94592d67409c191901aad63010495856af81c207bc8d456ad81e64d9ab55c9f10e4e263c8bf56a98e8a4d6291ad07b11021dbc91a56a7916a5a82b4fc7452d3d5a96071823503a15a8e2ac886b10a15a863af9468ad3f1d1c9b3569d909e504c3ba9138ad3700f480d56998ac62792883c9e3097e441ab4bc8a51366261ab4ad03d26015a4e37186e9260d5a4669a8d531aaa49fc69090b49fdb4cd4a808fed20395a3e4da92daad1b4c9477c9322ad1727d40cf90caa3c316d48f05689a5623c4c983568793ca4afc53c92c2ad0b21ac429568383a23c540ea56819e7e406ab3fc9e70bfa250c974567d8eda59d2b3dc039023a4ac2b3ccb97214552662af861f09a65262b3bc9ef263229549785675910e158c4275673a82248441968858ace327a4076816b263559be815901cab6727c4ad99340a15f548c60d89e913ce301cac090af184630daa90d2912a414f1e94893c6a7e3485c9f85061a126485c83053c3a5224f0a8b3d21722cd4f36a9193cca48b54cc9225241aa4654ccaf792411a7d42a6a9990a8a75b548caf793ad1941429ea9990a6a7bf54cc9ef5051aa464142b36d523215d42b6af7952321594f3ea9193cea0d7548ca9995ef20d54ec6af795232a664ec29dad5232bde4ed29d5d5232bde4eaa9d9d5ef2a66548c9d95283abde548ca9992831ac94eeeaf7952327754ebea9195ef275d59aeaf79523275a326a84ed5232bde4272852d5232bde4292851d5232bde428a9d3d5232bde4e9c63a53d5a7a24f529e9d3d127a54ffe94893fea2e34a448b853cba5224f2a923d291248d4f1694893c4a7eb424c9fa53f3a1264fca847d217211d411690b8dbf2089) (q (ReplayFast.packedGroup 6 0x45fac70c90111b152ae09094aab1bf42c492258dda74a011c4f358db808e4d22c6cc9012d71635e18a8a1f062d520e2239482b1ab08d4b07585f93da11d4c2f58d3849227b2c68cbab175217342e58a00b16f1564c5b58cfa0325bf49ac58cda56a27945cb9637214959e6b3c92b5a56a2792c32cc5f18e66192c65c8613193414c9bc58c7acd23502c62c7610ece4062c61d0173183020c18658bf92822362c5ec65b0cba4062c5dc9f124022ac49a058b993e221848bf58b78dd64af2c5ad4b9257d62ce094949eb16311ccbef56ad93e650bc13f96acb15f50bc9c658ad8c4e4bf2c55d155154e4d3ac54d03d11a1426e4f6822913da064c84d57e3869e5f8ab37c323107259bac53cd4923fa352ac52d0b91912327a79ecd491e7a352ac51cf19203562867849236b13f5d3c702589dab8a5d12877c9ed045243bac4cd89925b5626e0c29658ab6b56d44f85167b05e459ca9195332bde4ee46db50b9b05e42e2922d82f248942eec1790baa7bb60bc9ee5069b05e41a2835d82f20d54ec6c1793b0a50760bc9415899952e4b5ab90c54d2e41625e2a6886b10b562562fd91e0acdf59bc80d583792a660dc4f7589384da4cfac48d4110eda4de43f789f0b11f22e4c46c95d126d622e18983112422448c3e2588993da092488c4f1193e609fc93b8f1126cd621e4f6847130bd62163f989f0b1074844ae78ef72e29467e3b2919eb1033bac77692369ddf3bac777830c9def0c5c77b830cb0ff110c22692deb0fb08a4a4f50f593ea1fbc87a587b93ea1fec96d58798a961b9436d587791625dcac3ad28b1b0555d66469281251a55d2c39c8b124d961c64f790e5243a12f4a8a4fb99f72204c4088fecb0df5b54af8901ab0db50441aa88510fde27c2c35d1ef07924422c2fc9ed2c562884a985861b0c22adcc2f5869985a193c61758679a921f846a55865a3123222b5fd5f12d7d618e21c934cb0c3205440988ceb0bf205440988d0b0bb0f744a989eea6af27cc9a88ab726ad616e430875910b15a5e4c79696b0b340f4452911cb0af1b7c3768a00b0ab504443094d8adb35b644f856bfadaa5afac29d74b2ead435e7889312adb35b6486b57e593e220b4bf2571384525c4ac28c9f301ee5b5ac27c1f303da27fac26d56312ba603a898c9ed025644c2c1ec7773079612e3b1886126f1612682392f4b08f198c3329018adc70d7cb7158458c1a4bf2c21c7632c296106929905f13ce27b44f4822926ed60fe2b4905eaba31964ae85839b07227cac1ec5612fa160eeab183b7126941e63b69078b0730fccc07583787c6250c4f3583593d2092409490fcb067278cbed8a6d28ed60c64fa88ad2fa560be65697b319554f3e9e78c1b184560b66b08d5f0fe627c2ab1d563305725744f9553fa83654fa836c55320d960a62fe8731304f233c55b88d0b04b170c2e4901cb047152c4f24fcb9f4e3f2c80c5821830e0de4b31581f93ce413c11a9308b03b3b4c984581b91725a3a8a7d2510442453c0c2943eb033278c115968cb02f134c80c58158a5656eac09c26f267d60464f386e32cfd603e4f9844521f160363b2950ab017234c54f88d6b013156c2af9018b00f05c40b689feb00b22b489c8986b0071424964536dae965d34bac936cb00324dc548892eafff11d40948220affb363c70f8da52f0a5b7abfdcc07277e279c61b8c392b0230649e0511b93da02a4116916f93da45bc88d56eba0a65baabfcd72b2dd627c296ec9b925b95fde4df844326a15fd6391905326b15fcebda9113109d527e0c2949eafe31bfc2a592caa8cb1bfc2a59464afdf417c37f97ed8a961b6abf5cda11b464a2c6c1903eafd327b411591c922f93e464f384b91f2145aebda963922d6278abf0c6832fc15f2e84c94af2f955f864f2860b0d025f82bf3c7ef13e15f9639795b29f233e449ad57cf9eda5f3abf1c35313fd5f868f092c6afbf27b411580a922f95f768f39736afb7278c28785b523a958964c794592c625b142fc9624afb30ddc1bc9778afaf38b4923559f93ca2234acf57d59e0e5de2be9c7ef2f8d5f463fd8883109d5f3e9299392af9b31fc0fc8c80af97011c4f757c98eea1ddc89a57c7931e599abe2c6ff2575524e4f984432926425aa95c9432a554f5e4cc9352a7b74f6c9eb8c7f190231dc6358a4918d15f0e23891c726d15f064c888d0af7f21843f7885aaf7b1ddc49853f5845653060c98220a0134024a6050a99d723afc83a827706ca0c32b33c9f525a62a6c96b560993da04a4b04511f8ab6157c832546393d6518c87490e52832182c9b288eb11d2447aa51c9e5294652828dfd1bf26854fc69f89666a08b4114b3353f3a08a4fca85cd0b9215141468288c3aa79f4f3c61e5667acce4fd2bddd6671c15427e8b38d9d1b6d429e8539533213e34cabdcd0a71a5d59a68538d2ca2cf459cb34508f9b76423abbcc0ab2ef15ede2a789e4af6b159c4f257b38472279c11e86f713c55ec62b289e4ab37566c4f954418cc218843719440aeef3ddcbbb55a59d7a5692b9cc7372e715cde7b89736ad1f27d40ca968eaf5f11d411580a90252527aa47d495291d5eb61b292112f422792b5dc7ef2d755dc67b89770ad971f9cb65571785ee5c5ab0ed61d13e959363ab964ca5c34b844fa551d8ec25472bd5c54b0df616e495f54db914e536aa2fc47328bd) (ReplayFast.packedGroup 6 0x6614cc497b732e254cc4fa994b07820efca99876d2f6e65c4a5d89eb0dfe558c4519157072a26fccbf83b707860f1449c97532e364ff44a080a913de3d0c0238865108a5f6c9419974b31327b41148193259a49444438f4ab30f21cc872954ab30b3de47be99749e9756bcad852839ef256c2a99c9e52ac6228c1e083bf22ae0e541f797b713ea52ec4f589bf32fe10fc4968f6107860f14a9983c1077e65c4a5d89eb125a18a43139053250554ce4f6822903264b34968953324a2056421c94892ef24cfc89195ef1e964394a71997cb307468c42d5981aad64392b59cd971b3255fcb5991aeb2ff3ddc7bd9974a507228cc92905f279314248a355778e6246f2b18cf771ef617ecb1858e18e5e6382cb8d9710fde4ff44f259258e4e1d049ac57e1afca5b629a8c451088e47727f1c72723795fde33a86771fb644e43a097dca0c7038cc10597b8e4e505acb8c9e907820efc4fa99710fe665ecc7693691f56418c1e083bf32e21fcccbd87f3297627ac4f998ed26d226fc45195632fee3eac3338fdb1fc613444f257f7b2ea279454c89f52f6e538ccbe506393da27944f988a331da5edc1df83c30782558c92c824902b227aca4489bf2ef2409499f912320c65fdc9a8890109a65f8282cd0a327aa34d48d888a31bfa306c828996d18c24f6c63b9069191a328c85d90a720b26494cb58c5f277a4edc64490b1193e491485c8d2b2f7248ac6a18d3d32d24f84b4893e91af665bc9f58d8f1aee503c6c593f31b424fdc84796df1c3e38c49e5913d2aee457c9e492471c5a386c702909f207e512cba9905f180e24e494189411a4165f67be8f7b23c24b1c53995ae9fc73de433389f31f565edcbb497e11fc565eec769369088627d2bebce1b2fad63d663f98f5190165e6bcf99779106216acb2d9652c4d5da682f9769203165d64f9945926aa45dc39d860b20394cc60719330b2e70bdc8ab5971a7fa2792846c60b22ed3d0e4f7931f26ea0d4c0b689f5263e0cbc9689369086e3d847a1523faa2a12ec90e5217a0524072849c0ef26194ff63b69720b2a763dcca990e0ae935d248ea84c3256154cea9989eca77314947ed53b1a7624ea28b6c88722d94d464f993512031548e2ab84b5269157be3e08a730f8954ce1128245259952be26994aea0c31f5c80e4f418fc6220442b57e393de5f8c4ff92f31e820d32831d12313e645545469062a447430c9115795a792457a7a1d31f24f63d0cbca516790ca1f8c8b34f4b93de0efc1db83c32ac60d0cbbc8337267e488c979876d22463d2c44389ff05da1f128b3c54d1106215a95ac7e311065e82c77d7b304524d0ac16d82d31de4ad48b3582fb05a4ad4c77982f20c254ccaf79523277236c28cdd19b27f9587ec7792b52c3d54868cd9520a52360b4c7792b5305e4a44a919093242e54ccaf7923f21194ea6c1693a8a48363bc95a982f24814eb695a98ef27594fa6c1693e8a2d360b48b450ada56a42b29d8d2b531de4ec29dad2b531de4ed29d5d2b531de4eaa9d9d82d31de4ad4c1793b2a5074ad4c1698ef25054eee95a93baa75f4ad4c7793aeacd74ad4c77966aa13b4ad4c77909ca14b4ad485250a3a56a428a8c5d8ef23154e9ec7792b5274d4f56c7793d4a7a363bc9e88c5118cd44f68cd913ca2bf466c8af596fb05a35a2cb6d8ef189d65aec778c4cb2d360b46b559679eda65963a09736b2c70efc1db83c3078a0f04ab188ad128224e482f89e92b5659344f95961846205b497f595f8cea19dc7ed98dba0be24e2caed95d13de636c979595d90e6130c9a4595b9fb65cdacacc87329f565463b69950a30346049655351a31e18349a85957911a134c3dd58dbab46636aa8dc6992a356556432855910a1654ead1931eb2a321942ac9618b29f156436d54d993de0d54a6c506bb1de60b495a906b275263ec9415601a3364f2cb00594da31231a2ca5c20d031650fc95d5949b0de40a4aee549193d603bc4f581ef23ea524497d594793e21cc47e7901920a63e8ca3c4fcf9f8a3f3c468594593ea455c0cb90c2b28701049945941a07a234c55c96ceb27f322c62a93b6b27b3b4c16d593b8b024b9ac9cc9430c4224c2c9bd837260d5ac64a089ef306e250cb5889e6b26b263c4f85933b0de4c52c98c9f50fde509ac95c9e501520294050992b285e27d4b3e87ef13e164ae4f280a9041a084cbd8992b2cfa1fbc4f8592f88966142c96c5f72f8164ae4f289f508864da4c429744b253221cc93c76d10a56496c7792b52776462c91c909cb24707dc4ff550b899a542ac90d0b72171647e443985ab23b221c3b69042b23760dc498591993ea2644bc7591793de406c85f826b25e164564a088ad1261644e8f2873111b1644679f990f9e3a406ac86c6ff0ca6519ac85cf011dc65c52c84c3692571641e4f580f723e164164569248b2073c6c78b9308b2031cc4c5c58ff81d2037c99858fd93ea1fbcbcb563b8886112cb1d89f4b1f75cbc69a519ba33663ec4f98e79137e39ea8cdd19b13d563ee73c844d1cf54f4ec778c4f27a54a0663c9280b1f327d445c92deb1ef438453790d2b1eb07ec0fc901ab1e711cc9a158f1822e27a2c77cc4331da3112b2ac9eb18d631dcb2a58ed832a27b4336818d13d563aea0f89eeb13f386c6d0989eb1d32124421917eb1cf5b7c70f58e58ed21dbc80c58e3a1b6))) (q (ReplayFast.packedGroup 6 0xf0cab1967d29b265c44f359c9b0124064ce3c4d3213155be061956eb38b22ecb2659c38bde1824c5659c1934253f2848d0910995488e9119016aba32654ae859bf85ee0d54054834cb37b22043b68858b37708ec1af9862b37366a481f59b790c21d8c42d59b586aa25044d0918d2526142cc628fb8b36710dc0ea59b1a03266be29397a8b35b1cc44a089a111a166ae9478d1eb35342d49d4591d8e465aa28b5c0a92f6a5d144f259a593d26694bf389e3078a0f044f289ed03265f7c8b5991cb34f1f5caf7561d93da064cbef59638caa195c80c585593de0d5498f581b8e5e236acd2c9f32f4e5f9c4f199a513ce27cc4fa88b930360f0c1e295630cee19d4c2a89f513e66694c0d86750cee5f9c4f189e707865364c629962b0ab6154bcf88510ad61b2cb698939046a27d4b58898f2c3a5cdc39388e33281606e4f6981b31da4b840c289eab037279cbf389e313da0f141e0924f01522794bda9744b34b27cccd289f51172606c4fa95630cee19d4bcf9970b037263c969578f93ea2654bc75983a1b6660acd2c9ed13e627d4cd28185303627aacd2d7e713c60f144f6822b078245f4bef89e52f6a5d12cabcfdb32ad668e7ed9924b34327b4310865f2685667e89a9146b33b2794446852b2595666ea5691f8ad1f0614b4789eab3335e7cb765997897216dc9bd4fad8e6e3eb2ccacfeb2039483e9079018b32709244f554658cd65192907d01f241d63becbf98eea16f4c7480b59918e761f5c3de50cb85ee432a8dfc24504464b32bfdd1e126f5551639892009ea319a47a857d793da18849a1598da2ae0bdccb057e793d25f9c4f389430eda0efc1db83c3078a0f04ab195ab13e6228c49c86250c3a414cb9089e4aff30bdcbfc597191465132915d8ed033e4d0abf3d7e7245665c443287ef20fd48ae1e089f5245666342ac909ab31b65c4cc687e31b061fb43f889f50fe65f5c9158dad1bfa0efc1db83c50782558c84d9157291e417caa2844313e646c43b6944d1272410c49f893b128227bc690998f2ff60efc1db83c30782495c4f457fb9a6a6474cbf888510f62e6494489e92ff6315432986e52686064c8df57fba7aa301cb3693cf32da31849ed94bb18d231dc64693dd27be428cbfd996b18ba31cc6448ca5217659a46a093e113ea455c2218e1123a65924b598d573322301cb3693cf32da318463b8c8d21465feccb58c5d18e6322465290bb2cd23504ac091d32c92355ccb490b7276e462c60d93c0b32365a49fb93e927d65d9acc7c22923b5663691589f532e20f04957909aafcf15344f257d793d627d41df83c103164e1ccb8922b078227d4957909ab30b2a34cc250b79cce42dc85c8d291a7a354ccb78d7d1b1e3694bc296df1c3e38c4b0092471c5a386c702974f1b42362c6b78d76a45765c4bdb991d13c965863b697e3910e215ac77d9851e95659e7ca90e0a96363b4335917d045227b2cb8d9710fde4ff44f2597193ea65c41e0909b0ab265c41e089f52962426a9e9d24d26d13d864329348a45b5414a7e54b193ea0bdca5857699fb650527a8c5293005659682f994aa96352c44fa8193031627ac1e083bf32ca0edc1e183c513d256ac4f9944b1ea21fc482f92bb0dfe27927a8d3fd13c952c64fa83c1077e4da4cb8996529624b447a897690872654422189f3078627acab19545291e65fccc2876d2ea6301ca2591b1245a38446c18d6f18d23d8469a8e671bfa0edc1e289e918360f94ac0905127a665b4cb387f1308242bcc77994b32d646fc8e989ef1a425364bf18c630dca5924b598b8132c24f6c63b8c552cf206f4aba8c5d278231fc9ee8c7323164f7c64493b727ce329485b9169217642e49f596691a5248ac69e99691aa635eccb78d8f1aee36949f993f72fae49145cb93aeb2cf4ff44f2598985824dd2bb4c3bf07824da422389f4a9630efc1db83c30782495c4f450598cce19a47ed962723d23d0acb2d96513d1505639388af28293d0e3939414b2b3144ccac5965876e0efc1e183c5078256ac4f988a307da0f94c7689f532e2558c84d996532e20f044fa855921356596cb286cd0452652c11089ef02b209140ad94892b42430c9b584391e85659664a83c1077e63b46b7997113ea426c1db83c3078a56ac4f988a307de3844ac083ed07ca399cab199650fe63eac9689369087210dcca88d83297653944f58c6918aa199c54c89bf1fb66614cbf922d20b23f6c44387ed20a6134ca589769203941665cc87ed2ea66104ca591db29b25f8c8e98b8132c25acc0de8c7f20b165961e083bf32e227d484d83b707860f14ad5996513ea0efc1e09988b2cb27ac17b89e50cd227cc3338fdb32ca2a6444384d3296263b49b489f31146558ca5d89eb0cce26fc7ed997509a2659cbb44f43886e5f8acc4c2f72975402643f9008b2e365c4cc48f432fce0bdca134f43b3120bdc4fa5989b31227cc1f589e8b31727b40c2962ab31365c4cc4898f1146662ccb88f433261662e3f78986a50755fc80d97db9b2e0c8c6cc4f4393ca66244b993fcb29725043ad8938aa67065c99856978fce5a5acc4c9e933122792bebcd352362228c6fe99510eda360c49c8d8b128236844f78d21211e592485a96df2752387c81f8e31213e580470297d6b2a31f8cca8598987820efc8ab839513ea228cbdb83c52ac652ec4f589bf32fe) (q (ReplayFast.packedGroup 6 0x69844f38229345645f40c99830b45760c4d159a6134ca696cd339973131e27b405489e310e61cc44a082f722de55dcad995690a123ee4c6287792046510cbbc597393ea110ccb95a6790c25ed4cb089e4b32727b40c9837f06fa664ad32da5b0ec65254ab19248b4c700ec98450ef849243bad30d83134b61d8c43089ed08e64de44f2525b93d6091c92d5a5d93de278c020835534ba4e227b2cca3217545be4f3916f1ec9697e4fa8343015602b4a179156a89f279cb72944f2505694e056907534a548f6713986f1c51696ed2d89ef13ce558c3b6908131e248f4d2f93fd13c9697e4f1804106aa4e24a149a5da91658f2af2c6530dca4d1291ed23d2cfa2792cfbc46506a6618ad2cd05f2c4e1bfcb8d538993de0104c2a5a5ba47a558cc1b9a5b13ce558c9c498f10eda4202d2dc9f5284e22b433b86751fb624da9c4da2b0886279c4f78a17306e48f4ab1938905ee696c11a931d13d6401c0c589e914621db449b9495115a692cb7f963d2886525ca22815b02aa4bd40de9308b4b7278c9fe89e4a63b279c11a82f7142e60dcab189e9263a558c4f389e9046a0bdc50b98370ed61dc43bc9a572c4e4084d2d944334b2065ccfb531d926e24cca4a88af0c52417c810931d032e58f4a2199f6a63b0bdca46963d28866962cfbd4e1202e67dc98e964502aa06b49845a59846a60dcd2b962734b60d5450b948d34b25384af29324b4b74084a6a942f33ee5914af2c9e52082156caf25a59b06e67dcd2bd05f23d224d2cfbda2113c94e2691e967d13c9597e22190172186597a91ec9e72ac61db491e98f1210148f691e938913de279ccfb804113da08a4983942731da27b48b59a55a216054c4f4523d93ce1db4ab1923d31e2420291ec9ed032667dc9c489ef13ce0104114930722d6442c0a989e89f9b3bdcb8acee52e294e26ab198372712279cc1b95631f9a63c43b689329f9b27b40c9983733ee558cc58876d126e42047e688af313a27929c4c9f5115a1db449b4f49986e65aa840c933157224ba9c6d837115a24d28b7c9ed08e60bdc0c2822922de02ac056942f3496694acfbd9f713c53d964f6847305ee064c4f589e70452558cb2c917d1eca02ac056942f271a27b40c989e7045259647b283f305ae42029c6da5301c64e347a49389247a0fe2d29c0ab2ef26946b1e9442b18741d4c615a4faab64cc2be3c9f5115a5f1ad26c43708694256b599750a10327b40c9844304fe279c11482f708e60a6cb2c830d1dee45f40ed8eef015a4204932909501c609549c45a4b81c6598acc9d77922f9630617f98c0b3af02040f55a258a166892932d0c32b4a405ad15d56313e668ac93299d6ad1f354ccb75a4993ea265433292d2b3af27b4ceb9a49015227ccd1589f51172279c11a968f13d20444b809993221569264f689f3345627d445c89e733ae08d4ab1876d22d6623c49789e92d1e60dcc78910b347e054c4f79a4780825ba2d22c9ed13ea22e494e968f31e25f7c9279a43af6a610acc9da0b332569068159824b47f612c4f25a2b93e6687cd155a3d8a3e4e62b63c8612da641fad15da2b33ae27cc451876d2ac624dcc1b89e713de0104497972331e25b1ad1dd07328b15b1ea149925334640844f796d32d8e58f4b3a89e4ad8f6154b63931eadcf5b9c80d5a3985ce613ad1bd3c1231568d60cb8199202d68ce4309378b46351649015a2f814654d2d15c9ed13ce68ac08889e8b457675c4f389ed3456064c8b5924eb45b413c02092e6b45727b42399a2b0ec621849bc89e4b457279c4f989ef1146675c02089ed046a558c4f481110eda45ac49b90ed306e054c9835a29a822677ad13c5532dd5689632b95e6b4470d74cef56e59b2e36649418327063e5b9298bc2dd262d48fe439923eb44319a49e45a1f8eb6676297bca3d25ed687630589030bf61a649965a1b83a628ac0ea5a19b06e480ad0bc0e333fd68568c58c5eb42740eca6b526593ea22e4bd386770cea668c9325a11a9ae3cc48dc59a38c4e668c82f5a0fa3164edad06d18726f559be6cb8d992afe59bacbec52132f9457e9e1929ba536457ad05c9ed08e627d44da91dca75342d479e93a8b413594c49a5a079a5634f2b37c83f2cdd681669e8d8b1e9b354ccb78d769e933d247a692fea15342a4bbc5577931e55dad01d15b130d680639898beb3ff279c11481112e3967f61f089feb3f763d4816958eb3f34de44f259f7a7fa27929c4d2cd2e3a3c849c4593f98be64fa91ed23d07f567aeb6f8e6733d559eeb3d89e6b27f31a4b888c73327d47de18b831304e247dacfac9b52f9267ce4c78986b3e3327c85c5681862e3bdcb4059ef810646cc7988075203567b613b830cb3d7387c71893c52c0167a64fa88b9136a5f248f9584793ea611c87a59e780fe4caacefd9df13dd679613b933eb3c7228c92459e1887e10dc8f75863846e618acefd2f3142e4bc2a90d837126d4ebe9d79244aa4f4fdcb6f95272a4167764fa97f73261676e891830ca47f439491f59d99146257492459d793c64ff44f259d58e62263cab559a5b34a0fac4f459d39c4e652471459d1ada641e2ce2c8ad28995bce17e96f2afcf35e46c58d6f2fd566964f999a52fce6714ab188a33296189cb6999b7110e2792ce7c563110e66dabf3d7e713c967361199306b3971834bb957e78eda66944f997e713c6) (ReplayFast.packedGroup 6 0x6a86d5089eca47f48fc4f7516d90d645b2c45d6c931155f0ebe189f4abcb57944f65a4b830e692aabbd57713e149e693c89ecb3c367844fa5acdabca27b2ccbd99713c549163f793fcb24b229cc9259d5b3aa27c27a1c7e51e85548ea9189e2b25f64bc4f95483a90627aac89c95332253f2e1ed89ef30ba1cc489f57f1afe22792be7cf692f9d5dde7bd9776ae6f3db4b9b55a59d725692be9d7d313e95ebe0c297aeb56b6ad44f65a258fe26892ce5c8a9339567de1f099f6b2b365644f858f7b1ee278ac55d8ab13e560eec1b983aa22f445c4f954998eba5262bd5d7ab13c964fe33388a90c1a45d2845d03d21156abed57993eafcf5f9c4f859119e0664427c5cf8b1f9542c68589244ac332184b0c5acb833201dc0e85a9197562ea4d489542b367062c5d58ba934e252e4c2799b2b34740f4d2a574181525d049a25a45b48a27ccab1876333c56916d2288a313e56b1e3f0901cb48b6914d6389f32ac615a4cd15a4593de27a4d2289e734c26b1c83c804113e6558cd658779126e60dcc8e963d2042668ad65da4513ce698483c9563271260dc3b68936a5c31bfcadd591d93ce043ca145a45b58e6984ca889e2b41721dcb9f587d822261f2d1fc113021e405ab35d66b24895dc6bb8905eb2bb65744f15ac98eda24baafbc6530db5587691b8ef525e9662615f9988b3d340f4b8e5a17b42e279acaed95d24f561966449920b55f6abcc325a39b47246e2b4bd1392d2d42e681e81d0a75b4eb485c56c3ad86278ad63c9f334c2279c4f689e902226b1ccf4822d2c3a0924afb89ed049208b4088945f359243b2afbc9f5136622e4afb984b13c958764f399e9358e27ccab189eb2c3a68fcd059a44b47f68fcd635ac993ca5ed4cfc561d93e669844f589bd13ce27b4cf4822d358e27a408889e50a565874d6484730152696cbd198ed24fa1834c8e89e513e622ecae25a5592821cc4468591d8ec66474ae35ac990c21d8c9bc561db4c2279ccf489e913ca27b4d63811133f211ccb0e59f990c269be4418854b3d36b1c4f389ed13d20444cf48249313669bacf4da6133d227cc45199f8b3d327cc4f189eb33d22792cfcc9ed33f211ccd3089eb13c6279c4f481112ac608a4d62819324a245f4bdb89e5110667d2cfcc9e3358e1d8c43999f8b58f279c4f689e9022227ccd309ac7359227d44d988b934aa08b497089eb049257dad2adac713ce27b44f4811134aa0924c4d55f7a2365964c7695f6a5c327b405489f513ce0444d0594b125c1626e4f6822931356956d3089f33592278c4f589e533d3220c432854d33d2216ad64dac713ce27b44f4811108e658744f988a33591655e3a49956b5936b1c4f6847313ce27a40889ac904926b12d64c9e3358e27b423989e713d20444d30956313d608a4d62819313ca49448be97b7110667d64f2852b13e626f4ad792cb2b765164c5593550c161cf48f05ac793e66984d6389ef13ce67d402089ed359227cc0cf9a5513c96b1e4fa89b3244160f6223999ab3eb27ccd3099f534c227b44f189e713d20444d6482492ed66b12cfac9f513664882d64c9f334c227acd6488b92d2e67d4bb89135307a2792d64dac913ce27d44f49ac713da08b4088819322d645f2d64c9ef13e6279cd63804113ea27b45229a5513c95cee440973ab58f69844f192b513c96b164f6822903264b32d61c883336d6b06c78917cb57f462c9de51839ade460abb5c8810eda5daa858d3b5231242c2d5ec8610ec62162cbcc8650a9a65e2a9cd9692a725e12d5dda6721014c0697f8a13260142be857996ab573448c77b5ab788e64b6454298f2b2df3554cb75a679282189c31498c534cd6ad62a586ff2bc96ace89198c2b56350b498059bf88e666facadc62932b6417ad57da9719113f367e68316b55b58f4ad05137862e574c9089136ad230df41bf97192d216aae3b19aa9915a4922a90c9e713ca27b4088822d0eda558c522916b2e8a442c2b0815323d25484b745a4197562ea4d209542b4ab279c4f6822d2ac61db48b597450aba15848c78937125e60dcc789a55260d689e7b79a26b54f217443d8858b54b1bec9a25aa3a0be6a863299a9fb0125f12d4ec5252f5148b64d0922caacb189c82f98c52ac96a6ea7394cd20396a6623992d3132a27d2d4bd28d18d56a564518934b4ff69fc9225a9393426a3ad48d02d30496a3e984903d11a1669e39d99a6b347228ccd19a86a8df51bc9015a8d82a648dad45cf7f1ef23df4b275183a3065d3ad44cee926496a1e3b69080b50b1db48405a838e82417a93cc6ff24f167360b699ccb5035eec70f59bf86ca0a6ccdf5087a4de421a90ad53b10fe4852d3fda0f2161672e32a99caa0c335246a5986720c169f62689686b4f7387c84796deb4f33e149a45967b2ce4d22d3bc43f221169d64f48c1b2b024eaad39cc0713ce68de4f48c1b2b0268dab48c9ed2392493ab97d96f2e5e5a42d2dc9ed0152493ad30da6134b6673c4f25a61b4b66984ab1876321016986d3089eb13ce63c44f6822934b669bc0c29659049227a2d38cbab01a22ea2d37d84b13c969b628491e8b4d75d047dc5a69aab608827dcd7b101524aeaad9d93f231232228b7d563115a1d6c9245a61b4b66984ce789e4b4cf47a449b5a6590c21d8c4285a6193da69844f3811113d168ae6cb8d99063e0c9c4ff5a6193da))))) (q (q (q (ReplayFast.packedGroup 6 0x229495553e39a6a4f9c9f18d491a96619c6a087d72cd2563cdb6cc8921756dae072901ab0ef1834c2288cb11f5648e4d085f7324661dadb4d3b72cf269cac9dc87332756d9ec1b88a3126d6946d289016b6cb072c0d79108b4ef10dcd3b5b63a6aa2a348aa55399a8254e2db0d091210d6d7e82f99cb20316d763f8905f362d6d6e7bb85fb20b16d664a0875b126d66164f988a3330946b63f687f120be46b2dabc9e3097616dc9a35b558a966b32d43d05f116247a44f286ff350d3ea67d48f8323d16d4e3f687f136a3417cd425b4f80820d549915461a8c227aad8ecd8b1a566c72da6c9e50dfe3d2ada5d1e523dd6d268e493f4a69f27cc454860d269d548e4f188732a4551ce3ac89eb0ca651ca774cee904416d1ece5979f21016d166ab9968b3eb67d44f25aa98eb66aa2da1d7b732f96d06c6f928d28856cfec1b88d0b677510c9da9b3ab67b49fc6905b3ba51a637ad9cc16b2e3955564f680a92aa96cde7cd9686b48f691c4f35a79956269e48295787af0e4b9ad9ac7310f1d5f0e10680ad2f856cce4f382352d816cc615699e4b65f408c8295b2d93de1d643cc9334aa47548c8295b2b9eea46bad94c9ef10e612d489f5b279dce4c92d92c9ed08e608a4cc95b2393de1d6c91f5b2180820464a145b1faab65fa2d02cd2934096c7669e8f4cb637506cb335b198a42458a855d0ab21796c5e3b18932b29f1b94ca75ac38ac66b0ad8ac8652fc56c4e1a895d6b3eb2234cfa5b11936a6754cba5b0f848a4fd2d85c38507066c2ad86c52525896a5ec909a9727596c2e4f69779213545feab58fed22fd56f6ade99c6a8e7221c37f94e728e546162b19184a8e74394a3984d121d16c266d0908eb60f252447e88d8b13727b4124989aafcf5f9c8475b0581c64e8288dc9ed023e446ad81d2112f7d6c06bdc8d40b5ff00ec9ba55399aae54e2d7ecda3211d6bee44492dcb5f329f48b15af78ad247a299fd46b2d4240627a3d85d07b623644688fd51fd968e64c795b2a0c7046c83154158bee2342bf1c54d2fc569168f2898f26d56696cd29a44b5eb1c9cb5454d993de0a94a6c50598ca6546c33c52fd8be24bf2d45c98f2d6d42868f2898f25a142ce85990a0b30b27cccc29a8ab5db5de4c3e5a238072471ac60c44731816b5e221994521895c46b8899f0b5b72eacc128ba8b50f2794295888d2b7a6722b66c395071a4da2d75ca6125a1548615082a72a413d0e4578f42b5e7428c9e0531d9aae65b2d73c2f735cd6b9686c90dcac5327b40889628b48b6984ab19a4535ca1d6c98e9abab58301041aa9324b5cb279cab19ae5348a6b04c5898f10eb64202d60c8610ec64de44f25a45b5ca558cd229a6113ce27bcd609af335d6263c45696cd350e27a45189adb271260dc3b68936b5d76bccd609aeb13ce6b94d309a4535ae688cd30956335ca6b04d768f6935e66bacd229ad720b214a4d7a5a2393d611140c59a23014e53544f49157291a4362d11c9eb031627bccfb84452ac60104d76902106aa584cd1198f113d20f9c1f88a31282a496ccef9a391e8e4bd44ff815b35b25684a175a23aac66a12d7ad02113de279cd7a98f113d228c4d1180a729aa54cca7090d92c7a4cfad7ad56335094cfe99f839322ad6bced60956334c241e42b49aecb5e3637c9215ac193da064c4f39ae5045a558cd6b876d22d66b048405aef975652e45d45aebb5d66544d305aedaed26a1ad75c9ed35ca558cd309ad713ce064cb9d97df31e21db48405ae99162199c2f88607315961e63299878b5cf110c9b45651ad1e65bcc3390b52ca2637ad72c9e527fa278ad71c11135896b5e1e09ad6aed7347cbb555b3914a5ada9decc5518ba4ef4ad95ae1a8965b4ad6fc9971336468a886c43722196b766c88da4b09f448c8d259d1985a05fc617576ba48649fcb475ad7b5ae5dacd30956333a2699c3ad931d8ad25862a21cc552756637cca6966ab3a3558c4a09110b5b727aca0a89e89ebf220c2b18854b5af6b5c4f189ef2ed66984d228f5f13ce08d4d6d862731e227a451883e72ed240847b899d108ca2974a219ad713c627bcd30976b35b6189cd2289e72ed23dc4ce898f10c5241642949a23068a4c749c4544393d61114a0a818b34724bd40a9815b2e3a5114071942f2886405ad11c9e306aa279c11a8041264a4104a1089e4b47327bcd1c9a23309d6b6eab19a84b5b310f421b9372b473613c1759a38aed3189cbb4905eb5af5dacca89a60a82b1de415382a1282a417c8109521a85e525ab6ccf7b1eea5b62c91c67b0cf13d462a88f50a46331fc640923132455daed3089e713da11cc440876d20f25dac42c89e310c227bc02089e913ca1574a90589fb13e38b2d25c11934956b567189ad39c4e5afc714519baf76466a853d1c913ca4ad44f156ad9d763adcb56597db2fa2792ccfcf711ed2667ac57c1a71d7662babeecf6d1ee65f72bfac75f1ee65fd2a32c6eb28c9689e7b49a26b38722f432d99c2a95f1d742a494aeb16327b40c998b0ae733db47b89738ade33ae475b96f0a7bb4f748535069a0d2429a9efd3dd27bd4fa683493dea15744f485550b3a27a42cacb4d96927d16b46cb48d7cb2db65a46bd5051a0a265b29e7d3cf32d942ee65290bab2d730e4cb55acf889a27cc4df845113d55d26ba489e2b107220cc415a5f944e697ad4fda9f13d9) (ReplayFast.packedGroup 6 0x401c9d0949529be27d44c796b907de27cc225827f06f203dcbc89bbd29c24c54dd1901f22a227bcaf8901b376e52148f398ed25a56f16ddc94952ac25f4a7f7c9e313de3fbc25f937ab7874aacbd3935131da535adddc9f50cbe2654ac75bc1b6ea5b129b6d1b926da406addcdbb92552537cab089f52d8a6f048ee88dd377619dc33a8fdb32e16f06ab087ef13e96efe9618a8525816ef68039423202d6eeeab09bb9255227d43f797a6a27f21cc25f913eb63727d44c79b1ab77327acddc9bbab75b1bacdd65bbbaac25f1addcd5610fde27d2bf6c6eb2fd96ede4a885f5116e4472ddad8e52e416ece48395b6b75f04a4dd75bb1a742405c02790fcb75f11d41e85badacca4d0add5c17520356e8e79c9ba2b75349441249b9eaf233c94bc85ba7928622b44685ba5818a032c80d5ba39e5a4c52bcbc9f50cbe5e5add0d4992c9a44e2b7bc9f50fce5bda7f7c9ef097e21cc4c789512d725c0c9758fef23c149564f7876524a95deebbd89f4b73f1bac2a5936eb73b221cc729042a05f406c85f804d05b56e66a708355069966c686399b0a74304b49d0554daa9a27badbfd04720cd428637192d8a91b065ca465561aac22792917d22f24723d22788c9f308863c429b1c56b0ad25b4c829979f26b16e6edcd89eea6bf4d7c9b18a9913d56e6e16d87590fa24cd2942d2851c4d40de0cc9396aac3558481b9b9b0fe6221c4f1854b10ca215281bc2f73737221cab089e329be6e6cdc29b75206e298c23790a113d66dfc8f296b91152152cbd090430fe26392850d56113c66e6c2a584710dd61bfc31092bcb70b11bc53184710a961bac44392a92f4227ac3f687f10dfe526c95e5b9baac240dca6f9b9b13e66dd4dc289eb2976111ca4a94b72d716e16ab09037373627ccdba89e30a961bacccb947529be1bfcc9f9b85292a5ae44cb899b22666884850887d11125e7cdcc901d0bf240bca5350a1a9be278c432993f36ea5ae48999a210a966e5adc2d0372ac26e6c4f986ff36ea278c2a586eb29be6e1485088a32d7140be350902eb733278c2a586eb37316e6e1ba844322ad6e66b9c949b203212cc9c9859926f56e5ebcf885aa267278c4329053101a44cadcac37532e544ce2599132b70b63b40c99344b727589cd4f536d80f24db2ab0d56137266e1417b846f29be40dca4a837513e6492c4439b8b93de158ccdb5561b7260e14dc28f2529c211bc1588355284643641b2834cb71f1db4ba95b93b70a11bc81b94df05ee65cca5d89f313d66e4cc9f9b8f37261fc43f6949b0ac66e14424846f206e0bdca5d89eb32e627ccc9f90532c22211437f915729be66fca1f92bd21421bb436f948f32e25ae44ad945922ba538c2e092cab7276e14237903707de6e4cdc2846f206e0bdca5d89eb0dfe65cc4f9856329be66fcab0887d11126e2aab0db8505ee11bccdf9037297627accb989f3327e1bfc2b194df296a19a4c2b5b9393de2544dc981930ec65582dc9c5633726211ca1f9560b72727bc43082f7297627ac37f8563296a467c42d58578c425e7ccb892bd10b6256c42e9856b7231fc42b1979f20856e3e4f78951370d6e364329324b7171884c9f94b5257a19a4c2b5b89888227facd9c0b13365492e4f78951370e17d4c9f924b228627aadc3c9ef15621fc4829919d24a96e16b3e8ab136dd553eaa79860b70727bc2b188870ec6410adc0d2a936fe51ac9255b7f8316111c8845b7da8ae5084add881b28b25ae2d1dc8fd11fe68eadbcc4413211618693792c4b173111ca5b5561aac227bc43094df26d64794c5c94792ad645fc2fc88cf30c2577493b5539acd254e2c74c9eb088a03dc91b565b93d61114b2d5b7b8dc662f49a1543fb1da062ca1f94b4b07b60f44f558578dda1b7c8ae894311465e7c49c96b912ae265cc2b570f98ba5c3ccf8525787b6495acddc3d7337548be9df922f32d5416e37f905ab69304a4da45037a06e2792b56c9f308865ab2933c87d24cd40de81b87ef2cf940de81b9b7b29be0dd44f996c536ea2792dbddb7b13c96dd64f185590dd651d4ccb9458b6f740dc4f185590dd6537c1f79475332e51944f5898f115a250c46c96252bba49d29d0c125202d40de81b89ef06aa0ac423793a11e4a108c1c294e106ca0d329d0c2f7206e27bca6f89e5131e22b49d08563337e58ca9d0c94311a227ac2fa903d131e537c45696b9206e27bc1aa82b108de27943f7818b2f5e4e84dbd85630c42511c456898f29be0cfca7090251e4660e447e88ff36ea635cc74867722725e7ca26961112b66de4a2c58e991fe23f4456898f0c42261cc3388dd135a615ccb8883731d16dee1b2834cb6f3436cab55b75915a158c44196970eee513442d895b21b5508e0279422a06f0ac423787ef206e27ac33589510c4269ac4c788610ec655a4dba82f736ef0d941a65037856211bc3f794df0316263c4a8940d206e52547928423070a104488e94e1207a17f40e88365200e0d348e380b3025a5dfa81bd7af12a2263c43087ef29be18843b188ad289a5ae47ff89e50ac666dca2392a9201621f447f915d30ae40dadbad4df058645fadb9c65f0dc6619adb8c75b31b7250445198dab6df158cc94564d91825932ac7d2d5157e4b4abb9c9a10bee5dcc28986e5208e433497a5867a6862a1496c4fe58dca15649a14fe79fce3f9449b52ab93ea)) (q (ReplayFast.packedGroup 6 0x4dee9bd93a52cee49ec86091b4a6f7152c375937b37825fea8dad85d2c496f068c3894b37816ef61b296f313ea263cde39495232a4b5cb3389eb08a24b4c33b98ed37726cb41f789f304fe0de41bb80f7262a5214dde9ba929361c9cb5c83b12be240badded48513d652b491b90bf01060b6c0279016b6eb5bcc4fa898f378e52548ca966713d64b4c33b92d73772152c3759a0b365a55841aa9b7513e626b4dde92513752526c39396c5236a238c9ac9b7d04e26f0cdd0963eb78746e4de1903b108e4b2adbed1952de627d4de39495131e4b4c33b966713d66ee4dde9ba929361c9c96b9b2d36ea27ccb6288e326b226b43759a0b236a49442a59b7d03de6f0c81d87a725956ef6b7989f5131e6f1ca4a91952cce27ac96b845125a663b4d9683ef295a6df4138827723f26ef402692a4b6fb6cb4de396f313ea263ca4a91952cce27acdba89f306aa0d9496986770cea0fbcdb79b7d25554656b7987ef13e9508e02782dab78f6ee42a596f313ea6f1cddc854b0dd6682cb7989f52846665c8ca9bcd23ba5e9cbfb84b326f616d48c3894b2c496f1e43287ef20fd4aae95589eb378e67928cad6f30fde27d2a11dbb90a961bacb7989f5365a55841aa9423232a6cc4a1f9b8513d64aa480397af377a4d44bd3985928b64accd8280f1290a19dc81e80e1217e49ccb3b985d274a58b430f92e8a32b5bcc3f789f4b7736ee44f2521fa2724b4addcd6f33772525490f89f5131e1fbc96986770ac619d4dce59e5a372406c0409bc2a43f5bccddc9495365a278cbe989eb36ea6e3c4f95b7daac20b74dbe5b6fade627d44c79ba125a56dd61bc837737796ee6b7989f53772158c3f79b7525525e9c33a867737396dd6b79983113d56ee6d9696f313c650fc4fa956106aa508cdc289eb200e4aa4c2c9b31377a516c07880e120461fbcbd393510cee521485f9b7dacee512cc7293a529366df2d98c2f53661616695488a512a2616488e82f5377161664a89858b70b27d43359930a87f63b4c985b9593c608d4d6056f393ca5bcc4f19b9508de219453184710ab21bacab0943f370a6dd4db789eb2e2e512c90f92af225667943f890530f4a1ea48ca949b28d6408c7e492bd22aa4944dd898b9810663a2a3ac94311466f02db7c9e30dd61884b9e5b9593ca5bccdca89e310ca6dbadcadb9506ea27cca4a96f313c61564375999705ee51d4c5c9b9506ea27ccd1c8621226562e64f598b912864512d1cc7ef34715ce68b493eaa2675bcc4f1855905ee1bacccb9b95292a0dd44f98865327e1bfca3a94590db619a44a191332f3e5ce2dcad6f313c61564a1f86eb332e250cd229b9528ea228c8a25b958c42156437592a9372a27ac37f8865110e1b6cbaa8852b72b27cc9549b9528ca27aad05c94f34155bceb798375371e27cab79d6f313d66e3c95456f393ca221c37f96f308de11c42b19043379252d4333979eade76cb42b196f306ea0e0c1c289f3370664fc8219b912bce2152b79c563365a5584b7987ef0fe6455c2219b8f13e55bceb798563287e69141f789430c421bfcd9682f7284666fcde49633296a4af48ab9ad70cce1bb436f9acf291e615cbcf9b9722a26f04c708727101e21744ad89572c4e45745009611379e4d4ab79d04310aa5bccaf3c8a30eea1ddcaf356f387de18844f996ad08865bccaf0904712521dd43bb962724f245d4da4979f02ae4084b789222b79f1aac80e5b8386ca0bdcdcc59bb88c666eade8c5f511522342de4c6ff37916cb64f29b2d07926f42d96db2d370627d4de889ef12a21cc443092550ac66f3c95489eb2c66221cb175b2db7061fbc4fa5859b3ca516cc2c92a8b7076f442379b8313c96be67eb9af92a116f46de89b8313c96f464f7895110c21cc492a9bd1292a6cb44f29bd106ea27cc9259bcb108e6e2ade5c56313de2184443885ab65b27d44c787ef25a644e4d9696a6a87f064ca1f5bd193de2544430873124aa6f444f29b8f37956f464fa87ef379a6f3e4fa873124425e9cb6288a511c65fd489c5bcda5525f1c4f5524b93de2544430873124aa1fbc3f8946b24956f2e17b836513de2544430873107de27cc93b8f1104fe110cde59681009a6e6ade5c7e335856f2633494b4b78317e44819202af230944dbc5b7da8966722a8cc2452a31579e4f286ff327e4064b1385252bce2064dbe5133a8ea44cc8a2524b8fe627bc398924ab5af6b5c4fa4fefb70e45fad6bc9f32d5a6b5ad7ac8a735e96ece4f1854b131e1bac30d9bb329354e4e5d585cb17516eceb1687270bf218c4b5c97fb37664dea7f6c9ef0e62263cbc38fed096e506cb815739a40617d42fc89e30dd6665cc199145203a4794b9c914313d66884a4d901909a64e4aa81d50313dd53e64f7887329f16ee681e945aa9f353e44f75829934260a2a7bc81b29ed4516a2c88d731c24512b11d62320315fee4f186eb2ff55586ab089f537721de4158829d13de1fbc430937913c96ee6ddc89e4b78b27d432f90f4b0532544c145bb9aac26ee4a4a9bc513ea1fbc2b1898f25a619d433b9b9cb78b0d94de289eb37725254ab089f529be0fbc4c796b91fde6ee4a4a94df2ac227d44c796b9378a5e443f792212b1e237433a867722a13fbe4f186eb0a96665c7f79bc113e6112c13f80f7262a6e8caf89949378f3b048175151af3e65c2bc8cf2513d6) (q (ReplayFast.packedGroup 6 0x3c9e3bc812b322944c622589f526d252544a089310c5644c2883d53d202d47461a391df13d20d24c4485630ef20d04a98888713e64744af389f0a3a327a4c44844b26d252544a089310c4e18a4a6989f0a3bf1de48ef82a713de474488389f0a3bf0d1c1a091df1e5652ec8ef82a113de54c44f48f271e5643e4d554eddad1a50b2883c9e50ac6221cbdf818b13e947460c289eca9a7414cce750f9aac625744f9844b21f141be8279324aa6327a41a38349056e0ae4a9882a513de0ae415b8339068e0d041a4906f13ea50f422394d307960ee48e391ef01064cac8e89041200e071c0e191071db94746041932b208227d422391ef23ca27a480381c313e251e488391d10fc667baa98c9ed2aba54c2e06c95d329541be3bc82a513de41bc4f85699ad32514adb8c95d36e16ef68899bbca0df1fbc430918513c9680ed67844731f949a69349a029da33cac768906eb14322b4c8c5303a606279a964d8ed23ca25bc968576baed627ba8a3d147259227ac81d824908a248da786cf0d3141702ed678445341a261ac90d92113e96dee4f6862136f5702681d925cb80f6dec4f65c05afd6423ae01c997133628029a4c62f0c624d2290fd21f13e9628e9359bf1314570064a19144ab1f563c4fa5bff93da526cdbd589384d6624abe1c0ab2f85446e4f6847522356ff6bd9998ab7f70924928960713c94c360f7816b26196fe62b992bea0ab41546cc50ebb1ba4bbabe2c9ed20be19acbd897c4aaa3181caa8581da85a406cc0e90eab2af2574cab5ac38fc66b0adaadb5513d9496e4f5818b24b56fde4f686e5317a619adefdbdf13e56fd64ae88a330016fce45c9bdcb7e349ac76b9066b7df158cdf6c88720856fae95e8a95257544ce8998932b6ff6dfcdf4ca3326156f9e4a1894113ce01044f75be593ce0f6cd235645a9c2591480b5be3915a64e2de6c98f37996bee37f896335f55f8e3bc97e2b7c327cca179bdf84e660e2ab6c6212ad96f764ae876d3001435e86b9366b7b719acc5854ff93c621aca7f5bd9a2461d24188562f88e211bc4f2962f2cfa27b2debd0fd24d63b5cacd581384d6604adead3a733e13fb64f889ef10c2263c4a8990133aa3fb2de9d03b219a19e433e94d6b717368cba75bcbb0de4692b17c7ef13e16576939995ca447221c82189f0b5ff6bfc80d57c18bfa5f02b78d67d0c4e18a48895b498fde4aba8bad85d2ff556d64f887ef2b69578682f8fe4a6a73bf49945bcfae0a406ad57c9f302d605bcd57942cac2327ccd57c275355d454681e85fd25fd6e5e4f686dd0df24d12c71c9e9022a0fbc9d65263a4c6638ac2bc23523724db407291a8abcf1d64bdf5109a21227d2dc8c9ef0e6245664f7894122b152e6a5c9686a2234444899cabd126161c64f7875930e13bc608889e8b28721944338861328627ba77ecefd1de20c4add8cf011de60c4ac64d79f3191469e4f6822d234d455680b91032eff5974bbf522fa79a27a460d8c23245d55d662e965518f255d2b42c7632d09650e4f1822d32853f264f1851310ca4382d82c8810eda1d243dd5a6f8a9a69ba959d7b331da080c9a1545b82520444afc89e6a127406c8dc9092b0b33f6cce45b8586ca50fe13f8ef6b663279c4f189ef00825a34a5f5aafad0246929d3d679279a308c7a48c5f274e6abc8c559cdb39a279acf2c9f304f60ddcc97511d87b6617488e89eeafef38c4b00d3c52c016f364fa87ef25a54a964f4926b2e0a50b2de1c94312616df67138e292b0a0eccb5957fb93ce05bc01d9a8eb78321d48bf55478bee551a8dad4572039430646888d91faa4872999c7cf26656a5e9d59a96acd731acb355301a602279a955c6a328314e667d79398a6f7411c9355a7b9b4269eac6cd49534a952064f887f1290157b61ad95eca8d31d04a345ba193ea444c96956d786ea5b5ac86c653321a50cc4f35baba4da279aac8cc2d185e27a4ac89baab24319ac96d587b93ea26ccc3d594db1da58e29d6c16f009a464a9dec749111a1eeab9fc8632e7d462eb3c93cd18463d249e0918b277a31549d593ad329a6482dc0d8ed032652d2925d7b101524dbad6bd8c52e6e4062b85d7cd35216ea62b195f6b7736ee414e89ef05621de4dd4970b2c2a27d4d6b83c706ea492c4f95ad7b7720a744f782b10ef26ea4b0a970b35ae27d43f887f313de21843988951370e4954c9f85f5370227aad6bdbb9056a0a744f782b10ef26ea4b0a89f52e161fc43f6949b07de6b5c954847113d6279493c873112a2199cdc35b6f93de2544bc35ba98ac62792884c44522116ecea4d9b72a32b27d44c79194b77b44e4a2e56198eb2586292ec9eb01ee4972dbad49920314656a0d92d2b2ef1f8ccbb55619e760b6ad96c18b13d5682e3069364a74b09cc1d15b7fa4a26dfade3c0f713d557de37f95f6ade7158cc865bb993ca6ee4b7989f5131e152cde39495274a6f1ca4a9bb90a961bacd0596f313ea263cd969561232a4b4c96b966731da19dc4f5845136ea665cdde9bb3375252b4db7827123f20b8cdd098d926f56dbeb7989f5131e6f1ca4a91952cce4b4cc7689eb37721bacd0592d70cee6dd4dde9bb3375252b41b29b2d2ac20fbcdb792ab0dd6152cccb902d05ba4dea9d2d6ed0fde4b4c33a86772f3d683645289f2b1b31cbcc6c5bb3934626b42a586eb0c3e6ecc4a586353419) (ReplayFast.packedGroup 6 0x1eec3e382e525de6f9c4f1886513e1446688c98892b3d438e14d90e2a95746ec8fe52f7a5ee48da875c9ef0f761f1c84c82e521d558967b68f692bf722e44ae95fab6bb49ac16c912c9f7763b47dd562b89a62792b2cd6592c56567e928959f13d56f064d9979d152e4b6aa0fd68f2ca21f5c6a45b0393da08acaad910a9fbb3dac7b695c513c9686e3fd888134361dbc42c886113e1686e3fd888134361dbc7b68f6b10b657144f25a1b8ede1d244409a1b13d23f744f6847510d6278c05489b30ff604a4ca688b931624b6ad0dd88f117225743be892f1f121f1a7ddc42525b53f767b68f6936e167ce4db99f29e871dac7a15aeb93ea6bac8f759f38fce22b4cf9583db59e110c9ab52e993ce526c97454c184525302d96db2d30793fce32f86e528a5532622598c2a657258c99555e7910e579a9b0c9f506ea11bccb95671a4de59c2dedc46d37b54cae447914ab1ef448c3a498d6a1a7434cc7b9b07b1ba27badedc36725716e2621f9b88a367111c8fb578f93ea479cbc75703822a56aaa34c7ef13e1595e8c4957113d560a6c1487ef10c21d64ae58858b05352541ba89f3070a10941c184232c5e53843f798292cae1de4a0e902128d24064ddb89e72e064e72b2bc7ef0eb2595ab81d703272d60a6c14901f238e1fbc1c2838329c20dd44f98411084a108ca4a962f0eba595c1e582a5236627ac4da9bdb360d60a63f7898f208251e2d83c731131e6c1c4f289e93052279426991b313d64cac81d875d0e624e7437f855f26c253249638841111e3fcc7ee8fbb21822534a9d8a010d5e686ac14c9e729325c02b2bd657070a0e0ca70837513e610442128423292a58bcc1489e7273a6c0ca0f957720824cacb81c98f2d6e020c4f558298e62263cc1489512e062344de08077207a07441159b0313d9595e1c2838329c21094211962f0fde595c1aa941f0e626d74a0f8731131e55ac1ba89f32c4a0e0c4f394ab283e1cc44c7956b292a4a4c4f38f47209e4e9adaec94125cd595ed8189ed2cae08ac8be5b03b606158c4f2562592a212f4b1253a7a0926952d81d61536060d32828d051185a4f3cb368c07180a28ec617508393c6413c841508593c6413c84257738cb65dcac0ed81d13cd4306a8090c0b7830d54de05263a4c627c27f7cfef13e166d6cda89f0a9fb53f44f75a87915e6a1ac3bc8a930ed648e32a9922b42368444f5539fae524e7ac86c6ff32196a5ed4b918ab7070a6cdc15a51a0ea6942cbcc7e332f1654eca989e2afdf19acbf755a9aa9a56a2c2cd05f30b155467b79550ac8b59144f1509da13a4e9abbfceb92efd6f5684e9bd4b75b6eb44f64fe79fce6d72c9dd93b13dd6d6e7bf9b5ab5171fbcd455741af625d02dfec6eb37f9655e7b49956a01f403c95553ada75a27a2b6bd6d713e551a64539468a6674ccc4f75af99fa66be2db9db7313d96f26de489ecac331f8cb0c5a77b4ee27d2da7db4f13c5416e82d89e4b73f6e7c4f64fe59fca27b292bc29d24ad6d9e1ed9b66b5836b044f15ae7b5ce27d2d85ca63361561e637f9878b5b36b644fa56d99efa5b62853d779214d4e361ed938cb20364044f8566386fe068cb31553193ea4b7c55a92d2b7d76fac4f659ef930a27d2a1ec2ff03520284a9a5bbfb77e2792b9ed73d13d954be159952eb0cf619c4f6564d8fea59327a8c7e91ea166be3f499aeb15f3adcc5757f59eda5fd282ad0551b2d5e76bce89f4b5573b147609590b3b33b2c7639590a3bf0d241a0834713d2477ccec89ef054e0a84d5589f5287a111c8f799ef13e267644f782a7068e0d041509aab287a52544fa84472a620ce43bc99db0ef2477c1a39aab33b227bc1538341054250f4a4a95313272279c4f889f5088e47bc4f4833906660d24c1b91ad2a6260dc3bc8347355667644f782a706820a84a1e94953272279c4f889e9066665444f180411e4d46b68d6949532724084041932b3182448c9cf9ac9305627a44f384471dfa3cc4a1696f5071654844f280f713ce50b42b19bbd257a5ecc0e38f0b212546b6a1789f312ba46b44f293fd13c6010479359db926e24c44ae86290c4e27cc829942f2042020cbb499db273d67bec4493771da2020c0e1932ab1ab0104a14593580824c0a785c03f260554864f481112c194e7e314905f0c4e414cb9a5bbda4a21bfc91b5aaba3be54c44f4834706921de44f29aab359e111c22589f312ba22e4df9892f13ce63c4c4497230c52444cdde9185130a4e7c40b89f0b5572794d55924513e16aaea9899d913de1de44f49aab37e6279cc47983705420a9c19989e300823c9e4f189e7323a522c80b5aab93ca6aaca98877906920d041a389e923be67644f782a7054227cc7939be313ce22b407b8339200e08d4020963d292e5484c8e90231e163c1cc9a98372e3a24c4ae6816f02d618a48899ba1323219dcc6a942d04ea4c54b40976913e16aae4f1924513e1543e402950e9e4f03dc4f6988926ee0924b2e8083265606d40f551d193e609d498a8f3f063167664f295310ef267648e854fd9282228c4f8886120a61cc4d00890322fd51fe2b1947f29fe53f2898c8b9322a678c4c786293402237446f97dd300953164ab94c4ae934384bd99748a3a3477ca9889e9068e0d041a4877913e647448988f2713da18ac4f4953113e647443bc834906820d1c8ef99152261)))) (q (q (ReplayFast.packedGroup 6 0x4e3ee3697b1271e1fbc4f8538f90aa21944f8514bb02e27a27d2d26f1f493c564a19495381227a478a902d13ca452c49d893f1346461c96192cb24de134436386fb20ce605c4f89653077e4bf4b91886f203a1e449c75c7193ca02b449d893f38da3e64e2f895d208e5254e238211041a0824bd8954f13d6482c4f8898f38e2411c4f48211041a0824bd888ed38b23bacc3086c731f171c69aa91872586714c3d59080aa9f0d94a4a97ef36c61bfc1c7954f38b171be0549c66b8db278c0549c66b8d7279495f92c320766ef2e2fcf99359e106491089f0a8bb219442a5165a2ca27d27cccf9913e25ec43b69042b4af228ca2c901d0e5a62fabf7c2f705f65f1c4f85147b8aa27aa89bcf3f205d3e664f882130152278c10697b10eda219442d87ef1f314b7ed67844725bd694e075816b380d40e63ad89ef0ed61dc44f286ff20725ec405489e32b5e19ac4f988ad015602b4e2382130422083410482052ef241d4c498f4734a609eca6f89f1131e61fca9e913724de134489695dd285a2364ca0937f123e61e48a3513793e2263c4f286ff2f565a1c96291370b761494bf79a570aee15c4b29883d2401451e0ec8f031dea0c42c0bc9e5302e22b44f289e31ede3da44f8898f23ce14248a38986b02f605c4f85893815602b4bbc963d20ea624ac0bcfdb0f765f74c0b4f15a3e2279ca16971d1e2a406c01f930736ce4e343b586cd28ba417ae04d1f103e227aaa2ed1f113d6279ca16971d1e2a406c01f9307271a1b24896926f1f4a52a4a2e9236b8d31dac3b891390ef2082410691f113ce22b405489e304225ec4102927138d20bd4c0989f1314670243139c5eb8d327ac05580ad292d3e664f289f535ce432c4f989eb114625747cc5c678eda5ec482189f09f331bfcdb189011f313e7686589f49f33240c7a55b5d89a26d72e32c9e509a271943de86c90d7e3e647ce935ab8cb27947bc84d138621ef2e31c04d02de05a277ec9eb01ee6fc4b2d98e91dea3bf2e2fc9e72ac660ecca59c5f13de406ce30c03f02de4c1ae2fcf151e324bfade0dbc113e97176ca096b911b260dc9815c59b8b227a2e2dcf930f8971661f99066b8af03349945ae5b5ca27d2e2ac0f129114bf630492fcb8a749bc82396dcaa4b2234a92591ba92a0eecc8d59ff9d963b1c4f380e5285a67fae23dc4732a227c2e28d9ff02de279ae27c1d503b24794cd15c4da0be49cae25d05f387d7126c1b894328a1711ee2387e313e1711e8b589e2b88b60dcdf3931eb88749bcab19066b883236454588d4b87f1d8c4a09132b87b189cce555f7a46e4bd477a942ca9d36174a7494eb13dd541ea8389e4afab02a410897b1040a434cca992b11e4a5f52c4ac9a131c262549015531aa6227d2775d42f1dd663a28c5d58123154d1e7ed959ea4e72574d644ecf8eda567abf6c6212fd93cae7958ecf202d52be31494aeab474bccad19272b2a7434cca9527393de49ecc6e9273268d44a63ac9128ad87278c43286e52d8657dcd128f850c4e6322e04d1e720327024c015c3b896a5e62e1cc7ef13c621943b69184b86f1db4df75c35a4a209249ca89e4b8671ddc84c519ba08a466ab74d01b285a00ecb745295953e4a52e18d1c1257e3e6c80e58b9b17227aae17d30b026e419ae16d05f1261559eab389f2b85708bc11051cd93c65ecc37191cd264970a6c7d968eb84f0cd4a089378a83f34f4b47941f1a9569ceb3c9a72b7676ecc4f65c258ef20a94b3a57f79c3e4fe4bfb5c23915a062cc769c230fde27c2e11d2d3131e27c2bd3c7ef2f4d40063dd90010f856f5e4f489f301ee0faccf2808127426f5a7dad5c5233a214a7d9cfb31f6a4802e10c9e5111a416ae0fc9f307d20dd493b5c1d88e627b437298bd31e549f64ae89f313d209ec87c58d5b1aa279a7d8d0532d8d45962219164b46b68d41c19156a6cb4d947d8927cb83727942b18887238170669bb89e8a27f44fc4f75b6f896e6dbac8cc9f5114a6462e0bc523106220a2e0ac0a5006e5dfae03c9e924d628648965c1193da1884e0885630eea1ddce0350a188e627b431086ff2141704e0c591a8b82318848995c0fa4a6463c49a50a18ca64282849c9e50a56220c37f85632595485eac492172b2157ce0c995f2b08f1dd43bb9846b1a7413431089e931a6442adb1db6313e54d36117934cb19f406439f98ce9e1763b432f90dcaa6322b4a984efdb14603b480d5b3393ce0454d995897910e1d64c4b58c191023c9e3f19abcaa632644a9851ada3d2652acedc56313c96ebe1529baea49b27d49269aeaa557052cacd57c192a25f029d3d02d28593d1e1ed90d12e0569a61149a68a5270f941f689feb6bb1f3c87451198ef21d64b2cc9ef07b6010479a55578f9e555a7ddc9ef10c25e1a875c9e304564d2a927d03b0a564beab8cc9ed2e32493ab15c4af099e4262d0ddbb924ae279a7eec7fb11021dbc7ee885b1172686a91acef329ad686e7ee9a1b13de1dbc91a959f271650443a4888112ba24e4c2e962b21d5567e45c90e392ba24ba91acf6b1fba3da491a9411343627bc3b7874911023e24871959f11021d24d0d8f6b1fba3da491a862913da27bc7c490e3282222e43b789b30ff611d409a895d0c4a1eec3e389e713d20b9492b83db25de4bcc7dd80411e4a278cb2c9119027207fcbbc8f0936b9567ec47895d306e) (q (ReplayFast.packedGroup 6 0x27c2a2ed45d2f62083410989f33256278c7948f0d115a27a47cc912304220824e218f2913d25ec4106821313e664ac4f18f0d115a533ca2e923313e664ac4f197b1041a084c78689e528ca279c3359563146240e48409c470422083481293312ef1711e82f8525241a27c2919d7b113e664ac4f1945d13ca1bfc10482111f32448c79489e9234a5fbc10682131e1a51944f3866b015602b4456820524664d9c82380f3202e4094e238ec11d8a05bcc0e9179207a49bc76998ad258a4c1c29298371fb670b2e23dc47067e5a02e21c9eb24ba710c07b808113de49b487c89e738d2420436494a924de45e4a169147312540e64f98a312ac664ac4f197b1041a084c78689e528ca279c37f8f990f4640e4962902327715176bd8820d042627ccc9589e31e523c34a2e89f09e1b27d4d73844313e24da4432988510a93ca64f98f2913e664ac4f289e3248a27c2794cf2913e9710e4f989e913d6497407b903b0eb6710a7cccf991e1a27ccc9589e513c649144f85c43b20a6454e2186c925893e6678689f31f323ca44fa5939b2725d54bf64f2986fe0df44f29779386e27c2e37c9f128221fbc42a5a218fe26882784d5b72d0d462e60d89e913ce301c8c5575b8fde5d6a786cf0d13c968ee82188650eee414c42a57a1b10a5e829c7d45936c53c3678680a913c602b49c789f51f3202ac8e389f125872574da993fc9e1b70dc4f84f2b92ba1db449b5221b44a70f4bcf5c678ec6678abd0d7a113e14e3e9c780a938cd4e3ebd88f99271e4884d6789e31e563c344818901258651744f85011a02216fcd1d52c393c627948f087ab388e0834bd89c6b25863c24e374f0d9e561de44f19221136a27ac9c788e511ba6b3c480890313d23e64108820d04125ec41029c670eb61dac3b889ef13ca478478697791e4a3ca493791e338d61ef436486bf01d64894bea95a328b24e34e324f299f32278ce3382052f6208241068211388e48849c788dd1e561d6c4f78903120227948f08f0d2ef23ca479280ad20ea1dc43b591390ef226d44f588e5359e56c47cc89e338ce0814bd88209041a0844910938f11ba3cac3ad89ef120624044f291e11e1a5de479287710ed61de447286c90d7e5f54a2c9c6509a24e343de87e12b4556c696597ed2b6240ec28e89e720520c34188905f2a7e4a8c9c6832b207a4bccb8a971cafab1afc4f197b12faa0eecca9850f13e15f5635f86c9227252549368935306e232cbea85012a7d3c364f189b5359e52547848f0d38d640ec93792cb20ce1b241df8f149e57278c91089b513d64e3c47288dd359e24044818f9904220824bd899c513ce3cacce289e713d6240448189e9292a711c108820d04125ec410289e523c25b74784969d079a0eec1df9141388e5ec4364862726ad450649c894111964504937814d23c64b0c98386c720765f2cc5690a92fe545064f78209042227a4d2997b1228251a4040942d217e09c48a49222a8d3711cbd890a928d2213ab4edc472f624204b9186c926ad5b7691b9c6b207649bc96596dd2d393cae3dd87c524de3e4c951945938ce27948f08f2b1e123c34833903b077e5a749654f2b93ca02aca4a97b12ef23cac8128f2523aa636ce06851d38b147564f189ef36ce489493d95a325e6637435f95ed22e64752e2cc6c9259545261b282daa6af18a496597f338df40ec854569d8d924202910d38f1202240c7cc8211041a0824bd892212d3a64ac4f189e523c271bab4ed69d1f324e3c4ae9357208e4524910890112065254108820d04125ec44f291e138d649bc83383bf210224dcb9186cd0c5223244c391e713e15a764f180a938cd4526bd891492d3a27c28a4cf99271e48843bc895d1202240ca4a8211041a0824bd880a913c627948f09c6f26ae411c8a49c6b24da49bc1df9066a2932404bd880a913c6240cda689eb13ca4784a4a8211041a0824823920b38d64b2c93784d10d921afc833945930765f5428789f0b8df0e341c8906724de71aa910cf99083248844f85c6d8ec6636ab4ec98f0fde5a729c7cf99292a4e3ce36895d38de26d44d689a3359e719c4f280a913c64e3c4f48f99292a084410682092f624524bec839138b249749379c6b2f5652a42dd86c9341171b64ae88fab8df26d4e3380a913c671bc4f7938f13d23e64a4a8211041a0824bd8820512ba4524bec838d07224974833903b24de4b143648f159e2a24d2b4ed69d2b8151763f7945cb8df3e64a4a987713e14e3e7cc9495271e61dc4f8538fb8ce4e3ce379c6d1f32717c4ae9047388e084410682092f62657c4f29047292a553ce0491f1246e71c449a83bf38a6628ce35902d0b6e16d44f8901d1fa2480acafd95f0cd618348a5595fa08e27a4caf86cd0c4e605acafd04723e25254e0489e513d224d449c83bf0ed6419cc51995f24de40b4e3591e125fa605ac3bc98f340171c636494a938a61eac49b538fb8de71b47cc9c5f12ba411ce238211041a0824bd8893f12764e3c36486cd0c4e18a448f97f313ca452caa789eb241627c4965898f23ce5f748c39804a71f27bc7cc895d208e52541088209271e02b405589e538e226d4db1866b30ee1bfcbec838d285e4b6c9a38fa520cd71c6e3880ad38de71b47cc9c5f12ba411c4f494950422083410497b1040a27ac9058f1526aa5f6477590810ed61dc489c91f313e1) (ReplayFast.packedGroup 6 0x228ce065c15853e7052bd3d7a713e955467b99550b14362844fa59a1b34227b2db9db7313d946068c089e4b13362644fa5c91a4de494495f53c98fee4f22e47d25120764b1aa10c5250cd25082e2ac18738a9655e7b59956b5f36be44f55af58fca6bd2e46c8832dfa216ae44c75910c2414c8c25c85910e5f62d39d42d232541a644397d8b533479cd4c5c79983641448579c79192a41a47b29a7339095c569ed9714b8f73d948345715ae2a41a2d1bc94739031d8c498522fa45e72049ef8c072cda4f3c4f390af390a2e5c8519a36b90348bc603966d279e42bce3c522fa45e306c828522fa7a248bce409c7b27be71fce448c62a45f31849ed93df245e55d2be7c7712f9d48beb3c922eb917428c9e65c89acf248bae43d1e924d972166319c84b9033154e4093e9192e5bcc4f25c8598be4a02e41c8ad24d97206e3c8b97214648babe7c4d32f9d71fe4f58c6b2312710ae3ec9eb18d24a34e2153e58c524f92e3dcc6b13d64f448c493d8b8f34f4463193dab6ab1bfcdaa5c77af3e24e2b72d6e502f205ecd155a0da5be112cd065c7593e6408c079810f06fe3f6cbe592a4a6333cbcdd19318b8e75ecc1169866a24f27b41149126b1f32574cf15b41845a6b02d26c43f34994eae9d59b40b0c334d469e972ea6972eac2e68ba8b3431b8ccd058eba4be63ac9a554018a6250048435b7f93d249448239b7eacd7065cb52556daada27bada0db412cd53bae2b189e49f4b1104c0352fd8b3a166c3dd5817b03e3f2c9804f1d9e3a46a2bf5d17b2fd5622e41b988ab26b5ecc81e863b3269452eb179bba9fa3494412494b4b8a7525445c8f9cb8e31fbc9c351f18ef20a9442b52e193ca60249705011a0224572c26d84d13d1458e4f48249033e04a47995b738c426dcaaa2c9a12a895f4ea6f873129b16a2ea4a9a8b2f125f4a7ebc5632bcd3f4e7e98fd722c547b622191eca7a74f4c4fa575b8ca61b74bad5c5bb8b61eeaaa7c9f520ca43d2cafc9eb0ca61bfca7358699c4e38a448896d530d2279ce2fd58113d15cbeb97968ea16b54348bf506393e66794831575d8eda5cacbae885aaedf27d417b976eb88f3afc75b8ebb13ea471ce2359bd8fc666f2cb7d68f32de63ec85a5b7984a26de2bbec35f047e5df2d04d37d26515eae4f982793071455680b803922a971664f1807737294f2633993c8a3ab27b4b139278a8d30a9423783d0b1fb0e1499851cf846a473ade2c9f5378a2afcc7e57df88ea5f7ac9ad93513cd51ee2fb947aa5d3279c7b68f6912a212dc9744f3393d227ac4f983eb1e655fce35481f513d542a6a4a98ed084a5152be5d56307d64202bcbc9f50fce5e5a833c3070fce4b42df4dbe920cd4d5e1ba8930afef5b7cbfb588d8eda62328e5c9eb088a472a8a0c0e538255dfe80b92ad006a5dfabccd79913dd5a76dc889f0adbb414c42d55f3abe627b2aadd55b272d3c564569212b2a727bc02083db06aa0a9479a5715aaea3d92d29c9e90222694a979c9e30ab23d82c44d65d31114e3e9c789f2a5471f8c4f8553f88de2152ad8c9eb13e60dd47995c4d9eda3da4e2657e3854a5f8ab30c8872cc16866bec888713c95bae31496eaad6b365c6cc957f25065ad48139a18b89769943f887ed38957196d6d93b4b6f30fdcdbc538d93d60204d9192f8ab47694c4f45c61b8c2279abeac6e10de22802dabc9e310e61cc4a3b9b572a1a407275ccebf1d7227d41be90c4a3c75a049894f3393d227cc93a980f1e663bf294ad2112ce65c24990548d86fe52329f2da2510ca63229f0d3e127ca63ec6a059eda02e430ccf653c1acf24f02a0cc6e50a262684dad5191b1da29149a2500f8f9a1f2c8079191283157962ac95e4a6674ccc3e784bb25295fb60cf9344ae3f1f8cb8f57559e5a3cdc18b53b9835e06ac981589398463d22d86c9e530126c3480c5147a0a6616a865c46f219561ee452987ab8d36fc4acd926aa1f324c48999492b85b1fcc17b9378b05709d4c15579188d25e42769d0411eb13d867b089e2b03b090c12589fea0c7418c80b5c4793ea11bca1d90caaf3727bc25f979aa07327b437f9344ad5b27cc1f996acb853490ce1452338bf63f5c35a86b12ca6235a7a0c8651e81710e63b8c8ca8bb24244868a009fab47a4de1565181ee31a2e14dc292ca15c364f288872fb16c8e77a8f03062551964c79568aeb71be436d5217a0be6314c8a5869b0d2485abe1c9e702de00fc8f55347a0be4d1ae1ccc5523124ebaad7c16b2d015f66bec80a913ca56bce1c89f0afb32794e1b89f0ab5f56bc4f180a913ca70dc4f84f99a8ea4072c42c86513e13ca6289858eab5f56bc79489e5310a3e64bec89f52f625f0cd67844713d61bfcbad55af93e270dc4f2588593ea5ec417b89f1310a219442a5a1993ce55fcbed966f285a00fcb8e9307207a68627cccf9913e15d6e451895d31dd3e6679492c313c95f667948213041a5ec4bec89f506ea3c32becc9e5258627c2794c213041a5ec44f9992b13c63ca4bec89f33256278cbd88f992eb627c2becc9f506ea3c327ccd7b11f32448c4f48f2913e65f64c9789eb3256278c4f286ff2b5e27c44f2992b13c6519410682132fb26914c9589e304226c8cb8680f326616c8eb8188ad306e0f6c88e89ef36463f54d005465a8ca279a794c9f33256278c109820d2f623ca4786945d0fde))) (q (ReplayFast.packedGroup 6 0x15644f992a70dca197c36d8f8922c2197ce0e88b913226e828b0c9f322c272c44f85161a2c21fbc4f851618cbe4a9c372916113d6067cad9855928a61b6c4f2906909a222b4a8789eb0cbe1b948b089f308e6156436d812b28a66fcca6089e6aa1f2644223865f0ab227cc4ae89232c6273bc82f950f2f4a482cb274f8f9f1e164c7d79401267956cead9888713c956ce4f8855910ca649a889d113132256ca87ec62137d544b6d679cc09e531564d1d88650b32168479493811f026322e0ec65b0c4e653a953d26f24a24a9cc76865f0ca627ace0e912d13ea03dc87e9d2f204a433c9d05d2fb17a134c4f2512d93e64a9c4f889e509a6512cc5e5c1da54e194ce0e89eb01ee4944362865d0cb649bc8965c1d93e64a9c362865d0cb63f6ce0e512d9fb6588cbe59be8abef27ac80b9a3f01e257dc8965d2d8aaa15448f45d2b8eb66452e94d68f35a1749e4819c40b03725048f489309f23506428986e513ce18847c8981aba4b268428989eb0bfa43340c5965aac47279c4a185fd24da61cc4579622ac0b6c04b025cdb9a52736ae91c4d333617426d0a9d08ba436854d5f562393ce526cb115c9d98ba7272e8fc1170222619a869c9e726ea010486954419e8666c2e0ec95d2101553e07b83f337d1680ed9d968f2bd6629a882c9e70bfa4412ab6c2b12ad941b6b1e8f34aba31fbcae8581b9342228c2fe89430cf21a6cc0d5cdbb932736aaf0cc953a0d742e4fa91e737754a9e3b689f1254e279c2ac92510dca144c43286212fae27942cb86ff0b4a167ce8589eb2bc2410c42d906d34061fb43f790532a9e7074a20968b292a5dcae8ec95d2e4550564d087f120a647a4a0a55e1ae56216a953c9f10ab221944f285970dfe16942cf8f29254e27ac8368f812a9e1db4432855910a6216ca2f87ed2bc14bce7c78f8d1e51637602098dd25e5746e2fd980aba331bfcb0e5d17822e04447f25d15814e56b2e89d06913c9600e82f86c5300547e63b6944b2e6e27cc891837530a14b9637392e4a3776b3c8dd91f8a82f1d5ca0b5d11b04227cae87d49507767436c1b9212ba17155437584b30b1d48a67b58f6d245172c64529cb0adcf278c4f7804107b65964b7392eeb2db1fbc4c35a7f93d631ac8c49a7eac0b4c74b02996cae1f4624b875d0998e6741e8c498a4afef66a441f8f3cafd745ecbf58da7211e4fccbfb519b9b4e368484f908f233574169458d831b156c164ae9b04ba07221c4f25d01acfa2792bc3c9e324be4c9cc75904f2f0d48d677f9234b9ff57acac85cfd8c4e24c2e7dc77924220ce44275cf982de01349825c979a52725a794c6e51e5173de1878a5b0629611680c905f308970ae2339c2ab9eb26844f85cf3a9c256b2dcfc621373d56ae09495aaa48734ac9215cf192ea619ae77d44b13e173b63f79924b9d71fcc3f79368afd75fac4f8530f93e64c54530930eb9d36ee4a9789e6a5bb256c96e5b41b682278aa2ad45513e94b3e4f6910b14724b3aa0bc725282d739e09789e8b9cb279c08a83db28a1738e713890f1c515cc61ed9468a87f110ca1f58a7b14e5cc2e70db4539b265a2d52c54b0dc26a92e6fc56313c97376d799a0eb9b74c74cb69cd9b1f634f2e6bc79b1a9564f6e0a9016a4f727bcb0d927a9dbf3b7cc9e5cd5a4220d9442c5cd3b7ae4972e68c35d2d19733e3f7972b22c93b5e433835526f158364f481292c1a3b5cc1a5bad8aaa1b949154f719ede3dc433b9bacb267239cc995ccd93e2414c8e15ccb8f521e8499a556d8ef20a6cab65b0789866c1ab3cd67932d6306c9e05cc9838a07349925cc7acba08aca4f530b9dca3b64175944926155a4ebd99693306e6a4adf4dbe913d173162e192ca9dcf3b9cc745cc393ca4c94060854b0b7a4602e60d1e5132247ba9aadacf088a4d52e5fc90328b243542889340b0374074a2c981ab97b637cac89a0eb9774624e515cb993ca2e5ce5c579da25e5e72e5cd637277572de7a49239214572d643e885f10b572ced0792392c3d626e088989a9e276f9478996c0b963263c3f796b6b95f50b418d8321300d72b669a95911e7a72ae85899a8a68327c44d09340b95327aca1d9482b6df6dbc4f74fd99fb228028e5c1a3239548a6b3286eb24513efe9e09a0ea55f414c9574fb79f6e3efcc5d5ca78e62218499a5ca591021ff44275ca398d2683ae50c9ed0ac6465ae4fc9eb18d64624e4ecc7336d96a263f79abc9ddb3bb4d4450a3a14665ac60d9af2b8bf301cd7953bfa77e6854e2f8c04ae2b4f54b8a5c7ba76e6a5c9ed9c7d38f5726e9db9a9727b65954e3d50adb91642b2cb6cd5932d96b466ac9ad0b2d33564cb453e19aae6b42bdcd7b927c17266bdc8d42acd359a49f05c97acd2350a85dcc8b217567c664599f0b92b31dc6475051a0a231829e8d05127a14f3e9e78c60b52f4f3c63153b7a79e4f42b0fd61f276d4efeb0f8c5eacf359e49df53cdacf24f32851d0a3277d6eae096811337553bf677e89e8add30444b745bd781066f5ac44d88913d9633ec7298ceb46b68d44fa509da13a6a5a8b1d16313d55516aa289f0a3db47b44f95c938fde5742befd7df13d963f608d98fcb52b2574d4a50cba19627d2af2d5e513d961eec3d89f4af230fdcbc85c4592827112de6dbcd13e9473637291ccb8df0d54e3757a185ee5e82b42c5592d095b6e4ce96dab81b) (q (ReplayFast.packedGroup 6 0x3dd47bb90609efb3df47bf90609f1b3b0476198a6a89b4c74d9e9cdaaa6327d432f9530a773421c4f8909193ea197c4569bccb94f729c4f75335b44a512c80c5087a10e062c99a89eaa0ef06cc0d59076a66b4cd44f396f313c95b6e43496daa713158c81c5335a10e062c99a55f7b86e13444ae876d36ce512cd0f9b512bee4e2299ac9f113d64cd4e1e908713c642444ae876d36ce6e3c02093b8a12327bc848944c9f273e4c7c692eaabbb389c71492852c42243cace5cf1a9be01043f788ad32da73c4e3992bb286a484ce2e86e70e0624ecaee851125424e42d8cc69b3631549ebc28e672a4d4cd64f89335210e73040c589eaa66b27bc4a088610ec61cc47dd93351f025134a6988b129a61e7c313994aa89b27bc3b189411f763e043988861266a1e7c3ce944d116222bcb698f60a89b27bc3b189411f763e043988861289a4b9ae60dcc113ca134cd1291e8b98327cce6097c136b22794da0d7c105ee110cda09b7f0c4e748ae60dc3713c95cfe373893f2e7d6cd64a0886136696d6639889410eda6d64e609cfd0f621edc9b18f60b1b31e443cf9080a10f421c26889e4acb304544f783db0082158c3f79c6f384a596498f94df2eee6362d46c14f351943362859381219a684a843c9f11342421c93798ad13ce1b8c2fe8621371e59fc4f98f8136c2158cb7989eb088a6f4c8f4926d306a0dd4dff9c7123f16f4e371865d0a164e04de99466b15b27944f1908713de01044f88563315a3c2c3b69c3709a62574a259b8f06aa0bdcdb398bd36be27ac22391df271257dcda8905f022a71cca1b9b31297e0cfc9c655f7a9be228c2b1804113421fc49c094570b3e5164a189c5cb6bf6894daf55999df64ca2785d8ad0ac6278c84389ef008227c44f98443386e134c1aa97c105ee6dfc4f58f0b13c649bc4f89c37315a421c4f9844313de5f0417b9b7f13d6477ca229021270250bc81d95990382535a785d1e92aee197c7859aeb29aa7322abbc9ef2f8249b44f1926f13d6477ca2280f705ee0d543b68443008255dc08b905f273e409439391230f6224dcc1b8f352bee4944a2994312d265a24e5f9b30b6ff278c4f79c3706aa134c3b685630082194cd1286ff321a5bcc8f4943136824e7c89187b1126e60dcb5893072d1272fc0e49ac0b97f0d2419f8fcd25dd6d0632989e30ac61bfca1884d3344a47a4c869c3724f23ee49099b4103925ac2bb8c76d0f721ed4da89b532e6d62b64f889a113c666bc3f198ad11465dc49399c373a465f4c2fb9cbf11a55dc6b949770b15b27c43f199af0ac6278c84389ef008249bc4f9876d386e134c7a19d232ed25f04c5e91e90bee61cce7e98ad38e65f2cc1b9b7f26066fac7dc81c9368169ce4f79a7334354216cec9a90b1b34074814942d26e970464a19c10b4e704541e683bf2cb269caa15d92b2855420e1ba9256b6c33e04db09082aaef50dcdf4892eaf830facaa355f7888662e4afb554786ea5cc2e60cf892f79616e0639092a10f421c4f989f1289652047c35617a78268527c3c95d38d9717ee2f9a0eb99f40ec8c05087a10e27c4e6789410ec6110c7c394813576606c8f487b1273d3e1e3b18f891f0e585c498949539d5733e4f8908710c21db44a09ccf30b61ebc3ce87b7366a3e04d3297370ad260fc8d64f2d9e723cb48d252e9a5d247a42859cc1105a4162b65c8ad2d95730628587e92675748e7a19d22a10f421c45689f108860bdce60894134aa1fbc3ad9547210e22b44f887312f82279c22182f7398225043f7875b2b9a0dd4b9888612169551ec8a89371f121ec4bee954710c255dab98c1152e61421e4f8908712826b9ca4a875b05ee459449b8443398263642fb87b70f3e2184d9a8f811ec1424626994d2a10f27c44a09ae7292a1d6c17b9165126e110ce60873131b217dc3d89362a5cf540c973908721224212bf6daad285d6fa6937956337d14a9e95389e509a64bcee0e905327f974962ac8f299e5227c4ad992a705ee74943ad887325e65fb4d6695d103265b32bf6c2f70dca27acbf69c533382197c86f99e335d5670637289eb13ca21cc9a299c1220a517ca3b5d259e520bdcad989f113de7494c76865f22ca4b0c4f256cdb5ce4594d75949533c74794cf188e13401749695386e5268a064cad984431e520bdc37292a7268a27c4e9295d11e0a49bcd73976f1d725b34a4a8391071e4794bbc8f91283204447d789e532fa1344e009459203a6fa48a6902d31c21cbc100942d306e6504b3d937f33ce50bae92c6e5254e4d14ad9844313e2144c93789eb01ee5fb412492f5246e58744f2903b1342749486689e70bf604448c09179274e4782ac4c9e7180a5624e6e5401b1be70a27d7d95113e13ca64f892a71e522792782cf05315d4d96d679364a8f722a4a3d564f93ea22e4e8e96252f1d3d8682999b69f6f3edca2c512d849208b4d0c819f04413ca6e0e8f28a63749bc823931ab5374074d4d912d2eed41a6cb78d76b96f308ce5b51618222045cdf55d0998d674244f557edb1da5fb2e00c8a3380156cead989f122c268944f2516193e256cc32992a7329e417c3f693fd13c956cead98f89254e70743b689f110ca414c8c289e4ab671b9495395b30ab245844fa90691f0227ac4f885131ec259fca2f9beaa41711cc95e50698ab227cc95386e50db662f4a2589f0a2c3) (ReplayFast.packedGroup 6 0x417c3939025022e0bdc4ca996d13e63b3c020835528a65ecc37386bd38ba40249625453a8a64d1438192a529aa107c1bf841123be6e64bbe95d7230a0d9c86d9035200a601c46c88d3306e5a52e95c563386e74ac4f783551e2a6f9cc1b865f13ce71cca2f88ad132a27cc22591df388a52fca6f8113347e7174a17953d39e2409cc37511f93ca158cab2911f1f3e197c4f9844b01ee50dc97b52a593ce27cc22580f7309a4a948d2893734c260dc79c942d26e93e7e4f28563115a189c7cf8fdb29ba27c4cad912320be1c9c812911f2aca2794e1b89e713c66284a2f865f132a65b4a1a95692aca27cc22598a105ee0c444f3811713c6197c8e589e306aa279c020956513e6112cc50811705ee197c4ca88ad32da03dc76797b30d7a5a4ce2e993502de5354212968d351a64ca8e5d45323964974b1a91df29c242a4a1d91a52b5a6442ab4c9ef2ad261dcd338941246a45fa7cfd56513e22794e1b89e713c66284a2f865f132a22b4cb6855b2f523e7ca1a959930ee1d6ca639aa9246a53eaaccc9f113ca447c3b695650cbe156c4f9844b01ee566445694dd13ce045ce1b89ef13c60d54ab298a128be197c2ad943528ae408417b89f32f661b9ce5494d5083e0dfc212841123be5fb48eb925d2efa221cd9895d739221734c1b83df289224dc81a9548b9531af4bd989e306aa279c020811731420bdc45689952aca27cc22580f71d9e64d4891827b04ea72a44f38117306e246c9ba87bb285a48449a95ca9ab9a4c44e5499e8ab33514c97b5235a00a258490d5ca9ad1a029ca1d9ca9246a5662cf4c9e72d7e50b4cf488d6a6a76ec49a95935af6627cc22580f7061a61348d29367242224dcd3092bf290e60dcc9a94df1f367184ca488d2a23f27c44f289e73142447c8e689f12aca2794d4e86271fb670dc4f389e33142517c45694dd33054736ab29c3713c6517ce9591cd13dd4b1e3b69aa6a22722b432f90f4b54723144619aa2aacb27acab29c3d117271348895565aaca27c2dadc99137415596ab2924513c95596ab289f0a6435bc493c556593ca27acb7989eb13ca559499057ef85ee0becb335a9d8fee6a72ab2c8ad2aca197c4ca88ad13e661fc4f189e7045a0444c959c371d9e0d540209ac1369e5a3487f97ef24260724b58556593de74acd5486270c52479cd4e95650f2a2184aa557efb86e5fbc45689e7045a04444ca86ff0c4e18a436786c323ce6d6c3b69a9d20be52943939825326e4b1c95f942d20764844798532193ca27ac99085633219447ec86911f13ce045c90998370cbe70dcbd89d1f2f66278ce959be713de4c0c0e49ac0a6434c847eb89e4a64327944f589e713de47344f589e5115a189c31491e7353a3f6ca6e9982a39b278ce1b83550cbe1bfcc339c731f723c548e681c92d6164dec9b9a8eb307197c4ca88ad32da26c44d385632e7e660acadc62732b54dfe9be937f2641652e6958d3d2e5d4ec6d9e93b09d9f2794767924513e13b3e7679bf332953b3e76789f0b3db40eccf651318ef2189c31491e722613b3eca588b90cbe2654cb689a3135a57444f592df1d9e27bc4f394d313c627942698a7312ba1d6cb26929d2c9e5c8cc4794c520be602417b945f0fde25148b7943524d2449481d8f8f2436622c99b4ecf93c6279c11a8eceba171db4acf4ecfb2963b3c4f886270c52652ce8594d32772119423489e313ca4e444f3865f1dd622e44ca82f725be479c08b804106aa1344d0f91b523be279c983817113c66734a5f9b310102590419d8312a36b25744ca88b90cbe60dcdb3963131c246d47ed51b3a3665904e57539193d657444f8594bb29618849c8516fa3ce5ea2ca5c9e313ca49bc32f89e7115a652ce399213306e2504df3930313de45bce179563359170be4f980f70cbe70d4e17516f93ce27944f194d30cbe71cc98189eb34d60724d60594bb29627c27becf7d25d66902ca5c9e70c52189c456865f13e64ee4a6989e313ca5e3c8f38421329645bc973905f1fb65f743d892490ac655da8b7c9e5277218a4313994b13d613444f980f7115a5e3c20f89e7022e26444f1916f1706301c60d93c10c52189c32f94d3277222b4d4c8c952cf2279cac0994b3a124f34d4b9a1525023d948f389eb398234d4d8089e509a25e3c21089f3172e71e4bdc8c6b083e045c4c8987f1bfa278c71c8d83309e5ea42858f8f175642c469598611ade738469e9ad11b1e4fbcbd28d212aa668047f8933aaf4b360c9e68c072cf26a5c4f3958118364f04d0a92811eca7424e6d8d8f1a5213444f98b9713d603dc635846508d20bdc70997a92f4a40ec7c7962131d24bec5d58247276a42c4a0f8d77281e362c9f993f7278668acb3783df38c14f0e6c18da1211e5b7c70f8e31278a45c4855929b278638b470d8e05213e40fc19e99a936463cf2c27c9e7022e189cc27905ea2df27bcd00894122de1cc4bfd9949222d4b9e2ad97a90b3e50c2ca5d3b90c52189c456978f083e479c32f899113ce045c4f9987f13c62794d4e905f329627bc11a984eb2971d6c92487b12ac9613e39388ad13ce0104e2e984f38c260dcbfd584f89a23f6cca4984f2fb96a4e4f3816f275a7184d30983729be6a4aa69d4d30fde27c2a69d67d13c97306954841f31414e464a188ad2425660edcb9982a5433204bf98c7ea5d73b2c76498a69eff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9417b95c908ca11cc23495fd287e72bc953862713e2546e4f39a2513421db480c91e90e4e64dc020904f37ce3eeab61d11f13ea27c42b189e32d8611ccd5a53e58dfe61e4e0e93e49f5b27ac4f198790c521bfce0e86e50ac6194cd128fc920a62194b94905f231e16dc42d8fad2a361654a30540fa81e73646c75b539b064fbc6c78d6f39b573669f09cd935a15c364f889e5266a27aa953cf6b1eda18a4d505af79282729ad33da6725e66bdad33c9f113ca447c4fa9a67254e6bdc96189e713c6517ce1b89f09fcf0bdce1b89f0b5ef4a9c88f89f535ee11cc4f29c3713e16bded33911f13ea4a9c0cf844735ee278c7f389e734ce4a9cb86987c9fcf27d4b8b9369292a49b2d7bda67223e4a9c4f289f313ea067ca1589e713e627d40cf8eb901ee0924223876d2de662e4b2e862113e649b4be594952e0a3bf2979c8a324d94a9e4f89a67223e27d4953926d114627cc97988af292a61cc31086e3088e6bdcb6998ed257a49447f3965b03824dca7f3dc3713c94a9e4f892a71fce4b0c4f252a793e24a9c7f3851334ce27cc07b86e513ce447c4fa844713ca6d542a5956527fa1fc4da9905334f2407cdd69beb24a262e4938942f38ea49f4dfb52a79fce447c4fa9a6713e603dc22392a69fcf27c44f18fe713ce62844f29a671342687c4f7804106aa228c4ae876d23be158c4439a8536a67134795944b36ce7114c5e905f25de537cafb9457334e5ddcd6390e89fcf279c88f89f534ce27947f39617180e59e44f39581192a6d7ce844fe793de25043ad89f113e603dc223856332b65204ce78fe737d65f2c909981b24a21bfca4a901f2e0a49f4a1d8efd317268fae84cc1b27827422b0bcd831ade325460389e72b02447c4fa9a6713ca585c7b2966d276e59e4d4b93db27ba5ee48b491471b1e4fbc5cb89f113e603dc7338e390eda158c4439b5f1efa34844a08731290242c4ce74f7d98d6306c6b789f11c262e0c4f18dfd088e34d46c18d291a7a3df46bb940f1b164fccbf5818b290a58047138e292b0a48f44889adb1f1a72aab00d3f72c0238c470f96df211e36846cb8d992fb620e441f9a4139595fae6c18d8b1ade27c470989f31bfa40fcbf59b7d233542c63f6941520be134cbde9099292a1e04a434f7d9706278cca5968f1efa42c2dafd11f13ea699cc5089e313ca221c2b189f12e7e1db44f38041134227cc17b84470ca61bfcd129b5f24f26e5ca189b410c4e18a482f968729525c948f490530e4e5294344939f230a7174a65912310ba51741869825067e6d3ab0bd66d2cf26a5c9408c1b2c2d62864f29c3713e16d7edaf862724f1559632d86271fc95a86e1b89e4b7ef152cdaa86e50eda5c843f887ed20be48acdf59bf724a2407c8679016a54f27942a586e50eda221c95397210fe21fb482f922b37ee71ac2ba9098a66b70f44519c4d26696fce11696b0b6bf72243149278b4cf699c4f589f11146512ce269b5f13c966567f299550c52414ad33da6713d65bcc4f252f38ca66bde37197d72d7a6bdc9365a67b4ce27ac4f889e50dfe61e431492f2b99b27c44d085130dca15647f288651f92189c3149967399a3ef4d3c9994b4cf699c4f789eb37e6250490988b1115e447c4fa96a105ee2794d508473291d699e4f189e72d4227ac3299bf334d6447c4fa89f308862794e399ac134ce27ac3299278b4cf27d40c981cd2edd6fcedf9995b93de25043ad89f10c52189c8299481394e656c3ca9a66b7e718a44f8862720a6278c4f380412d420d5408b911f13ea0bdc4f9844313d6194c4d089e50ac61bfcd1299cf2862417c8f4995b36821c9cc9b91232e4a40ecae9830d06ce0ce419f9b312d1a0f84e574ff3b94e1e6c82156a193e270dc4f251479a6a6c04a264fb193de250431486270eda414c7d89147394e22bc3c996a0b047608c7f9583ba75a60ece305cf9a17e73e480d511f93e22794922911f37e6279c88f956531422794e1b9bbb13c622e432f899525be567cd0f91312076742c313862923ce45bcd41995aa26327bc020835506ca22e418682d325de60dc795559fb142447c4f29c370ef20a6cacf913113dd447e4f8911f31425594e4189e713e603dc1f9844b04fe4c54954865f13ca70dc1b2952f2ad25bd4041942f2225447e88f89e2aad30bdc17d9426b1436284df9865f13ce55a4e8b876d1d9d6eee17b82fb37753b3ec5089910cbe5594d068ecf2ad227944f8854b1fe6623c49f89e712ba687c4f79b67117253744c886e50cbe5744289996d2c9e461ce7690e121a657ec4378173241a456c81d9aa50df6067c9ae86b325f13b3e3b698a11172197c4f8899532da268c4d695652ad26d2428986e513ce2574767959f311e5c8cb12964f23ce3baca2f934539da600c4f294350b46594c874886f1ff2470aab4c76d314222e432f899113e265b44d189ad13c6279cab2895d1d9e623cb9196252c9e537449f91e71dd673b4afd850b2ad2517c4f29435140221fc8748ff91fea470aab4dc3713c95ea6e228f14ba571bfcd8658a1b90662844f8924513c962864f887ef3141447e4f8924513c962864f889e513c65594c50911f2076020c0409d2b0ac622b44f897a90c4e3f6ca6e905f0e4e5594e1b89e73142517c32f899532da50d4ab49565386e279cc50945f0cbe50d445697a90c4e3f6ca6e995b2246) (ReplayFast.packedGroup 6 0x27bca3789e4a90327bca4089f10e622684430894123d2505485a51a3a50a738c8d154e593e22794e1b89e7223e5514be989f3134253947c382a511465ddcbeb811507b625744fa835534ce01044f28887244a221c2b189a10eb21efca7887cb2db6528a912d2ef244a1db4874522593ce0104912816b26e943f6443856313d61bfce18876d21d1539688f89e513ea11bce1b57d7aa8a3e1c4f2911f13ea5f5cd0d8383070a6e0ce1b57d793ea447c4f2846f386d699ee9293b89f0f27bc4f289f32896218444385630eb2216c3f88f86a45b48b44f7546f88de1d64df74fb193de3ec4e0658e193426384a2c946eaa8b278caa29a670ab26682aa2d11f2a8a27cc4fa83750886699c1f589e30ab22794d5a89eb01ee5c14b8b97d731da539487e83cf22755f5e2ac86e52fad44ee9288efcb4cf447c4f389e334ce551432f913b13de5cc47f289910ab21b94ab296470c526e82b98d11f13e60fac2ac83752e621db4b7689f0b4cf278caa289e7227627bc4fa911f13e60dd41f597310ab2699c32d865d13ca6e744f85a6793ea278caa289e7227627bc88f89f306ea0facb98956534ce66544f8513b93c644ec32f8fe513ca625c402880320bd44ee4f195450eb2447c4f989e526c244eaaa2c9e32a8a27d432f8fe532322014401905eaa8b6e3c4f189f110ca1b942ac851332ce279caa289ef223e512c9cc89eb2d42197c3f79b49114a608c7f2818b2f82543c4f256a1a23e55144f8944b27325a844f389eb13e2278c37289ef0a26637488f83db12ba228c4f18559223e11bc7949c4713de0a9422389f11342638cb8b86e50a263f24ab29a6713ca221c9fe87bb20a669e4891873b203e6eb48f093692eee0e0ca6f98c3065a4c7a9ccc9e30dca1564329973d2832278c43286e50ab2144ccb389a11f925594451905f124669e49cc98e1203955164f185590dca21ac4f88fc90a26659ccacc9e313e2144c43599592a8a3ef4a2c58e3a23e638cddc89f0b1c7278cc7189f50cbe3f94ab288b90c522644dd0595993c627c4cac851328f6548ab18d72b32b1638e88f89e334ce638c32f8fe512462644b189cccb1c7279cc7189e30dca194c9c489e4b1c7447c4f598e3088e04544f185590dca5fe44f2922b13c61564451911f0dca248ca3b89f0a4576fac915925130d64794a3f89ef053a0f6cad1995b13e1699e3ba877734cd568e4f789eb2b46111cdaa91f713e2406c85f85131e6e6572a3bc9e310ca3f24a3b85b728b26252d33c92d317a3f9288fd11f13ea699ce0896bd2b4e7074b7989e4ab4f5ab44f989eb255209240cf837d2b4e62e480b56bda5e67072e08dc1d34ce447c4fa9c1113e65af44f592a901ee2794a4a89430c42158cbde56bdb83a194c31086e32fae5af42b4876d1fa95ef6bde90f90eea6deae08dc1d38222792e0edc1d13e1503e6c1940eb83b7074d33911f13ea6434dfb8249033e53144f39bf7383a447c4fa89e52586517ce1b54c593e64aa4c5c95a7285d4b0e4f292c313c56fde4f2911f13ea3f9c4f2911f13ea707422389e734ce6fdca6289e533da70daa62c9f325525ab413f837d386e0d94a9798c2b3db279c45199ed022e49cacf6d9ed0cba228c939944b20bd67b6dfb89e71146699ca978365223e27d4e0e844733da228c9399c1d223e27d4223990d34ce0d940d19b5501e2408cdfb89e713ca53144f780411146158c3149053324a4e0481d8f31377a50b4a18971d35265092c92d0230c52414cbcf992520bd67b6cf6927320be4e7c8129ab2a98b5cfc4d088a30ac61d8ce338941340270fca629cfd12b6237c47f8629273e414c32e9cb5286a28029f2c7ed30b167b681099ed27016fde4f29c1d34ce447c4fa89e337ee279496189e2b7ef27cc95496ad01ee0df4dfb5b5581026c8ca6b590d93ca158ce0e89e734ce447c4fa990d36aa653c896945f27ca106c17e82ff2e5669944f79c5532794f964f29c1d13ce6d5488f89f534ce653ca2f93e50ac61bfc329943104926864c869a25088e718c4f2856334ce712c910995ab897712c88f89f536aa699ce0e89e713ca158cc86994f225a11ac0cf9a19049270ac37f86532862517cd12844711465cfc910904334a6222443e9c0722464e7cbad9b47226660ec8ae89572ca647dca9d93d6b8c727cc95496ad07e609fc07b837d38c64c3cb8689ef008264f4b6195d50106406c79f96c8a7af26a441e93d6b80f635c1868ef703ba72bce035c4b93ca70744f39b55223e27d4ca7945f0ac6712c4f75b5593ca447c4fa8fe734ce27942b19a250ca649e4b94995b0c4e40e4bd99b5513c64a9cc86911f13ea707422389e72b5e4cd44f255af93e60fcc13f80f7275a4c3cad7951ab2b748441b29042a35722bc8d55c1d93e22794e0e9c36ad8727cc0769903261d5c3688f89f513e6110cd33827f07e61d8c4a0873134ca410c3f694152422417cbde90f9292a03b4b409276b83b447c4fa9a6713d62794e0e9a252e1a66fc4f7876310c225043989ccb35755c36b869a67223e27d44f289eb344a194ce0e96c32d5a49e482f90253706656ae0ec9eb13ca27c4ca7c6ff0ca6278cca78629383a1b942b189a110ca144ca0c905329da659c7f5901cad8727c4b619c3713c96c9e88182bd364d5b0e4f389e50ac627ac37f86532e1a27cc88f89f534ce5b0ca1894330886)) (q (ReplayFast.packedGroup 6 0x27c44ca865f13e65334a4a911f28de04a43f79bc522965adc1c28383084a27ac12496bb239208ac11056bba99a27cce8d865f13e252544ca87ef2d7626b477589e30dca56d428988651f921cbccb391c31f7a3fec80e85fb246641f2e8dc9f53a36699ca3794cd223e0e0c1c291c913d6298c124812927e9746ea6689f53a3617f44f186e534ce27ac223946f033e09244f9949513e22684a2588650a2648a4c5e90cd29365dcc80c57d9910e5f62e8dc9e713ea699c4f5946f0492533488f8a630252279444397d92981699e4f99b8f28de447c4f399db025253344fa8a6313e6699c4f286ff3a36653cdf28173343a53fca37911f299a0e0c1c299db337e64f4e1e90212f3e488aa7fc88713e61db44ae9985386243a2ca7c9e5329e27c2e8ddd1b134227c2e8dc9ef13ca1bfc88f94cd13ea298c4f99a67292a746ca3789e729fe08b4a66911f13ea0e0c1c291c913de279437f99db0ca604a453189f334ce5254896977f32be408417f81a92a6a53aca7486dd0d86672cc06919d20321c944f7894138ee62fca80895b28d953a64f786ff0ca61d8c36d86292901746e443875936ba43a4e0d94593a364392a75d45929d6602ca748a9f22a24e9cd4d54ff93ca278cced89f30dca27bca7f9958a99b533484889f0a99b5334a37911f22c66dccb7989e4a99b6e3cdb95b0d93ca221cd865b73b6e6447ca37812913ce676ca6689f307d673d4916865f27a622b41ed83d10eda0a8c154987f2aba64ac372911f299a27cc1f589e727a60f6ca379baf245a2794b789ba8b257278c116986d37ca0104c9597c3264a5a34acd80f302963ba47a3555d93e627ac12480f72aba7024e3453d393ca48b44f78fd713e148b688f94cd13e60faca3789e736e604a44fa8443245a0f6c1e882a305524f4c7f389e4a45b27d4a6689f313ce6dcca37922d323e067ca15591f93ca27bc4fa991f13d651bcdb994cd13e627d4221911f2c624ee44f288870dfe676c4fa89f322ca06a42218f050eda27bc4a09cf5238227c4a4088610e62540c90e901f29a2441ac8fd91f13e148b6a6689e336e627d44f984432c6327bcb189156a99b279c4f294cd245a27acd1c89f0a99b6dcca3788872fb261f2916c9e536e6279ca3788872fb261f44f289f51fce2794db989e7223e48b492b89eb0dfe194c3b6888713ea699c4ae87bb0e761efcced94cd13ce27949168fad28226dcc88f876d28de04a44fa9a6724ae0f6c4ae90d113d66bec37f8653110e1efcb6d947328c61dec3bf9d26a1a3221cbec8203034e06a48689885366153369b49acf299a70c27d6c9f536e6447c92b876d110e699c4ae87bb0e76676c451992913e226847d697d32eee43f2916c9f513ca6dcca3789ef245a5a2cc8f89f0a45b27bc916886113e148b64f2995f0eda48b44f8595993e265647e45b73a8de447c238820b041e27d432f899136e66834c97911f28de11c44fa865f378a27c2c97c9f3325e6f5c1f580f704ea07acb0691b8b6e7447ca37847113d660c44f857218fde5c82dc3c80b370d51be88f946f0cbe6dcccd09389274620144019bb313c94e264f29389388251bccd086e336e6197c88f844b2d327284e119cd2aa8f5bbc0619ad2aa8b279c0b68233351d6bbeaa183ad35dd6f6e1289bdab34351bc88f99a127122794e1189e713de7104db9865f2a8a045407b844b07d60dd4aa394e52e0a4c84e1a8efcaa8b55142b1865f286e561c4f85545aa8a5254de689f0aa8b158caa28041223e0454e20938936e603dc22583eb28de197cdeb9c69377a49740f58eff1df6221caf2943138de4ca2cd0d46f13ca3f5c4f85c41b88251bc77599a0b88371044f29c3713e171064f889e7223e5514be9811528de22944c89b730cbe65b447388d3388240f44f2892338e65ac2db9d46f13ca6dcc9ca55b3ab664ee29cac9f113ca158c9ca946f0cbe26444f988a5247e6a74aa289e70082447c1ed89e52f4e1fbc443962f34ce7094e37895d25de6644b2c87e10eda43a29cada9d223e51bc4f9865f2a8a2794bd3962f34360e0c1c29b83386d48fea37923f13c96a764f789e528de27c491fc5632bcd57769429ce320e657729c4d38928de6dcc4f254198dfe152ca0c997d247d4e2688f89e7271227aca37865f353a279437f93951f0e53961f594e4b53b27c4d4e89ef28de1fbc43087310eda585442c85690ad6506c4a0992d394e5b1c3c996a6b53b6a744f85509aa12233a8f1d01b04ea478ad4ed46f13de27ac4f29a9d254e6a8c39889412f1e27bc4a0873128de265432f938913ca27acd4e9aa330fe5fbc9539ab50dfe57444f3911f07d655143f798292aa662fcc9699b535ae4064891902526ce4c4c82380f3363253849bf96beaf1f64b4bc755878cbe26543f795869f0f197c37f93951f0e4a9c3139b5aa9cb551cb7855d193e251bcae889eaa71327c44f989eb396251be4f8946f2712447c4fa94e513ca6fbc7f3911f13ea0dd4a5d5bef8dc611bcdf787690ede158cc5e86212685647e17b87f3323d4e264f289eb29ca1b8c3299388b0e327bc4309870a8df5394dc789f2a9cb27c488f89e729ca27d4a3783eb2a8e70dc4f25205a40a68aca0257439c4e38a4ac283b3352151be4fa89ef0eb651bc17b97430ad65202a37d4e528de27d488f83750886455a7c3c92b24f151be4f889f5223e) (q (ReplayFast.packedGroup 6 0x4bde97b89eab137626c4f658fd832e63f2e0aceb538295816b029146a40f0bcc90350ada15a3d22841c76d2106498488f89f135ea6044b9190810c5266c44f2581192ba498693089f132a2447aa38d50d28e1498688f926113de27c4d6189e4a4c327cc93083f330225994a9789f11342447ca98835500820a6cbb8844501ee5eaca1d89e5335e6f843f1856335864eb4df581170c4218a482f972923d21c9cb9b91232d3e4c541bf942f21b2565cc37994111b260dc79a9ab0b7d727cc93097713022420cb32911f2a62010414d89e528be158c9d689f1358654bcbd5943b01ee11141aa83f337d64944aa798392cca447ca98981124c20104bb889e528be158cdf586ff24a227c4cd789f301ee0d543ba87772f3e62f48119c73310160e68409839292a6f7c87a9274b07327cc1f99081126260dc79a92ef21ea0b4498a5be1a23e27c4cd798112cca54bca9897ab287627cc07b844528be268405197b129aa5384df09a3f275a60e4811966331fe448c81e901b3a326fac314905f23d2431c3939737123e2342e8cd2513a315dc64f589e50ac61bfc88f852b24c2220c4f899af21065dc49625261a23e27c44f99811210654c4b328f4324c2517c4f299af20be4a9caed876d3541576e4f789410eb624c4aed981b292a603c80f855f37d6494492e5aa1b542599488f90832a6249844f99811291a477c0c589f11e862794cd7905f21020d54b9f80a729aa5384d7297a930995cfe930911f2a62062c4f88f4313ca66bcc08966528be4a9c82f89f301ee1114dca81bf25ea49442b19beaaf533c8cbd45aa1a10627c488f8f4313ca66bc82f89f32f9654c49309aa130220104b328355254e03dc222945f068e158cdf592512e7e0df420e9d0f2c3a596c98c98a3219e68fab9fc9f121065cfc88f8f4313ca66bc82f908112b22584a9898112cca4984a2f856337d61bec4f980f724a26fa43f1918510ba2804be59aa100820d54953888d088a2684c2692752e0a556448791fb23d2407c92e51fba42660dce2291fb29be43d49599c5ca4bb0c2c13d943b24b96a8682f888d12821d6c498981b292a22c426998590f025562953d11f21063d0ccd7905f2a626044b32945f0ca64a9cd359aa138e647a4c399213306e2504df3930313de0724d60526193e2447c8418f4313d62794cd786ff0a56223482f926113ca60444f5865313e2447c8418f43335e417ce3996650dfe3ee4a98835500826b04e6481b303925b2c23990a1254e4c0c8f49d0cad97447c4f896cb13e654c4b3282f735d549864f7875b3036157c26992c4b0cf45a49f657ab93e60df4bd54f978ec6606ac08d08313ce6044a4a926cb023279c84189430c426a544f3908339061884c08911f2a6259947cb89f11e8661ccc3389e7210661cc88f89f11e8626847cb8621302217f437195312cca194c930847331e64b647d0867f0cf149864f39083390659944f98621223e3d0cc3996ff2a62062c37186532e821114c08904f22ae49841828303398e5c6cb9e907739923e848c689eeb0cf619c32e98bd1fb63e0c840984d13e603dc22298ed223e1b8c7ce8473257a494418592369f3b63b47ce586793e6279c8419c830c421b8c88f95312cca062cb7f81c12cb6279412498669ea357b41aa9b6e9f2f420c88f89eb13e23e5c7a896229f2f279c37190830c4227acc39926d115e27c44d086533022250c2fe8f97223e54c4b3292e931e63e847d490590e5e20b49a052e993ce1b8c841862113d649b44f889a1128617f47cb911f20ee4ba44f75077a106279c93688af30e61b8cb3286532e82250c2fe86211f2e604488f953106aa2684329904f399241dc83390ff20b21cbc4169340a1ff413c87f8fa1236d420eb329083223e11bca985083a23e27c48419ac313c9420e4f8911f210656ccddc89e72cca73a41589ba913de53641aa83db00823c94a9892ef070a471ca1d90d929c2565c1a682d534e556cead99531223d4bb6aab92ecab67420c1ba89f3223e56ccd82508393ca447c8419ac313e1420e4f29665223e27bc4f889a13436420cbe9979713e656cccab895d28824ef42fb8921304d420eb329ba9210663b432f8f9ca107279cb329ba90dc618844f297af30cd5e5e88f97c12a616ea6b32911f375211bca985ba9a23e27ac4f89ba913ca5e5c8419ac313dd420e4f29bb913ce447c84195b329996ea688f89eb13e25e5c4f2888d375274948b05ba9a23e27ac4f8979713ca2234cd786ff0a562684329966513e66ea4be997c113de25043ad941927724b047cd910113d6279437f8653223e17ecd7c9a8711b5440688095130b7e6c64d6789bb1356411cb6b91230f864004892921b25c95e5e4fa89b72f2d6ea64f289eb13ce1b8c3109ba89f373e6ca96551393de27ac4f2852b111a544c90c91012a5b54b4a8a5d25ba4a421a87ac9e511066fa48b0961d321e4bd2d77daef074e550a773c5630dfe52d2818d28539c640c4b774eedadfa547480c588193d627cc222954f009e746cc408eed1dce4c92e8dc9f3285e5eac80b54cd91064582b32c9e50ac6447c83c89f0a9df537ca7792f0a2c327942b1905aa75b0fcc02693ad2a9e49448b05923809e553ab8dc6e50a263d447a1905f26865c6cc919664aab355643e191233099447e88f94cd3a360dd44fa865f292a43d44f85d1bba36) (ReplayFast.packedGroup 6 0x11ccacb8c07172e428cd4b822d022256044f28c97359e105c221844738fa3d94b34997f15622174431847308e227ac96e88a328965374871916b2e8a6274a9d97a31f16682ad7ac9eb110614acd7a95ff208565fe4f5928d18d2384469091b1114636b471c90a326f21f8c60d9af3342a5c446949c9939c26d4cbb393f72e9e42accb593c51c62639cbc2940f12ba44accc2997f17067194a005c67a6d2420c4f6954f08e22574e335369a10627b4ae1954f08e627c49b487ef13ca709cc2589ef26f221944f3804113e6110c116916b234e4c94b469beb07c64aaa9b4c9f30886420c4f6954f13e2570c4f2936925525ab41f991ed24ee09fc4f59a2526e227c44d0908313da553c239846708d6570c4f3822d02222794b9488610e622504e169379345a50543f68f6b0ac23ed4cad95cf1dee577ce5796bf32824c229b8c9ef382a430c9b88f552046219c558886522d6570c4f380413991408e4f69c15218609fc221847326f21f8c81197b532514da64f98443210627b4aa7847313e2570c4f3822d13ca221c82185610a9a5ed48d39a4f13de01049b48867264a5a34df583e325554da669a9083192e565cae18c0713ce2e5c8519a9713da553c23989f113ca221c82197b5234e0924e3e8f6508e21584d278d21318e27bc020855d23d237f4e3d93f924a20444a79854d13e6110c6d6846708d608b4ac09c2d26f263243f18c1b35e66854b88943b36a65d9ce689b6537e5408e4f3804113da11cc233846b045a0444a7991a702964c1c44383df20865464b71854d06c64c8c7a28316b7d7279c020822d0222691cb4496e902a6052cb8252abab86279c84189ed2a9e11cc4f289f1110e410c2b0855d23d25ed48d389f3088608b408895cd03927144955971cb9a31f8c6c189eb0caa37f470989f31c7224c4a0a8fc7100e6c646b78d99228e54dcbc298e727f65d3c855996b278a38c4d699cd12ddd693ed5e873112825052862d6ad2189553e3b6954e9d7f3afc4f38111349e052cd0b554f93e2420c4f689e5110e553c05497b520856cde2689b3721d1553eae189e7210627b408891269e934fb4ba897671c0a4fec70d8e331e916f3ec819bce9e97221c2a68f4aab871db484189ed2b86067cc4389f12a9e2794df5847312ba221cc009043117a408adf5d0832b8627b40cf82492a9e5be44a19beaab87553c4f589f113ca228c2fe89a112865634d1292532b865e7c4ae8938b02b220cc0a535d8dfa4d72e0bc9bd382d408e45d95c4b2130fdcc8452dd8e0e222496e583993d6518411597a2aa9f553c4f89839210627b43f7916b0eda408aaa7d54f13d5408e84189ed049260e44a188ad2bb24e12b4dd6132eae5a6aaa7c9f113ca68943b69839132a420c4f685fd128622b4aa784712b1a54aaaa7d08313da27c4c1c87ef22d6553cb1c5839a10660e44f6824913e2408c3f982ff05fa45acb2e9384a0471db44f288872106553c4f989ed13e2110c811949526d211cc821855d3179408e3b689e5110e420caa79839310e27b412489f10bfa26844a19bc32bb21894b7c84732b1a5d92c1cd83913ca0bdc4f887f3110e504c3b6908313da17f44d08943204611c4ac69764a047420c4f6916b2a9e58e2c1cd08313d627c44f29a252a9e27cc22189ed307252549b48473317b22c445795c5373960e64f589f113ca6894aa789f30886420c4f685fd1342250cc1c84712b1a494c9095839a10627b475c8f05239258e2c84c24f321167e63f199f8aa9f420c0c989ecb56358f4aeb5073a0e64072acbcb97391548e691c9678ad3f38e49e250e38eda438ab94c47311063c9a923d96b1c62491aaffc9eb2f6a5714bd1860d2bfd696e4f6847334b56fae094812b22655e368f2978caecb410c2ae9764a75b1bf43838a00a8271584a09558d915e5632b32d2472cc973fed079cff39656f866fe957aaccb4f2cb325551aaa24072e6cd23d01965bbac08d8e723626042bb2d2531fa972962ae9ca4b0375254de15b6fb6de606ac87c9f301ee111493a9705321d54a6d808d2936a634f4bb3968f27ee503ca945c178e922204e0b53e1a7c25d94e6c543bb68a7384bb2d27f2ec95dc6bcf952ab0234fdcc085239a472624aa98d96b21553d26ba78f48accb65ac85959eba7de362cbb393d133d53dfe6c58f7f1e9942b68519239215966c6bb3953733d74fdcbc299eaaa4f4faca9b97672a4d6046ba78e311e933d248595529ae9e5e14a9490b2a4c338c48558f49a78a65aaa94d52932d544f67029170a7f334d49f39b3d2cd160b69d98da33059427e6d0909ea80f501c71757bbaf764fe285ed7bb1c415b7eb6f93f8a2e35b7c71053d19b22369a9f7cd8f27dd4f666c78da6a76f4edc9ec53d5a7aa4f629edd3b727b54a6e9ea93daa7ff39949ff57959cca5e52ba7ce6727fd4f2e73393cab2d7399cbca5291a5224144b368c23278265ac62e92811eca631c98e8d8f1b4a5e14b6f8e1f18e662946948d3d2d1e35dc6c58da12e9e381470d8e33248e4a6c9e893db27be59a48b493eb2ece4fec8b890bd227a3a428f1d1e313e561164c789f0a31f463cc225933b59e64cad27ceb7349d3c1678289f4b55b3ad4d56579daf3a27d2b74d6e913cd6f5e50f9bd6b7b71124ded55a7ab4e27a2999d33313dd6cd63b19b34b6336c644f558b7b16e27b27b8cf7113d9)))) (q (q (ReplayFast.packedGroup 6 0x69faa2acd8b1f1a3d32e5dc6eb0c425cf2d5fcc55357d6b8ed7189ecb57f6afce5d50f7a79e4f6ae5ccb813972278abe6d7cd13e172f662a957f2fb65f34e5e5b15a2865cacd8a89f0af9b4a84be696b2aae31f8cb9d581193e63844c08586998aa61a4d0798652ae2590cd6950bbab224ebab24d0533479513669a8f65318e513498e98a525425922e5ddb6d397642ea835d94b1aed661ecc389eeb76b1fbcdda513f93de1cc44a8913ea17b381c85e53b19a6a4ec48355083adbe4fec8d88e12a7535d44dc5957f275240faaa7c9f12a9e27d43f7954f13ea22b484189ed21ee08b4088945522d6582a976c88d25d943de87b94952a9e27c4c23908313da27c4aa789f513ce1fbcbe389eb0492264487b949525a6250c2fe958d2bb25254c7686652df20f24a95543bb60250ea87bc9e72a9e27d487b90e70fde27c2873d54f13ea264445689430bfa235cdd390e70cca198cc4c88dd38ee1894b1689f0a1cf27d4ac790e71fc2201446e88e524a643c4e3b50f7aa9e27d487b87ef13e1599e9299212a1ef27ccaa789f51322279c456894321ee420c4f6989928aa599cd6798ed0cca198c4f5824901ee4bd4b0e979f2b9a5c14c515a49915a6f0a87bc9e72a9e27d484189ed025227c44ca85fd12861fbcac689f5115a43dcd249770b78327d43fd88b937815f46ae297d0ab875e54855554f8eda553c4f8908313da570c4f3822d02222794acb89ef335a09240cf988728be43b405280a110c24de4a1789f312821cc4bcc9415387d66b6acb89ef2a9e52544f8908313da570c4f3822d0222279443099ad1342250439895032f3240f42fb9a012ff651c4d169303329240a498483bb285a5554d2d91111f0a632ad2dc9ed13e60dfc1be82752392469c0a9814b261d5556ae189e7205250b44f5908313da08b408889e508e602a4aaa9a5b2f46054c0a598ed29ce27cc13a930eab2f27c484189ed2b86279c116811113ca565c124945f21da5ed44439042ab2f420cae189e713da0444aa7949513e2565c6038b9721466a5c116958113ca325c4f58c6938f671f47b29369349e11c42358467083e3ed4d7a943d02d605ccb729a1d3522360c8d88e391b5a26846fe9495110e2574c46904324926fcc2a68d21183640f45c1966921926f54d9d93b51a5270a4e4c9ce1281e4facbc293f32dbe5d3c855996b278a38c48b891831c0950f64f38041260e0f8cc464fb5aa9e693c20d8415210627b4233846b1f6a70549b489f11342570c4f381110082525411689e513e65ab41be83f304fe50bc8e4943d29e6469cd0a817102de50b4e57814b37464c5cae7986f07564adc8219a0124f65b8c1b1854d26326c9c8e85a15a106325cacb95c3180e279c5cb90a338f66a5ce3e8f6513e20104aa79495134227b4088822d326e1cc469096692b02693c238930718366bccd0a97111a527264e70846b08ce3ed4b5689f306fa4724a7983df34561c9cc8d930913ca27acbd19c15285e50f47098e39083e4da46d68dfd110e410cae28f8b1f8e3c1c6b79b190fc6736cd698d8336a666c2d27d36913ca27c44439a4f2f6a410ad27d5c313ce420c4f68111224d3ed69b489f113d6420cae189e713da0444020954f292a08b44f288871f6a11c42358467082a106c82194dd0a9a5ed4d2792dd12ba512cd7a90e3311a3e2cc1b893f348e4854c1c903b25fa448cdec95d5395d693e69a9083192e565cae18c0713ce2e5c8519a9738fa3d944f88fb526d227944f68111110e410c2b09a4f1a42631c11689eb2f6a5e8c8d394f30a9a2e0c2388e392a9e107c20a846708d671ec9fc89a11bfa0104a4a958113e6384ce49816b02de054c0a58c1b35e66854b88943b1a5234f4d0193e12dde5a3476e942d07c609d4987986f38ba235c39399eab92734d444390430ac2693c69098c72f6a15346d689a11bfa279c0209495180e428c9839309326e0f8c39395c518366bccd0a971128763c1c3f19c9339a167ae2fb95c4addf36b4433835d26f235bcb7787e31aee360ccf55a0398d227acd01994a9dbb4c6476e5c93b6a65d9a783c88720865ed42a6937910ce07249924fb5aa9e3ed4ae189e71e0e05cc0b589e5210627b44438c972b2e301c5cb90a3352e71f47b29c7b27f234d49b48dad1bfa27acaa7949513e256048d89c9312ba6874b249a251a42631cda29c2d014a0284bda91c7285e6cdc71c8e11330a407460d9af3342a5c44e0b9528b85b570c4f3908313da04448934fb593e60dfcae189e7210627b4088954f13e60df48e49126b82f1f8ce0b5a25a896221c4d09a2510c269542fb8fb49e0f420cae189e713da0444020954f292a08b4df2930726120f8c783988d2106570c4f389ed0222553c4f9837d2392449a9b4d0832be5553e3b6954ea36705bc0b5817102da46ca93dc9ef0082586c93d99df07be5b8aaa7d08313da553c239847113e227949b49c2d210627b4aa789f108e6570c4f3822d02222794e33824921da5ed44439042b85b27bc43089410e6270fc9bc9799282b3e14a0a5c67aa9e4da4ae189e7008227c4e3388671562219484189ed08e2228cae189e7045a0444c46916b37e607249925c67a10627b4aa795c313ce719c4f889e526d211c445189eb385a724ccbf8111311a6d94df95af593d626f4d7a597f9a4248bcae189e7210627b423889f11bfa) (q (ReplayFast.packedGroup 6 0x5322e34c9e313ca27d492289f0a87734d4a1d57758c4a5dd2cebc9e913e6112c07b99d738d142364de908c9f7f27a460d8fbeb24727a44f999233a3561e6b7d98791ee65bec2ac98791eda7232778cef131da27bc4f1886b372227d40c5819313d627b42ac89f10e624ccc4a087632902489ce53972720a63d843e6879b35be6aec28491bca6676e444fa89e31de2064c4f6933313e227bc398886b1282552c9139684a667278c4f88ef1372227d40c989ed26c211bc17b818b13d663b44f9944b13de1d6443593330e6215644a0954b291e70344ae98db244e189c3f89a3d1ec21e4c9c752afb5024fec95793c4b72327c47789b9113e227bc7eb89e4b72327b40c98185306227aa9e2d74f278a54c2957dbe11c653efeac08fbea5ab27d496a92dab2cb22b4cb24ef193c63bc42ac92af13ea27bc4f295e713e14c36075930cb3df27d44d988a5131e1f9ccf74ef193c63bc44f389ef10d612fcdc889f0a5ab2aec96a4ef1a55e3bc44fa89ef13c62794b9789f09de34abc4f4989b13d660c44f85b298a9a2792d3eda7d13c94c564f9827f07e64c52c83c249320d52064589cfcb1f31d6cc7c52af93de1d8c4f192af13e21cc44a09227290161e682f9878a55f278c4f892af13de278c4f888732a9625043989b290eb63bc4239846f13da687c4f98443318a73f4924879b0ab23d82957c9ef10e61d6c89589e4ad0b1d6cd139685255e1e6c31391acb18b27bc4f888730e62525445698c526e614248f287f123794986ba78dfd31ce49827d8c6290ece24c2986c0e526193bc64f789e31de23ec4b479899128211144f8873110e61d6c82587cb0f921f3417b94b7291e430485a850f0fde48049b0883b13ca24dc2a59b5712c25f52c4cc9ef12825a3c7d88ef113c627ac4f8873110e61d6c17b8443291e2794c4c90c123ca263c8f75d2bba562792b47cfb11de25a3c4f789e313e6250445189e9343e1d6c08a82f713e21cc44399b11088e52dcc5490c1216a143c3f7938724020eec7de89e50a965d22d88c9ef0eb6278c4f888732a0a1cc47d882f713e6257477888a3128227acd8889e5313265d48609acf36954bfe08a83bb25fd5fcebf99578a11b27cc481908cb62327c44f988a50fde6c427d8c9ef13c63bc47d8855912821d8cbfc948f30864594e7e89312dd627c2c21c559308627c27d8cef113e63ec44f84ef1ad1e27b477892a339025a3c8939b2532e5449e4f189ef13e221cc398968f358a494489397b713da08a4e4092a3128227cc45189e90eb64cccb1489eb32fa69b4a869acf23ca5dbac62c9ef10e622bc4589019318a70eacbed97d330d69b64f9895d368665d2951c8ad13de25044f1886b0ec627bc4f887310fde263c85a5c8193c627bce4092a313e22504398844313ca69b4a4a99f92a1a47948b69aeab3f35a3c4f699f9022227a2cfccdad192e2e049e68c55279e278c4f787632d1e21ace4092a313e253e460396792aea3d9468f8d6f172e2794b1b918b39b61534cfc8d832a0a46bca9b9785088669b46948dfd21ee4fa4b34916912821cc491390f11c726b1492894fd1c26549cc738e271c5258847a489112052362c6bb8f4b214953f6a4a94fd23ca6bacb95888710a953f64f889ef0ec66954d0094fd11c23f0c49a5a6d93de25044f88731244e1d8c4359a4539d642d4d369478a54772048788e3913de1d8c4f18dad17024f3462a90f71a3e325c9f4968f13da4f3c778912713ca2e5cbdb963725464a047b2966913e235bca7c99f922d2301c8c58d2936a67264ba392a134ea637cbb5940f2f0a41146fe9810ae8f325c5c093cd18aa4f3cb4789ed13de27cc77892a325023d9468f8d6f172e278c4f296370ec627c4a7c918b39b6449cbdb99f91b0643dc9f4966922d221aca8291b11c2272048788e391b5a46bc6fe9526a547278c4f29637172e2e0462e90ad13d1720687889ef12825a3c4569c8131e2449cd2189f0a1e327bc3b189e32d1e426cbdb90f125465d1c8b252a3ad1e27b408f89ef0ec6278c4358941045227cc45192a3120627c4a7c97993402480cd8392b134894a8e4f988a32362384487889e32d1e2794b1b909b2f6e49649288b9713da047c4f7876310d636b44a08b81279a315487b8d1f192e4fa411493cf2546360c4f88d6f1bfa53e43989505180e489c8d796792aea462c7b28d2939b659a4e4c9ce127de54dcbb3978527ee639c71896652b263814ba88d8b1aee695c1dd979b203a40a4cbe90a4a56340f41dd92b0b4af27bc3b189f12a0a1cc44518941348a53f4d2a9a5722fe3f047e79c7126ca73aabcdc9ef0ec621acbcd90711fd240f4d8392b0a547279443592a334dd43c64f1968f21365edc4f7984313e15a3e4f789e713c612fc4f888733721564e4f98e112362564ad78cec113d63b24a428a2f333540e62a59038b9732e045cb9cb9396542964f5918918d63154852961f35e25a3a7f0c9ed2ef26222dedc3ed37b546fe8df89ecac5b604c80b5c778cee200496d5cff98aa27ac635918939fe637ada1c9ed02226b8c8939251368562662a59898b4fb16dcd3e58998dfe65f2873c6750c4e4d0ac23c9eb08965212b0ec9eb01ee0924222961cac1708a40889308b3af112c0c2824901ee07c4ceb55a182220a6c02780ad2b4156463359278ae5f1534c21568f98aa5a3cb9792eb2b22) (ReplayFast.packedGroup 6 0x686ae94dd29367a65badefd6bf261d5eae4f589e90492067c4f983f32f566f7cb2e8efcab43278c4f99c69259a27ac4f495a12846493488f89ed033e641cd75876d13ca221c2a6904313e16bae4f6847335d549364f189e50a9a220c9265aeb833e6bac182830306866222d75c19f03826baaa11c9e313ca49144f855a1ab42508cc5c94232c3627b4e349b7913e64b344f589e901ee111477883f32f56524c13f96ad262a5e8478294c9067a44dc0279bab1e36464aa11c9e32c3627b4ca889f0b16f27b431098b6ac375684e3492cd2c3671a4dbc847313c6279495a89f0ac37569cc5c5b79ab4227a4e3489f3259a27ac22280f724b6062c7789b7913c627942a6888324996de675c98b907e609fcdbc96ad2f423c14d7599e129920a6c1b284392c36508a926c76d2e3e27c2ad0c9e313ca49144f857798e065652e73dce702525642d68c8872e1172ee9e38e2d22be42aad0dd15f278e42aacccc54d27926662dfcc12b3786279ad56d57b280d4b364f892cd13c649144f25b9fb73e27b2923d57b248d4b364f489f1259a3bc4d569bf913e671a41ba9a1b13da064ce5d5155a91a4552e5dc9e313ca15344f988871e194b364f189f113ca4b343f193fca59b4b344f389f113d23c14d5689f338d2278c4f2854d39766fe4b5697a11de26b44a4a837d2ef2250c0c993fd24261fc43f69840a59b278c4f8886513ca1534966876d32ed4b364f489e313e221944f2854d32524b344f99c691de26fe4bd09ad106fa6ab4ad0924d05365ab4bbc9b771eba110cc84834f2b923d5cc038111292a0d9413f83f313ca278ccc99a6932725464cff998907be44dc81952cd93c669644f859398dfe64e2a98d7672f0a54c2a21c9e91836510adf0da8127f65d3c855996b37c25a7a782c9e513c615344f888653251510eac09442b55b71a4d56847313ca278c2a689f110ca64a2bd0dc6913ca278c44397a0a12b362c84a93d11d863b1cbc2923d2a63639cb6f93cb27de54c284acd8b27a25e14c7393fb2e9e42accb593ef2d3e561484a957ab55b278cd2c89f0b5a327cc1f9836504fe110c93b8f11226f0fcc14d95c9370a44dadfcc9f113e671a4dfc837513ca278cd6889f326c26fe2d68c8870a9a2194d6888552e56110c8ab5ad193c671a42389a58a48f38b4923599393da11cc08881930452664cd735241a7de65aa84ed09d275634ac9205591ab2227b291cd3cd247227a2e5bc9e9391672dab4fce332d3d4f2e71893caa7df38c4b4f54099c0a5022e4ccd2b3931457e71c915eae9f38e4ba753ff9c724ffa9e3ce39278d6d16da293eeb2d365a49f75169a2d24fba9f6d96927d965becb79ad0a0df41bc4f157ed86fe5fb2d58c34f35614bfe97f89e6a31f589c8c7508da11a27cac83d90713d572eee5d89ecac17582c4f35c77b8ee27d2c0dc37530356056c0a89e49dcf3b9c4f65cb3b96627a275bceb7355964eec9d8ef0a1cf439c4f658b9b7f227ace34818b13d227944f989e313e262e4dfc89eb38d2062c4f9844513d20bdc78292cd1b062e045cb89e313ca58dc8568c1b27764efcdfc93cd352e4a04e4f93db27f227ac8c48c6b18e627a462a9cb930ca50ec6b7914727de27c469a9b0138d2062c4f980f7088a521471c962931364ebcbae8c06a75f27cc6fe958123122e045cb89e313ca58dc85693bb277e31cce5c98651a6a71a470993af1a56652ca0793f3291a56048c4818b2fce6bb49d857e79b0635bc6bb8d8b13e25f9c81f92af31ce427c9fd8d971b324f1441f9ad4a59b279cbae89f09e0b27b412484731e0962e6e1b854d110e1db44f68fe30492641c75c9b15317206dcb2e92cc9e0b3c14c5c8eb91fc15d764f29c6905ee278cbae86eb2f9e1884d5b9c871f561db44329184aebb523c9365629831670dc2a688870eda27b47f182292c516bb664a84731d726bb2dfcdbf913c6279492289f0a89f279ca2783df34554fe69ee93f8a3173d94b8a93f8b7f36fe4e3481932316278c4f8886537f21db44f289e938d227ccbae98791e825dd2baec9e313e671a44f489e50a9a221cdfc89f12316110c88f876d1fc65d748219aeb34be07149bb4f418eda27942a68f41110e3f8c0889b2535cd462e62a9c6913ca278c2a688870eda6fe44f88fe31ade69f45c093cd172e58dc8569a9718364eec9df928113d238e469a93db1c2627cc778975d27fa5c7c8219aeb0fe21fb46c18437087237f42219973291e3ae47829a5f2a5661044f38c072316663cc8d92132b020444d769c6112826afc1108c6933a667ecb378d2127ba4fe48a38245049e4ebca9b943b27de5d84ca593f333524fdcbf392609fc711cc8215bf993c627c4d2cc9e513da1bfc443854d27fa1fc43f6905f34b25cf47b584d337f26162e96c9ed397674b49365775adf627c43f1886513ce1bd428989a12eea250c7f197e523d25b64cb190192b7e5542a7ad4f513c53f8e4f889a11fc5686e1ba9a1aafc327c44f188650fc61564cb397e0a26b44d4cf95a278eda250c2398471344e70cc92987ed115e5c24b9b87ad126d70ce3b69a271faa12cc3b69a27128624cc9098fd51162155ce1987b7347547fe0e381c32e3967466168c2f33a247fadbac9f51312269496b5417a82e6dd2bbac9e70dea5dd2cbdc76932f5599e4a19666a9eb12cca7a50ada15a27a2a64c27f06ca))) (q (ReplayFast.packedGroup 6 0x438c4f4984913da04a4b1b888113e21f8c4f188652a7e5684a7a925911466b14928824933ea27aaa7ad8492c6e27c44f185130fc621948e188311102438ca9f95a113ce1bd4a7a996728b24354b7d89e921c627b40c995a1331609240dc88a331555bee4f596fb28d64232c55d6372b421d24846895d31556126b1b89f132a2278a9aac9e30a9a2792c55d8ab26aa6122c7dd8fb21c65f844f684711de258dc4f496d924ae426c1c18385214e27c2b6cc9e33652279c4f889a113c6144c37a963710ca1f8ccb396d923655f864f186e513e258dc28995a113425f84ce189e5335e65e2d2cd637256a278ac7dd63737825682b02d60531f64c72d6ed86735ba5d9cbc293f731ce5d3c9f7996b21553dfeac58d831efd6bf6d7e9b08aa9f553c4f451af9daa0b6acd5da07248666ac7a653d993de40ac85f99df25de537cc1b950cac535e54b14969ea0e722d4af45afdb5fa366294cd68d25315676ace90729eff3dfc7bb93d8b97741042be906eb4671d64d194f5f8fc63d7ab37cd831b5a2eac5d49743019a17249fb966f397542ee3b69becb2d336b49f3960522d254dccb45cbbaa6e72eaa2acdad30ce6b74cb4d76732d14f666c18d6f13e254dc9ec94552cdd41a67a6906925d642eaa98cd6f39b63dfc8b495309eff35bce6d958b1ade27c4a9b93d91efe46bae59daf33a0d4216440875910c24f463f188589fdb512cdce5bb793de27c43f79bb7233a3fb2df6d7b537da2792e82dadd3a0a4f42ac4cb97180a6bccac49084b4671fbcd195085972e2794d07908539656e76ae29b9cb63b35bcd8e89f0ac6f278c4f289f12c6e49144fa54f593c62194a7a56299bfa55ead95cd6f20d6362cd95563793e2438cb1b84712c5269644f15629ab42438cb1b847113da6e3cb1b89e913ce278c87189eb08de58a44f25637ac6e27c2d10c9ed3442417c93c5637ac6e064c0c589eb34b2278a92cc95d2b415926b139649203158deb1b925913c627942a6888734fa27c4ad088a31286278c2a690e310ca60cc8a28f9906ea6912b1bd25913d258dcad089e525ba438c1ba949513ce278c2a688870eda2574cc298ef135227c4432944b36161db44f288870a9a6884da69ae920be672449c90191f0224ec49f8f08b6176c2c429563793d2279c92c963713c627c443295a112ba2794443854d11463c34c779acf39d66632c77da7d13ca63bccba86ff368558de4f289e3248a27c292cc9f124b227b4ad09b8f13c627944f589e921c63bc44f3963724ae58a487189e7022a3bc41ed99f72f2158dead091b11bfa360c5c089e313ca58dc5cb90ad279a496464a9c9b352e59547b289eb231231ac4f689e9223e3154a8b98a52f72438cbec8d6f180e63344f3958134fe7264e9491690a9a111c7789ce5391e54dc9f9906b1b166c24b6f944b1a6a5c5c9fe9c3712ba4594cf087f133ee71b470897331a42639ccd493cb207e42cc84f9246afb349144f1525993e227a44f5844721c6279492c89e713c61534bec9bfd332e278c432854d30665684e00876d23ca5dbcd8a57d993c621944f2854d3066568487189eb37fa665c4c79c00a4b3092492c97d930f946cee0095a0b63b54dc9ec9cbd36395e468718ef139ca279c1b282f713d65e44223818b236668440419a2326e93e664ae99851f31723e4f597db2cde666c8dc84d10b6e723ca6b5bf982226fe2e83dd213a0e728aaf0cc952bc2728ee5199f0b52b63c4e24520993ca152cda658f5a5d63e34c7a50e3a1c627c44f289e30fc64ff2871d0e3241260c44f8571383265c4a871c9e313ca4824871854d110e69f44f889432b426a544f188a30a9a5f3c4ae8865289660cce0794590a124d2490150e393ce48244f190e334b227c2871d5a11146438cc46893f13c648244f2854d110e69f43b694dd2ff24b744ae89e9032627c492293fd28963f8c82187f130826d4419f9ae333266d0c928938f32ea448cd6789a9061a56dce675c7793ea228c4d99c7712ba747449b96252bf644bcbce88cd2d5148264f895a1241227d4c98989b0cea19dca259346b13727a44f587ef13c62194ad088a337ba512c87189e71f16626c83f520993e248244f188652b42228c3b69c4d3a3a414c8c289e4a41348244f395a111466f72904c9eb13d2278cc4d89f12c522792d95cd6f36555cce4f5973324124bac7c6944936595eeebdd974f215637f492057f7a2f65e14bfb5c69b1f234829d4cc6b13d646249db54f58aae53d2e94cd35340e74a2bfbd75128135b7c89e9408b2d34fdce5dd78531ce5026ba793ef32d642aa85ed0bd1bfa46c484193ef281272ea921d24320d1638645198e0a48344f492053eda7da61d4cb45afd9a6a35bc4f89b0935fa365cabf97f7207d570ec7396df2b856caed958f7b275141ae69a906aab874ffc9f795c2b65735bc4f8975136564ea669a93a8afc750bcd7355a193e656844f897e313ca71a44f69361386d71a64f189e52b4271a44f889f306ea4b344f5819f2fc611c486e87f3219621942a69960a19727cce3492cd13d656841ba819f21965f8ee3492cd13d6062cbf189e72b4227cc1ba89e513c6458cdcf89e924a26f5cc745163ab4271a496689f306ea458abf1c9f138d21fbcad0962f13e60dd44f28ef113c60f6c43297e32e0627a2d0dce1313e655ecd0d8e2d240a501ad0dd3fb2d3e) (q (ReplayFast.packedGroup 6 0x5ed4b30962f2c7227a2b30c9f1136a25c4ad0954f13ca59844b9967513da221c42797b52ada27a40c99639081e60044ac937912da26c44d3886321b66f0ca958943294a1c9cbee958d2a1a1e543d886310c5a4174317959d26725fcc9ae55e993e26f0ca9589430c6657a2ab6c9732ada2794443884f2f6a5c245c189b52b425b44aa7967513da064c9bc9411192e36b462a8d2113de34d44b889b71b06384c4d889a713ce301c0209679303227c46b79aa710c64e744f48c1b2c725604cff91a702224f04233846b1bfa2e5cc5394dd04920914e83944f31a24a2463493ab305e4a44d959aacb40368044f85cd5b1e26452e7dd8f11261435e0549becada326d44b995a113d25b444f28fd713e15b46af989e52da24de2d14c1932c5e58e44f88fd713c955b64da89f32ada0fcc4f4556d936a55b44b99a290ef2435c9088a5739f67354b39970913ca5ed42b1953f13da279cad089f300820a64a1c915513d154fe4f7886113e1435ed6789b513e626dc13f95a12a9e55b4d1490d713ce08d44b9953f00764c4c3bc80771dde2794c4b877905366b42c4bc9ef312e50441999378a6274c4c4f38ed32d065ed41a48759109e221c4f25683ab4200ec11a9683312e2792989c9ef22065ab44f4553fb4521de44da95a12ada279c11a953f13e626dc13f896d12e225ccd679313083e0dfc1be89f12b7227bcdc19103008201dc77789e526f23b5cdc65313a0365684aa7823513e609fc98991e30762109c17f8413301627bc88196ad13d15a0e3bc941106664de44f25897b12e4c92d68d37928226b4499250d7ab42279c11a89f321ae0394b418411084a46a4a178ed11e323b34984580bb0163b4c85c5a29aada54fc4da89f3136e09fc4b88973359e68a4b3e8edf2f0264044da89f32ada279cd6789732a7e68a4b3e8edf2b42553c11a827f2d065a44b5f89e8b203406cadc9313076261dc4f855b9aa7e406c4da89f304fe25b44b984232b720c8cc80578193ce56844f7804113e666fc13f916b13d25ab4cff902f2f02430c85f89e52eaa6244cef4edf93e6279c13f8ec31d8a3b7c77191af2b4245ac11a8ed3264e625c4f251af93de40bc4f4539dac5e4e72771cee3235d59f690883652cfa6a244f8567d936a5684ab6967d1d8627941b29a292a7e25b44b889ef217e27bc4f3803b312227a4b1f92ef38a2537c1f198a8acfb27941b29211136a5684aa79a29032627ccab689e72a7e09fc4b99acf2cfa5a4479c89ef008262443b6916b2e325c24a1c4f39a4226a244f8571993de42fcad080412036645c97897191e7249dab78cf3925e15a460c995a1046a27cc86b9683083e5a42b3ec9e506ca25ccb3e5a2993da68a41b289e52de25642d14c9b513e626dc13f9a291dbe3b14761956d2a7e25b44b8897315366b3c4f4804d205e0b6c4f78ee31da61db44f695a113ce08d4d579411230a2792d57d5a126520304d5796a2b45327a44f689b52b42553cab689e7046a54fc4f989b704fe25b44b99acf13ca5644b5f902105fe417cadc968320365d541918f3b320268a4b5556838332568403b90d708225a0ab5fca9b2ada279cd6789b52b42279437f8563286608d44f9827f2d7e435cb618035285d5afed6789b5136e54fc4f289f304fe406cb5f8423285e56e40279560ad7f3f9c8f1556daada27b4e41956d13da27a4ddc89f0aadb26d44f9956d07e627a2ab6d56d084626d44f9894305fe0bf4a9f827f12da25c44b995a1359e4c4cb5f89ef13d25ab4c9e56bf93e22184b5f4f179e2e3c72ab6d56d20995afe39899d52d7d55b64da962f2b42064cab6822b12e670668b59c18a09b41344b8876d378541364f889b512e655b482689e92d5a1874aaf95a10456064c94b9a4322fa103c54895a12a9e08ac4f2984b13de440c8109acb24a640f48395297936a27cc4f483f3136e5ab4ad0822b2a7e09fc4b99acf13ca612cccc89ef252e107c233846b212e469478890bf22d643b4a79815705b66274c488363204a4adcc9e80771db54a5ead0822b032645ac8be5277883e49dad21c0a13486440c4f7556d92e249b44f89bb913d1557e4da95a12a7e25b44b8897306ca02a4cdf847313de2544aaf956d069a1884a089297273668dc4f899d510265afce0f555f936a5684af989e8ad7f5afc46c5aaf93ce5fbc1b289f304fe568405480a3014e53544f69a6b31e227a4b5683f3234a6abcaaf92651e22537cb408edf326d54fe4da89f3136e09fc4b995a1359e553c03c953f2f5a26d4ad097b3045672844f2553f93ce08d4dc282f705fa109c17f84132a7e5a94ba5974d2eb2405ce7b8035264e5ed4c7d5b85846a01e413f8ef7370a4df44f298fb0a9a5ed4bab9763252963ee908876d109d5eb64da95a12a9e01e44f989b704fe25cc54d9acf2f5a26d4ad097b531f60bf44f2963323925ab44f458fbaf6a26d44f989b704fe25ccd678ef7370a48443b6884eaf5b5eb421384132a7e5d2cba6975931f663ace7b89ef0ec67352bd6d37d13ca3b9c0c997ad31f65754c75904f2d395eb6a9f8ef72f5a27c2a9fc41313e25d34bac97ad39ed63eebab985308264df2de0c9e32c6e27c4ca889eca6ab4d54b1b95a1378227a4c7d96371102438c4f887e313c62194a9f8ef123e2144cad08749238620c4c2489ed29ea0dd4ad5876d12ba60dce2d98e0a9eb) (ReplayFast.packedGroup 6 0x4d8475b92871f96400c4a689f30f965304a259afb28b2182c8cc9817365257ccced97af13d608ac05481932ffe093c8ec89e5029605cc0b898fd265a50742f8902121e6672480c8f892971605ec0b80e3283a40dc81d94bd28c24b8e2699626a913279cd94819305ee5ebc4f5822b01525ffc09495f33412218475b82b9283a038c8e394890296605a80edb292be6279cced80a913de1d644f288872f5e27ac11581291ef2453c8ec901d365257cc4f399db13de1cc423980a90eb2279444397af13d6453c8ec8193006a4b8c87291730a424b2c2e18fbd21e6471cd2298baa5c76ca482789ef0e622504971501da6466064e62901d21ca40b4a16937530ba729ae62c9e50a4273127bcd14f23b26ca411580a913ca3ddc7bc89e92be627c47ba89e733b65f4ccdf84d1110e70c495f8f95304a6d3c4f7875925c624743df59bf9eea279cd9489f12fa627a4af999db05ee453c0548473056266fcdbb89ef2bda2504a818f9320ae211c95f4f7593e26ca44f497af13d608ac05481932ffe093c122812908e63dd4c3882f7054a66eac38c95113dd3dd617b9b29015227a47bb97af13d608ac0c997ff049e09140948f7508e661c415299baa29f6ca40c9822b01524944bff89e8a3b327a48ec89f13652553c4f280a908e608ac4f48129229e57cc2a581932ffe093c3bc82a513de53e4439873113ce0bdcb8f95a9302e1f440a598fd283a01dc81b9acb03b240ec21c84371dea4604c0385bd06a20d84e57932ea3b30bdc4f89b292f5e27ac11580a903265ffc1278245025211cc8ec9b2910ca57cc75b913f2f826e3c4f951d993ce44fccddd9bb2be66c4c8ec99e1351669328ecd1d925260f44dc797889d6f11ccd9480a936265ebc4f5822b03265ffc1278245025257cc75b8473365202a4d8997d30456064cbff824f048a04a4c1491c5269a05c44a0875b345a4c1a75bc9ef06aa66ec0208eb734124f248e39a4cb0536784c149a4ca69b6ca411580a903265ffc127824508e64d344ff5817b02e279ab8fc2a5365227a43bc89f129f2279c115812913ca57cc2a580a908e6453c4f7887301c6507481b903b230215d4bcc57f383ea5fcc4f55b2993ca58dc44189e336521db4b8f89f0aa1317e4a845bd193de2544c139bd10bf23fba9a6d1c526995306239934d88720d649a658eb90e663aab3ac9ef0ec659d275bc0ad08de279c1148eb7007253040a891ea9e3f3c7c7a98f6313fd64864fa97ef324172764f5918918d63154e4593cf38fe7272967d7b50ac64b3ae2cd575231558a64fa866b2fde1fbc96a53ffaa9e4d52c69c18531a55cb67b28d35318e513498e972d3a4172768519c9ca7f76a049fd93ff2c5242aa91dd08b122a48ec3015a0993ca3af437f9a08af4700ec0b7960aa32f3b247628dfd247a570ab68d5ed2da227c2ce3d0192b8a671abf7d7c5306227c2b3ac9f110c25b42aa3d029018a551ab04c1852c115c2e5cb89e518aa741cc5293bb25425c2aaa6c9ef131e2544b68598193de6604aa656d193de1cc485a528d93ce08d4c1b9be7260556b615c812d2b595086a109018a76f4edc9ed928d18aa4f3a94fdb4f2d1a4a7ab80c27b1ded715e01d9c56aa3f08d499497072a3d5f163b697c4b26f60dcdf38f3524da584c97789e7326e4c0abe2d7c52e0226d4ad096d113de59d41aa896d12e25fbc4b989f31362269c4f495f3232e08aca6e9c8313ce010408889e52f4671641be9a092fda221c93789f10ac64614b43972121b6172cb095c5988e6279c08894c1049e09144f299f7291a064cd2689f127926ac4b909c58a32f27944da95a12da259d44f495f32f8a5c044f7835512da25c4bf786ff232e720c4f382350082564403b9bcaab235c044da89f33906279cb6889ef2cea25c4be2959131e253744b989b1134e5fb44439ca10ac646149378ff72d0d465e4f48a9b1dce26d4ad096d12cea57ccbe2970113de0d544b889f313ce08d4020948d232e152cda79c592d1a58f4a1996d113de26d44f989e7291a59d4be29c592c7a63c4d605433a42660dc98192ef1e6a64da8cbd675136a5684af986ff1536465c95d89b513e65684b6889e7291a27bc02082352cea57cc37f97c506aa25b44b897ef286658f403b9bcaa8675c044da95a12da259d4af986271536279c37f943312e227bca6e89f3291a0104be2896d2fde25cc4d889a7358215fcbea85810af2667c43f985923024afc812903b24de40dc85b5a0984563ad4aad904180ee41029e4c9e713fe601c1ef9374b26f039494f5bcba06e410681d9cc2b58326d4ad096d113de279c02082352cea57ccbe2835512da25c44b99acf36626b04b46983713e24104a10905f0e4e5f74e2e97fb22466f2abe2c9b52b425b444f7967506aa25b44db89712fde25cc4f98a9b359e02a4a6a80a3014e27b44f286ff2f6269acba089e9296a5ecc4f38041291a63c4a709a512c7a409413d981313e2537cbe2993728424f24a16904134115c06b3a96d113de26d4ad089f315362794b8080a913da1bfcbd894b52cc15c06b6889ef2cea26d44f289f315365c040c98ee72cc15c06b3a962f12da25c4bf796d113de0a944da95a106aa0d341b395d713ca27cc1ba9a4d13d25c041f59ce72f82158ca3489e723b26c3cb19566193ce5f044f45675936a56844b989e52cea221c4f6884f0326))))) (q (q (q (ReplayFast.packedGroup 6 0x54e6a9c89f113d24f6c238819337da6ca485d9638b7db2794d9489e3256a58da9eddb2913ca70dc4f85539aa72325c871954f18aa6ca43b68dad13e24f6cdf6941127a2360cab887ef0fe21fb44f48c1b13ca41444439b9d22563dac4588b832eca623491c89e7180e27cc7099575231656049e08b971eca741c6fe8d6f228e45a4bb390952cde40faab8db290eda6fb4a08937913c940fea21906aa7a322049e85bedaa7227c49ed90e336521db4df68c972a9e064c1158c551a6a36b481f928b11021f8cab8907931823d0c42c92c7170627bc6908863279a4f3c4f29ca528266e744f48c1b23d25d949bb923929ba24c449b988d2bb2279c60399ff08d6119caba918b1f163f0c7e3896113e6384c87694f32b024f7c9e08dfd1eca480c9288249172e60649918d6f3a0e6be44f58c6921f67364ac5914735224a248349adca07f54e44f889e51b064f6c8719b290eda6fb464b954f032608ac62a8d35110e410c2a6855d0ac22e0c8f493cd126224dcc4689e918364f3c095956313e6384c9bb94f3247243b42358467172e55d4b8a82491eca27ac6349517207e40ac7618ec733b203b491e970b1ade445c6b78c55279a4f3c91c95751eca462c6c18d351b5a107c6fe9cbd367a54c288bd1171bfa0e9c78b83ad3456103cbb09968a07f35bc871954f18aa6ca43b68887208615345c1855d0ac2306c91c9517279a4f3caba8f652316119c23591e9311a384c49b8961126253746c18d351b5a40fc871954f18aa6ca43b68887208615345c1855d0ac2306c91c9517172e27a48f4893102566234df695812e164f7cc0c8dfd365236b4871954f18aa1db444390430a9a4f349e792392aea462c6c18f65228e45a4bb398a71c2627ccdf6822b1a6a4c8ce6c9cbd34663484ac58f7f1e9a5e1470993f71b06362cd94876d110e410c2ae856123d236b484a98e734664fbc4f793c72bd242aca27989f22bd40fe4f395892eca1874cf887ed2e6e632cc649147258e1e54690886322d2352cac592891e9a637ce828d8b33525e1481f904537166a046fe9a1aa7bf413c0208fbab97b36b462a876d110e410c2a68b83279a4f3c91c95752316360c7b2914722d25d9cb8a90e31a6a4254b37996920d64eece5e53dba7b6438cd94876d37da553c0c9822b1286279c9ef917d08ce11ac876983737ce4dd47908dfd2d123154603966d279e25044f78d21245e325c69a8dad06ba50446b789e928a256041248171279227945cb89eb18d2306c8579231086e44ac9bc989135e6545ce4a9a0f36da614c3f19d07289a4f8cc6f923d1b063dfc8b49b2b2f0a4fcca0453dba1c608acd94876d37da250c4f393df37ce60dcb4496b126ea35bc9ed80791dc26ca43b6886522562792770cb8326463b840dd98a7247a31fc941905513d26ca46d6894321c6553c4f393df1bfa3154603966d279e59e464b9575231634d44a08d211eca631c98e98672ece3d0c3f1888104561db4df690ed2b0209244f289eb18d2306ca0995171f7e5c2c89a98df20d666a4e8297f6a50734d44a08d21192e438caa78c551286301cb3693cf170659e4aba8f65318e6f9c4f789e71ade60dc1159b2927be5a24c53931d0eda6fb499193751dc2462c0c9917d08ce11ac8768f211bfa36b46c192832e7254dcbb3978513d256041248c691836545c7df970b31be66a4d95903f227a501485e9a1aa7bf04444f453dba1c66f9cd94876d37da08ac992886522562792a9cc9f1365270dc4f255c18cd6570293fcd3524fe54e462a9c8b279e72dcaba93db27be4f9cb9c97672a2e639c841974f215665ac9f7969f2e8655ec9dd975130d26812e7ed689040e47d2d94db2939fa27bcde189e7008267dc1aa82f7322627c48ec8193015211cca4789e928be04444f593f53412093c12297c513ce0bdcd5898d5291a60dcc4689f2af8b4f24cf087ef131e19acbe28986b9fb476417b8473291e27c4c8989410ec673f44f28fb139116f0e8ec99130c420bdc239876d291e6f0ac89db292be627a28ecd1d913e145164a888610e624514de888492ad53ede39891e51f6e644a8ecc9e9365247641aa89ef045602a40c997ff048a093c1a8835908e60bdcc1495ed02523adc3bc979923b23adc3bc9b2906aa57b417b97af2be6453c0c9847322ca54244f9579993ce601c8e29375209e5e62a84c7792ea545964f789510e6227ac1ba9165348a1fbcbe2866b2a12660275bdb2923b20d544f795ed05ee064c2398eb72a9a6ca411580a903265ffc122824f23b20d441ac847305ee0d544f7982913fe65c47a78eb72bda04a494989e5110e5ebc4f595f31ef2453c1dd89ef0e626914e58895d38023eccaa5915726361e5cc1e59719d6e11ccd9480a923b20d441ac822b03265ffc12282f706aa27bcc149293025257cc1e8876306ea27cc4ae9970aa9b27cc3ad91650fde523caa64eb7a3b257b417b8eb713cd476617b9b292f5e27ac11580a903265ffc1278245025247642399a29054a66ec4f38f1337ca3adc02083db10c24a62d14c473365202a44f782f7032668a44f7948912a22794d9495f3293202a43ac97af13d608acc9f9cbab45327ccd149164b9773eeca25905339765082a44db2913de5224827901d1ef657cc4f399db0e6211cc054875903260bdcc1489e5110e5ebc4f581291ef2453c7eb88611f76) (ReplayFast.packedGroup 6 0x27c48ab92d1348a11041848439300e0d34dcc941122b1618ebdf936113e667bcc3180e3388e6e3cd995c47af7e27d4b95846f30c60e148ab9acf032e4b4408a9533208e1db44f89a45388e67bcbe9936113e627bc430894137a254149ef991d114668047db945913ca538c9af5863b3de27c4c31835528221db4a8297bf13ea5cac23798632a5e471c8ab843f33de0d441ac8441300e6b3ca5d89eb202e40941aa89ef282227c49b089f322b24b244ae89f311466dc4cba87f10ad268f28acc9ef33de27c4be997bf26c227cc08a88a3371e25048ac98a9303d54becf7835513de27c4bdf936113e627d4237972b203e00d4a97944513ca49bcae5944b0eb6158c8749b5d29421f343e487cb13ca158ca2589f508de6ca48f2899b2286528c4f586ff35f6589cb439d2b3862700c807860d25c23f7c99654a1a942512ccf7835513de0d441ac832d28225f4c2379b29046a0454a4a9145209261741ea83b5351e5b44c1388d9328e5514860815120a63f0c4829b8920524ae493c9caf300e27ac0f9910ca09327bc8a2904934a95286a5d915712ba27acd6786ff3a5652849a75863b3de27c4be997bf26c227cc4fa846f2e5608d408a89e530c668d492886ff13d652ecded818b088e52541c191c733c252b4a5b9af129c200d4a9795ad2036575cae599532232601cdae9a8f028e4dd44a398a8b46b5cacbdf89f508de68d4cf0986333de27942b18235022a221ca5497bf26c227cc4f8944b13ea11bcb9589e5110e158cd8697bf13ea6ca4cf7936113e657d47b78f6b13e2512c4f292e1231d6c36d8697bf26c227cc4f8944b0ac627d4237972b33de49bc26884d3288a59248e3915712ba6b3c8315b0dad0e6c34e0d8f69203e471c8ab895d359e3e54bdf9361114627ca7cad9751f2a6162a54c9eb29766f6c22391430706471ca708035288a575c93798072952535c0f681bd23896a3ec2e83db228a6a3a8e2d1c5028d618e1ec9862b46b5efc4fa99ef13ca158c4f8936113e66ca411a811531da062c4f59a35203e00d4053952f288a49bcae5944b2d0e6c34e0d993f11524b84b6081ad235303042de9324ad835b0498189ef30ba1d64dae9a30a5c33f0c93c5a35af7e27d40c589eb31da27942b189f126c227cc2379b292e5668d480b9acf204a49e4493888720be3dbc3f89a3d0a4a4b84831c8a332e9683605395acaf7f4ffcbdf89eb341a67bc803906313e21fbc8d491e52b1e4d4407291cf1da66a9a9a8d7bf13d66834cf7900720c627c43f791a923ca563c9a89af12fa622948ef97af046a27942b1917533de27c44f28fd732a545d680d91751fae27bcd5383553152071c31f86372dce46847b89bb4a2eb50b411a811522e946a64f887ef2f7e27acd0699ef200e418cbd788a52fa6263c8d4903d01ca62a44f2958f223a3f5cca9511d8ac627c44c788a511a623fc88e87ef13d64d449ff823526da6bc4813816f28b2474cab58637129e21749959447294d46a6cf793ff046a46a451e958d03a146a68d49c1331da5e9aac7d8ed0316563a8bad17523a55efebdf89f0a3a708d408a91d335fd5efe3f795c0b41b67bc05395ad13ca572c2b19a0d115a5efcbf7866b13e2263ccb657bfb3de27ac0c5844735e227c4bdf995336d66a9ad06d9ef13ca0ae4d069c232c5227c2e11c9eb384667bc07289e5014e56b480f8235115a67c4ca98fd713e16836d0689e50ac65114937901f2fde19ac37f97250a4a27c483291f2b41b27acd538fd713e167c64f593ff20364db4cf89af123ca68348a992d6ae5767bc9ff82352e560d0c17b89f513e222b4c9089eb20ea56b44f285632bce654ce119aa701ca4db480d91e525a541d6b9582f713ea22b4c9089eb13e267bc83a80e313ca3f5cd53578d80ee5e34a0657bf8eda5efac3dc74933de27d4c3d87fb1fba19d433b9139267e536ca6c5697a8963f74b4b558d9da66a9acf7d5a12c6e6f04cf789f0b7836ca4de05aa793de0104ca9954f046a0f6c08a8147285a583c0c59c2313e94d5ea4a93569edb3dac7b6989d13c9476e11591daab83263cbf795c0b49304a409581113492279a980c9e706c60da4c039300a51b250c9465b03a4a21bfcd815603a51a3c5296ad1032a715f1ebe389e89dff3bfcba581d923ca6502b9dc19313ea63b40c2973b25a9445644395c520855f1e4f889e52b02279cbe39115185a30bc328960312861db444390430ac215748f497651faa60043f6862d12c26a9ce01958caf8f27c488a9b2913ea22b4ac089e71286438c054822b242627d4312861d31a6479cbe389eaae775fbc4f5516b8ff627d2967c22b2f5e0924967884ea22b44548b5973b13e21fbc55887e313ea58dc0c989e527b664a2b9dd16b365227d43f789f0a2d745acad096372e766ca4b7b89f0ae7745acb1b973b13c545ae88a8129045645ac4f5998b3a26527a8b5d11522d64454d9480a913ea5fbc4569588a2d745acceb89f52fde22b4ac459d7a2d6064ce809638ab134b6cc90994ca22b11d423889f50eda4454ac4916b04560f041e4958113ce27c43b68129306227ac12499d72ea65822969c9f525ae4b4cc7699f0ab1311c44fa87ef13e144564f191152c6d67c6d6797ef35e15c2e9ff8c55172e72dca8b970b33e25604ac45301a38a4c0275aceb51d7a6c7a862d0c513e54f6ebda85632c71)) (q (ReplayFast.packedGroup 6 0x459c45691f513e222b4901907331a6279cb1789eb131e1fbcb0e862920be27a4c02902104922374a9c97ab32460dfc4f9561da2ce22b490951f58eda24dac69d62f22ce720ab17d16721c608ac4f5926713e222b44c79a552c5e27a4c6989e92c5e27ac8b390e33496469ac69c9e712866e9c90194df31a627ac0c58445049247d4b2d80f72c3a27bc87180a5014254e4a1783f3217e472401e91b930de4e928e4d2f10ef2600447097aab1a7634c9095b3fa5de537cd9f5a4ba2ce438c4f280a5014250bca9c97b513d61114d9493db0316499c4f888ad131e69544f787ef0082692c8e4910305fa569413c981329be2344c1b92ef05c60b7c1709a59087210dcc0e91f51e1e42fcc418ef300f2650c42a562f93d227cc4f59167115a438cb179b29217627c2b17d1a737ba279a933c76d24cd469e12491a6af935fbcbe4996ca4cf27c443387ef22ce22b44c79a5513de438c1aa937913c95a6e1aa969aa027404c9335167a2ce27c4b1789eb0fde57028b3c9ed22ce27c2b17d62f13d26edcde0562fac5e1fbc4f8562fac5e27b44f28eeb2e8969660c582e305ba4502b17c9e52c5e6ca4d2c89f0ac5f58bce42822b316627a2e42dc850326621c4f453dbaa9e4d528b3c76d13ca6ca40c9962f22ce221c4f493db2085459e4f191672c6d446e4f289f1223627acbd789ed30be4bdc33a867731ca1fbc8c2886310ba50447eb99ef13ce6ee44439bb7200e477c7d399e527425abc80f861f09a64264b1d9017288e413c070932b3a215abecf789e71f4e617c88d89eb2f5e477c4f69bb725ee19d433b98e5110e27c43f78fd7230a504442e886333ca5abc8f290072272506ca25872725a64b5c9ac89f32d72448ca0583eb01ee64ccd069016ad5f617c4f887ef223627acbd789ed25ee19d433b98e5376e67bc4f3898f2d5e407cd0691392836512c39392d325ae4d644f996b922460facbc956afb3de279c7d3985f223627ac9ff97af23be27b4ddb92f70cea19dcc72888713e21fbc7eb91852822217443199e531da401c80b96af2c7644e4a0d940b2e695e4e07b9932ac77446c4f5900733de279c7d3985f2f5e477c4f69bb725ee19d433b98e5110e27c43f78fd7230a504442e886333ca405c07893a1131e6ee4c76861f09a64264a23904f265627cc1f5963b2f266084c239705290e40f480d920725e2537cdd3532ba6564774874915d134653bacf2c9ed377219dc81299e52272526c99591dd09a64264a23915d134643a482794efa9de5b1297bdbb7223627ac7d399ef13ce3f4497b911b13d65ebc4f699ef371e279a97bc9f301ee112c97b9bd7292a6f344f85bb7b3de279c88d89eb2f5e27b47d39007376e6e3c4f58fd1031627cccf2837527423ccaddbd11b13d6062c223985f2f5e27b48038fa733de279c4bc867712ee19d4c729bb713ca221c8c289f11fae2174431985113de27b4ddc867512ee19dc4f5844703166bc4e77932b2272526cce4901f09a6511c82791c7290e4574b62949d29be6feca559676b0a327cccf2837507d618849d0927530a2511cce295b1224625644b092512fba436c9b799c9121e527288dd85f33de279c4f2911b365257cc3358ee6a237446c4f6985f13ca739cbef973b0fde27c288dd62913e1617e4fa95f333de279c9b09b8f13e53e9e7d389f5365227b4c2f89eb0ad6446cb1389f128964d844f94fa7b0be27ac88d866b13da6ca47d3884b13e26c6c2b089e4b76f0d54ddb585fa23663b44f2856330be27a2cbdd97b2271446e4f2911b109615742b0919513e1446ed9489ed0ac62792e02d17b380967bebdf89ed365227d4cf787ef13e167bebdf89ed33de047cd9489f5223627acbf78475015252c445692daae575cac4f45141a37208d48a0936caf7f27a4b95d9ef022a5cacbdf89f526c211bc4f998630ef20a9415c91df069252cc15889ef13d627944439afb36ba40ec290939728b250748e3953322ae411cd6788a322ed6beec3191df13d65efc9b089f335f61bfc2b189f128960a944f789f529660d2419982b90ef267bcbe9846f2e5608d4b9284d32c4e51849439cc300ee5e34d97941ca50f27bc43093df250e25348075863af7e27d4b9599ef046a618c03b80a3200e40dc4f5903b13ca1bfcdcc83550082730adccd9ef30c6401c4f597bf13ea279437f85632e56028c81b903b13e227bc4309b992b76211c4a09502b73327bcdcc949533de618c80389eb2f7e27d44f286ff0ac65cac0519037207640844f8936113e66ca47fe8847233e467493c94611f8651f44a09a309ffb27c44f7886137325254cf79863200e27acbdf89f513ca1bfc2b1972b014640dc81d80772fa64d844f982351ffa27bcdcc94952f7e27d4cf793ff30c65cac05190372076401c4f5846f36260664cf08077204227c4be9936113e608d41ac953523ca47bcd6581d5088240f4c039071327e3d444a89b872dc141c64f7811512826b3ca4a93df26ea41c41ea83b52fe63c7c9bd935eaa6b67bc4f889ef10c26e64a4a9863200e27acbdf89f513ca1bfc2b1972b01460664a9a80772fa64d844f98235228a668ca16902d128262fc85a950d28b221149049cc52f0d668e11a949533464bfa7fedcc335f65c948c093df250e1e5c3cf8ffd129a4044db15b99ae5667bcbdf89f508de618c0519b130332678481b8ebd1d76) (q (ReplayFast.packedGroup 6 0x3b9eb138ee6b37b6f044f188653379698e11a816f34c540dede080a3206d4036806901520253af60508ebd2ab53aee75d8eb513d9666e37f999aa6170bbc985569bad36278a77ccef91dfd6596cb289f4afdb5354bf658e5b1ca671ab24d6d32c9173fe9ff9cfeb9b37364cb551a7a34e27b2dfcc12937f1715ee2b89e2a17702a485d5039a07227b2bc1c4452f05533e22194cf13e9523ea478fc4a7f74fec8b39be0aa9f553cbb659abb35641aaa6ad4d537814ede9db93a8ae9f639c9fbd3f72e9e4fbcbca90aaa0a3306c9ff8c5520a1553eaa79354b227553c9aa596ba3625682bcad79522ce65aabdfd1672f7d65eecbd89f4ac07580c4fa5a49b49227d2c2fd16730bd43168b390c4a8ab459ca2a5969a2ce65a2bf1d1672fc55de6bbc89f4ae9f459cba75095a2ce4252a04d16728115eee8b397baa82f505c4fa50e7a1ce27d2b90d72113e93c5678a89f4b907720c4fa5845b08a27d290bd21713e93ae68b38eb89faf3f5c4fa59c5b38a27d2884d167221169de8b39a76b5cf459cd735ad9a2ce6b62cf0d16733c165ce8b39972a48b49144fa5945a2ce6512c36d86d13e94dae8b3936aadff459cb7f51e7a3ce27d2b03d60713e9450e8b39142ab2b56544fa54bba2ce52ea86ed16721b9455e8b39156a6e7459c9b95121a24227d283dd07b13e94e2e9c589f4b7c719dc4fa5a558fde27d27e2c8ad13e94b468b392d0a6c319d44fa57bf93ea6ca44f697bf13ea6ca44f689e726c26e3c4f9599ba4a2666c4f45275af6202bc4f65327a64e288c9945bcf93e603dc2229bcf24e94c2e98589e8a2cf459c87188ad13e21fbc4c796751f8a69541159c8313d969563b6916721c622b44f887ef131e59d4d2a8fc50bea40f49ed9be332262794e0c840f359662748b388ad13e21fbc4c796751f8a6f8c4f6894313d2438ca9c9c15126e695481e90250e4e5f7480b96b911be62bc4f95c19a2ce438c45689f10fde263cb3a8fc537c627b40c99c18aceb27bc4a096749f8b459c4569a55207a279c87182351f8a558c3b696b1a1c624dc49798f12d613f163b69167115a438c4f39a55207a3f14c788931251a27a27e2d16721c627c43f7898f115a3f144c38ed327b6279c11a9a55207a5fbc4f5818b2c1e6b3c02096b1261224c449b89e91f8605bca16902d38ba537c393988d34aa459c45690e327b608d481e96b112623f0c4f489eb031627ccb3180f72e0a3cbc1be841f08225fa4ae39acb30da405ccef82a7374d7176e2e950d1ffe4014c3788dd24753b4e8b390e327b6279c11a9a55207a5fbc4f5818b2c1e27c44c788ad0ec63b4cc8289410e627354c3b9c4f03a227a4ab188dd2ff61044c874fc5a2ce438c4f393db34aa27c44c787ef115a3f14bd188610ec65194c8a87311eb26754e6a908b1f461814a0190892dda15bc2be98b1336e6cd43c9939eaf47459cd2a8fc52f4627b433b979f21c64f6c4f38235207a63b4ae089eb2c1e01044f8898f115a27a494696031e5624dc82f939f0d8a27ccab1872722461ec407b9c5d38366f7abd1db2913e242ecbd19a551f8a459c87189e7207a22b436686772f3e24c4be49bf2af47459cae089e713d6438c8d389e8af9322b4dfc89e8ab8327a48b389f10fde57044f699130ce622b44c797c921c669547e289e7008240f49ed97a333fe279476b9999237a54e47f698af25aa64f481282fd322e5f44dc284092e253fb67f689f2b4ab27c44c79167115a438cd2a89ef2c5e5fbccb686730cde41cc4f3804113e258bc3f795c1322642ec8b389f10fde58bcae089ed21c6499cc8988ad131e5fbccb6866f2f9263b44f489e5333246f4a9c9a5513de19cc83999ff37f208acca6968d21da107cd9f89e7342e052c9985b3fa17e4b54d9f92f0a0e722b44a190732ee146f6115807701424c92b76c9f110ca5bb42b791bcac5f459cb1789ed263e720c4f3531f93e258bc4f6931f13d6477ce1b89e4a63f459c87182352c5e27b44f5926713e222b44c79a5513de1fbc98f983720e6480c46894df33be57c4caa89e90eda49b4c479213334a27cc82f844501ee52348108f2f31a6029ca6a9a50abe357c498689e8b2ab58bc4f69ba793e270dc4f2531f93e2263c8b388ad21c669544f7804124ce4c7ca6f9ba732aa64744f45955b2aa27c44c79167115a438cd2a89ef0082499c98f92ef1e6a27c44c79167115a537c4689ba721c669544f78041046a58bc4f689eb03161fbc3b689e9251a03948fa833f29c20d0c8128f251e4661344979b510c5263c433b980538c24dd4e0591bb02963f340a9969726cd47d6b1789ed13e270dc4f2595593e2263c8b388ad21c669544f7804124ce4c7ca6f88d125de3cd411a962f13da1fbc3b689e9251a0394c6999552d1a64dac69d0e300824a7c9fe89e4ac5f499c8b389f1115a263cd2a89ef0fde438cd94962f31a6279c02091f5306e587448c9955217650e4a9c9b2125aa3cd497782e32c3a50a44f593db0316634c4f3916721c6450420489f10fde6ca4b1791f52c3a2464caa9837115a263cd2a89ef008208ac9339cfd3496606480d542992ba27cad90db2113cd5876b0e916723ea60dc87189f1115a263cd2a89ef31a6279c020962f04566ca44f5818b24ce1fbc48f98f10d9a27a4caa9c612852261c12491bb1e6a4b540509438ac3b459c4569ac8a3eb) (ReplayFast.packedGroup 6 0x2794443876d1fae11144f89c37249e617c936901905ee279c4f782350082666c313862931e2414c9fe99772036640c986599bb41e27947eb876d110e27c4e1b985f203227bc1aa926d13ce010411a818b088a666cd9480f724264aec94680e520366bc434286672e4a65ec26996dcb0af27cc4ae9b8f13ce08d4c2b91e513e270dcc2f901924e65c8c7959c4d2d6259d4c78983737ce414c0e3835523be4bbcc2a94bf27fa6e54b8394df20520cfc1a18f011df25164c7b84d10fc21f1acbbc355008208d403c968d2e0e0cfcdd8524f9fae1114d0789e501ee46e40c5924f0eda70dcb0c997730be27bca08926d13ce08d4020997b20364c340729903251a73eacbdcec700f27464cbd9180b41f3f5c3b689e913e2683cb1487e311025864c2f885b13de5044dd187e30eda5c12dd1d26d13ce477c0208f35306e3cac49b89f32ac6111407b9ba2b41f27c44f4876d1fae111cd07985f05ee740cbaa8fd7341e6ca464a905127b6315460d82f7172e72dcaba8f653a0627a4c2f91df1b0627c4bed876d25d63b240c5995b06c20d9c196833d1a6a7164cf094bb228637f4a4a91e5087235bc91e926d2e72279c60399d135e6741c8a3953727e659d402090191a423cd4ac598371e9a3cac6c58e1334f55d56baa8ecb292a228cb085755a032617c8ef876d13de0d5417b84472eaa7114936893713ce60accef8f3b31ad6e8edd18f2f33bd5c16a4a88a313e6111407b97052f96188479699a4a0334064cdb567593de59d480cc9410fe21fb4a408fb12031683e4f8876d3a06410ad3dda7b27ed6196c529865192a5f1cd0758d785ee635ab14d07913e13f5e4f48fd7322627c4b1489eb231231aca138f6d13e63f14d2a94cf2f1637f462a963713de3484917876d30da360ce8092d32236477c4f28b9739065c844f38c07215e306c5c19c9d2a2e3efcb349865392e35bcb0291692e3a629cb1b89ef008234846c195371efe5acc9ec8d34b14f4fccc53958113de0104bc58e131f8a37f4c898d21232e5f6cb5995432b0a4f64e1c95c31a6a490ccd49c04a32f27cc07b8e13322634844f798a7232e34d41f9995b262a09fc85f96f1205d5c764f3823501ca05acb8e98f12c05465eac58f4d1b166c248cb93fb2a86427ce1c99b89edb1db47b699dd2c4a27d2ceed9dd13e13db64f88fc5371e279ccf79a552f16512c7b6921e9faf27947eb89f0a84f2794a13910f13d61db483d888122d6216cdf1951d1dda4d848ef89e733de61ec4f78041282245acbbc8f35306e3c54bb489f0aef35044bbc924513e15de68b597792ed227c2bbcd87b13de279c020977933de27a43b68fc529ba08d48b59b751e2a580cc1b893f388a039497794df253e492cc2286fb24c54d863b6907b1dda279ccf789e91f8a5374c3d94272a3a45acdba9be326c2220442d86c10b061aec78a96032b2a60dc0718ff734ba537cc6789e509a6541a776c76d20f661ece41911b13d154767e2916b36ea443c4f59be326c21db4440885b20f661ec434885f2a3a3bb4cb2905f242e27a44ac896133de5ebc50089e70dbe12dc9ad92bca84f45aca1389f0b0f75684871987b371e279a80ac9f1202a64c4e72876d202a2794440916b10b6218c42e972b0c4263b488789e913d66714e41977b12b24b3ca239120b2f755042bd9328b8ef01dc0519324ae5740544f297790eda22048b5885b20f6279cb9589f110ba218cc9898ed37c6443c4f489eb02de3f14e3b8f432f165deccbd976936ea53744f997832242134cbe580f70df671aca908ff72c0d405680a89e739ca5efc1aa9b29271627ac9a1803d1d8a3b0c76088810eda27944f4905b212605bc93784d32a824c148fe952513e652348ea862731e27234d31857b2916715ca6197ed035a071c1a5834325a14756b9e91d50af24094a7094c2a02b7394bdf9b29271627ac440876d0c4227944f4905b3792617c2698fd4af7f41e44f8538ba7164f6c8c48c5526863b147619ce52a863e34d5588810eda34d4d9497bf192a37f460d9051202a27cc709908103165efc80a89f3088a27a407b9ce506aa22043b686210c4e18a44f396fd31e205bc42d9a63389257340c597bf202a27cc4f4862113ce52340b798f10c524d0ca4a91e92dfe40848ff89f132a26e54b22834b1d715736ae69bf123262794928926f1daa7244b92857b249e06ecb835081a10225849d5876d13d25f2c84083551d82477cc26949529aa4d5c4a0993732a227c2c26c9e9291a477ccfb80f706aa062c01e9ad9309a27c498599512c32522ccef8f23292e68fce7953ab93ce3014b36989313e235bcaba9c5925161f8cca896191eca216c5c18d2113ca2e5c43193ab27766f54c63958b2e5a41accd493ed3a0a45ec9f99c0527f6639c84f93f7276657748498c6aa71741e44f8501593d21db44ae9015371e228c4f39a95126d4d0ee7297b304563f6495e973d24a208d44f489e726864e2c4f592b30eda40544a189f326ae596c0db96fea6877394bd9822b1fb24d0c11a89e713ca5cf44f592bd24a200f43b6986d21ce6f8ca0b538ba0f227c2a0bc9e90eda6714a0b9c83371e558c9c589f301ee6fc41de92ef1dca3b64b254fd98c4208d44f35ce5ab42438c4f49b8f39c94d6e4f399c51f8a4d6c4ac896136ea3f6280ac76d12ba27c484097bf20f13d7e43383551ebd)))) (q (q (ReplayFast.packedGroup 6 0x4e0ae94dc993a5246147e289e724da22bcc399b9513d62974d94862113ca6e4cc049bc90ee26a1c1b2943eba5334d4e949a073a5227c4e828d6f20d5681ed03978527da4fc4ba7506f9f8a279c93688af3a5a61cc87180790c42476c83789e537926162dcac9e521c63b042b19856a30b46144f89c3713c946167e289e705ee523c93657b19b5a63267e289e70c4215ac2b4884d1fa93f164f293231f8a27bcc8990e300f26324020823506aa2794bd882f7230a63b4dca9a2f06765f8c9949b95319268bc19d8fc513de644c871807913ca5ec48c298ed05ee1bfc33486671ebe59aca70902520be61642c0920aa6533d7c9949bb1080e5d2abf1daf113d168be87198c9372a029c17b8fc513de01e44f297b1230a63b4d1789f12fc627cc4ae89e935e219a4d075b95a1c663247e289ef00f2010411a835513ca5ec48c28ec113e26e548d4888730ae4ff44f587ed25c65a1abd8d7b10a966e528c2d0e31f8a27bcc6489e5365201e4760918521c63f144f79913319235bc4f299f71a6a6ca464a82f718aa2e5ce4593cf1a4255fc76389e918365604d789cb70dfe55d4e2c94b51eca301c6fe9af33a425784a269cdb2b163d7c6c18f7f27e640a422194d5291a65cca70833b2e0140a66fe957f20523b0487189f31c2246c49fb98e73612362cc2b906b1e9a31a49ff8c55183627c4c7a947520c14616dca89f121c61db44329857230a27ac3f69a209ebf3f14c648f5f13c959ae11a807901c659ac0ec8407364567de3b689e921c63f144f798c935e20a6c1b299f705ee0d5411a80411d8e7224a1f89f311462574979892f36ce63c4977930705a60b7c7d28fccb91363247e28f5eb19327c4e1b89e49f8b27c44a08fc50ec65204c6488af222a2792c64cfc50ec62504a4089f110c269947d898c913c93f167e289e531f227cc4f887311282438c22182f736527224a4a88b1115e6024d6193db0eb601e411a997313d25234d7886ff2a1663b4206818b23226a7c314892520be14949768fd3295e3b2476390e324220cec965954131d552bea5798eb1dea538451181cf230209ecca085791dee547c3f494f6a5db438c11a80790eb640a497690e52bde448c9be8ef7067663aaa85c9e5358663e44f99c89292a4f6c4f49af10dfe523487182350eb622c4457980936520bdc2219029345e542c7b485250cd26e4c4928ef932923ddcaab84d10f9e4bb49089ab90f816526871823500f21d6c76099492a7a5384a5798ea9df363e44f99c89292a4f6ccb989e935e2279422190e3046a523417b9a2f00f2542c3348f6926e647943ad9b2913e21cc44a08ef92d9e63ac0ec833b1de93f163ad89411f8a3ec44f8978b290227a48f392d2a95f031c8c0550ba1c601e43ad88b1115e6024a4a89f10e6263e476091e920be616480f950b295e413c80b953d32923be49935ac393ca27c417b98f913e60d94d61943eb91325047d889e513e21d6ca409c889deb63e44f98ef51e061d6cd9482f7088627944f890e336460c647a1827b2c4e5384c75c9f10e62250487198eb2f0e68b481c80c106aa64ea7afc9f11e8627bc871823500f23d7c0208ec91d8e1bfc2959cc324ea7084cce84d32a82589cb8397410a56438c2bc88832fe14a364f490e313ce08d4d9c80e5022e4a348995c5fa7fe315460d89f1254251d6c6f947538bd736ee6d9866ae1f4ffc62a8c1b2e1e2e5ce5b5bc7854e7452d78c9eb0316111cd7853238ac63f5a8abc3350662455adc0db2913da158c37f9b8108864dcadb7c9ef36de27c2d7bc9ef0ec66bdc4f85a6593e215a43f89a64b0b7616cbab5b3993ce0394d9c5ba586a26e949915bd18e626f42b87c9eb18d65c3a884d495114644227d2c43f1f494c26c78862126115ff6bfe93f6a21344244f950efa1de27b2ab7dba52ade4f22cfec3df33f971aee359687378d687e4ae88a321c6687cd648f2b13de27a4c1f98f13892615ad07d44b36a1615e4f889e930ae3f5cd078f1b13e622bca4a89e5386e5bfc21c876d110e35bc6fe818b35b21114e8c8e1333de279c3108c05365232548dc985f01ee5f2cd4293111836258492892bd257662dc37686df1706596cb1386852b79596e9ed8c552cda4f3c5cb9cb72aea3d94b8a9af301ee11148c4818b18d6596c92d94d739fe5c2c12881492ec240ece4c97b935de40c46169725263a42743dc93ed1e9a4ec4e829c0527e65d3a928d2510dfe596a78dc8a330ad7466cf789e70c423f5cd0789e5386e6ca4c2b94952372062c4f98445115e22c4e8c89e913e603bc7eb844533de279c31089e530ae5254443876d03165f2c9888f1b24d6464c9288fd124de5242e8cd01b13d203dce8c92bd2f665a3482798593792520acf7da0f13ca70dcc2b9495110e1db47eb93db031608d4cf78ab9114627a49ef89f3088a03dcb46901b285a473c98680770c426a14be5971724d659c492894911fa14c367eb8235341e2794e1b89e930ae52543b68ab927be228c4f9968d20364c34e2a98f132057156c2b94951fae4f6c11a9a0f03162794e1b99ef350a27a445189f30eda5f2ce2a8ab927be406cde791cf022601dc93e9016a9235c943429490ae2f49f4d1f568d80f25a34b8b834306624c92b46c4450316437419a833d069601e4b4680c132a26ec2c2bc9e9341e2794443876d1fae4f6c0c59857341e) (q (ReplayFast.packedGroup 6 0x50e406092b51e8a55cade8c9ed337a11c487190bb13e166f6cde89ed032627a4b1c90bb13e166f64f899bd2c6d4796a9c89ecafd327b408f97e8a6ef27bc4f6822b032604a49bb8ebb014a471c9b5876323ca27c44309bd0ac87590c6c19b291b5a595cbe69ad32ff972de60d9cb713ce301cac05b29b65227b4c2f9cdeab0327a460d95813965617e4f4985f3781737ee6f8ecb1d8640acb6990e31e5627bc4a089f10ec63eec827873110c25404d7b8fc52a22615c4f489eb285a438cb699cdf1d86615c4f589f11e5627bc39889410ec62184a80902b2a225204310925523565922a16c9e7046a0394a16930913ca636437f9c1ab9bf5b4c8718f2b13de25044f887631f76413cc7c89f310c21cc4d7b9cdf1f8a3d847b4901f0c5249549138fb11f026aec9ab89e7046a27a4a468ff32c324364a4789f30886558ca468ff30f36455c19e834b2916597c8f1903b29866efa7b0d6d31e5627bc4a089f10ec652047b0888713c95b4e79589ef0ec62504a4089f135ee15ac2b496d323d26aec3ca97f49e573cac2b189e49e57438c79589e70082737c11a92ef13e22794e1b86ff1fce0d54a2580a3208240daa25dcdf13e22794e1b944b13e6110c8718f2b13ce08d44f4876d2c7a03b47ec9b392f9668fab1ec9f113ca70dc79589e739be27a4a2589f3291a58f422190e306aa3f9c97786ff00824bcc3b68fc5203609d479a89f113ca70dc79589e739be27a4a2589f3291a58f47f388870eda2504ce790192902525482998132af93cd679a9837290258b480f80a7288a414c93793fd2e4a584cae9990b1e6e4bc2b16d42f2c59512e87183551e56279c02092f313d21db47e289f131f22574a25928d36ce6d4480d991d204241b2d1fda3f06fa559a795c9f11e561db4dfa89f339be4bbc4f48621350a110cab1926d115e5254871987325e63f14d94835505ee65cce96846908ca0cf41a589e50dfe221cde48ee7370263942698437209e584cc5a92c50a56478c07683a726213caee1b89e4a5e74bcc4f990e3007a27a49779cdf13e2110c79583552e7a737c79582f721c60d54d9492f313e6110c01e89e90eda4bbc310926d30e6606ce9691db291e0d2c4f29583110e6f24dc081b1241d5cf64f3823502de5cf4313862931e24c248299bc713ca4ff4e3b8ec5285e65140d6834b2b055cf6d94973d13ca6ca44f890e324f263b433486671d8a4ff42c093e49d8b279ca46823506aa110c01e8ec51d8671dcb1e9d1535ce4dccd6c84690696560cdd2969b038e0324cfe93029e5727c4e1b89e4a5e727a445192f31e5649ccd4a89e6a5df737c4f890e313d6062c4f4844725de615cd0f89f301ee2794e1b8fe723be401cc3a823502de4374c3a89eb21c6737c4f889e9343e27cc4f29c37200e03dc97798570eda1884c0d9a8524fa5c5ca4b50ddba2a4dcc86e9c7f06966a14313862931e2414c8ff93fd2b0574561be942f347e7452e3fd0e3200e49f4d1f9497b78e525ac3ac9eb30ea27c44f49cdf27b6687c4f989e5386e438c1aa8fe7110e4144e3f9539192a3d9469a8447031603dcb879b01172e496c6fe92ef30ae3b0c7629543202a360c01e8f8d3556462462a8c6b27aa4fe460d8fc513ce3014936987335e64424a478d6f34fe10e4234834b263a66acc339b1d1b164fcc9078f690fe23d849fe8d211706584cd7e982d39b25eea907c8af13ca438c8f4920f09a6584c0669c6ab43f27c4979944b343e279a977c56313c94056871901530ad61d6c3a89f1386e2792c3ac9eb30ea4bbc4f890e30eda615ce8e9ae09fb3438c3108fd913ce63c4d9c52ef914663e414d90e306aa00f417192ef306e6232c3ac29b13e661d417189e9009a0fcc13f9148b0eb27ac87198570ac62792c33d86730ea6d127e2cfc539bf737c7eb4fc59f8a279cb369b8f13e559b6b369a6513e227bc3988fc513ce250c3109af731926c5c430876324aa52043cd8f60b4cb27bc7e289e70c4227c4d3288610ec66dbab36d66d35e227a2b36cfc513ce1884b36856b0ad21db47ea566d9f8a3014b3689e7372a644c62a93cf2536590c6fe86212afe3b044f890e321b6428c7e289e7322618848c290e323b65d7c03c89f1344e219c43290790326084c875985330b6578c78084072d9141e6dca89f120f2656a851cd3520f270dc9799a850eda615c6c18b991c26306c8218c6921466bcce6b9c432a2e35bcc329b6d27ba65a2d13db9513e2689c7e289e7372a18848c290e323b65d7c03c89f1042650fc90888552c4e1f8c375925f088609fc9be56279f8a279c31089f120861dd43bb96270db61bfc4f2543fa30a6e54baf89f120f250fad13d07932b5436e7e289e70c42461487191db13e2436c109846b08ce551cd139756a1b74a14e719b951f8a279c31089f12e7a1bb436f90db1f8a279c4a1862113e21c0495d86690cce5e7c499900b2085436e86d91a3324d656e7e289e7230a5d7c4f8943f32b627943ba87771dcd6e5676090e336520d54dca89eb27fe674cc648fc513ce1884871926d20de22bcd3596270ee258aa9ffd643372a31a47e28c052cda279c8c289eb27fe31549e79c43276e6ca464a8f6527ba29746fe95eb13e24bcce968e13170659e4a8b98a52f722e5cb0f98df3a52438c7e289e700f20d544a1862113e25ec419e834b0eda476cbc395e330b6) (ReplayFast.packedGroup 5 0x3eec3988861192e4f6c62a90511de24f34aba8f651a3e27b46fe8c1b13d236b485d98f9210a27cc7098d8313ca2e5c9bc912b22521fb43f88b830ac23ea4afc911528b63e5c49b89e71f8635bce6590ef11a227ac63488091b32438c8b3927eaa7327b4a9c9b2913e22794cde8b8310ca1534c9459bd93d227b4cde847121c6504c4f38b9713ca67fc603846708d6325c9ed8c55236227cc1f9971528862eac5d49a713522550c06792a104e64adcc6f930f2ca26da2b8ad1b11c2627cc64b9b2927b6315482889ed337a11c487193cd2aea3d94b8a941313d2279c5cb9cb72f722794020811133fe4a3c115846708d635bc4f88dfd39324c74c33928b11063c9c690924328aa389c71483af2daa55bcad38ec139f1619e6fe9b291b5a27c464b93db18aa41444f699bd08e2438c9e695751eca5c54a0989e913ce2e5ce5b97b9251e72646b7931d30ce5d9c8d88e1313ca044460397c71836360cb2190951e9a490c69088610e622504894876321761584ae28931126e43bcc6594c712c231a47e1909d11a24d2c9c99c02a363325cd9493db18aa41444f699bd08e2438c9e695751eca5c54a0989e913ce2e5ce5b97b9022267fc947822b1ade27c46fe8dad2362228cb5a9b2913da66f4238941313ca6f444f887e311064ad4d5e88a313d2279c08890e304566ca43b690bb27a26234a08983736615ad66c196b52e725d9ca9b89e913da66f423890e313ce2e5c4f28041022267fc603822b08ce11acbe38c9727b6510c5d58ba934e26a440679c5f279231a47b399b3234d54dee4c931d2a6e5e14a0497511b1671a492153cd93da5f1c60d93cd3125504e4f699bd08e227c44f2888728261fc43f6876d2b8a599aa09c9ed13e266f423889e53652504c3b697652b8a5cdc3d998009d836ca403c8ec1256a220c3f19ce3250a551cce9925f2f6a2154806981510c64eb2de8c9ed032627a4de882990ef266f423890e3382a08ac233846b13e22794b5689ed337a11c44519bdd13da27c4cde9bd1053211c487189e913ca1de44519bf929e6064ce0a846b13ce01047a29b2126ea64f40b892d52186221cd3b8fe32dc61534a1c56ad93e6569cb56993d2186408475e807720765714dfc910b300254ac3f687b32e6d442ea79910b3606279c75f804125aa0af4a1c91a90a9a4602ae2db29116222bcae2888720854b5623890e308ce11ac20592d5053227a4d90993d33fe294c115819327b6614cb74827113ce01044f4807728723d6caa74f45914660dcc464f5b86ba0aec7ad93c8a5ab6ca4432854d32513afe4f3804113d27054115819336523afc96a90c300ee69dc9e4835d06c6))) (q (ReplayFast.packedGroup 2 0x5bdac18d831365327c4d949539386e2792a9cc9e913da064ca9c89ef1de24f6c238812923ca0fbcb1c91bf1d765be405291c712821d8c4f888610e623eec827942f26d669149bb84370872609c4f3903d2c164c040a5815131fa4ab4bf48277373550be4f489f3285e43129eddb2913e254e44f789410ec6) (q (ReplayFast.packedGroup 1 0x6ca44f6876d13e2435c4f49637306227b41249a49270960c64f5983113e16ca6d9489e4ac6f58dcad096f713e16ca6d949322b4936ca4d2456f7b652) (ReplayFast.packedGroup 0 0x2c6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082008008000000040000000000000000010009000000020000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082008008000000040000000000000000010009000000020000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082008008000000040000000000000000010009000000020000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 84, 87, 100, 174, 207, 219, 229, 235, 250] 0x400082008008000000040000000000000000010009000000020000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
