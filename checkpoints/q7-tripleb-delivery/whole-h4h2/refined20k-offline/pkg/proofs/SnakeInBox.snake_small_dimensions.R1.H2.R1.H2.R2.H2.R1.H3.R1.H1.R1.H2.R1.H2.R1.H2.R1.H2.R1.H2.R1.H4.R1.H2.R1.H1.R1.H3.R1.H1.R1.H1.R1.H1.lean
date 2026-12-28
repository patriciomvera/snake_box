import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f22e45a899)) (.fork (leaf 0xc217c2d84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x14224447889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22a452889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ce19c31827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14227c4b88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1e22c457831) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1c61ac33863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722644b889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1d439855) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba35462855)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x18622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842e851) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde19c27847)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1121cb)) (.fork (leaf 0x1d21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x87)) (.fork (leaf 0x1c22844f89d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239464869)) (.fork (leaf 0x104a07) (leaf 0x139842))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11b806)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc33837) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1be35c698c7)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1962ac45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1be17c2d84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63dc79873)) (.fork (leaf 0x1a626c49883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c437851) (leaf 0x105603262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62bc568ab) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d232462889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeadce252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc3585b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb355f2bc)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xca18c22825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da39452865)) (.fork (leaf 0xf21dc2b837) (leaf 0x110619268))) (.fork (.fork (leaf 0xae15429813) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1de2c45782f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212423809) (leaf 0x15222414809)) (.fork (leaf 0x16a2b452825) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d632c5586b)) (.fork (leaf 0x19226444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xc3d802fe)) (leaf 0x1ee2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822f45a89d)) (.fork (leaf 0xd619431843) (leaf 0x12581a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xba16c2a853)) (.fork (leaf 0x1da2c45682d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635469893)) (.fork (leaf 0xf21a432829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x6a054)) (.fork (leaf 0x1422744c821) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1021fc3785f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbc5712e0)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1a433827) (leaf 0x128820))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1021e43b839) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1622bc56831) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc2782f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23bc758e7)) (.fork (leaf 0x10e18d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcb58f240)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfe17c2d857) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a224446889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x10ea1b)) (.fork (leaf 0x17e2844f81f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb155b2b4)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac31823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b22844c889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239452865)) (.fork (leaf 0xf21dc39857) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc558a7) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d638c5586b)) (.fork (leaf 0x13224444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11e88c)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c32863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2744a815) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61dc39863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a433849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5a034)) (.fork (leaf 0x1822844f891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1111e9)) (.fork (leaf 0x1021f43683d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb956b236)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a632c61883)) (.fork (leaf 0xd219c31847) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1622bc568a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21bc3584f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a2344580d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x120890)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2644a893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023846c8a1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xba15426845)) (.fork (leaf 0x1d62b45588b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a433865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc7c881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c64869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb5563234)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045f8a1)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762744d88b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc33857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c63857)) (.fork (leaf 0xe21b43284d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda1341680d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15623445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11f88e)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619431823) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x20238440861)) (.fork (leaf 0x1da2f45682d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b2354698c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e821) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x2022043c841) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11d80a)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10f1c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021e434839) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1822c457891) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1422741081d)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15e27c4780f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xcd593242)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f22e45a839)) (.fork (leaf 0xc217c2b84f) (leaf 0x122894))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1121ef)) (.fork (leaf 0x14224446889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1be2844f88f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63cc758e3)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5789f)) (.fork (leaf 0xe619c31823) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722644a889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d2394628a5)) (.fork (leaf 0xfa1d432855) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d638c658ab)) (.fork (leaf 0x18624c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x102159) (leaf 0xc157b2f4)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x124898))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61d439833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1121d1)) (.fork (leaf 0xf21a433829) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5602c)) (.fork (leaf 0x1822844f899) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1021f43a85d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb8569236)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a631461883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0xee19c2b837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1b42682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2444688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfe17c2b84f) (leaf 0x123896))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13a2644a893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021c434831) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12a824))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023fc778bf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xb4561234)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e2744d81b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc39857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1de2bc5582f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be3646b857)) (.fork (leaf 0xda1ac2682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xba1340e80d)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc4d82302)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1c61ac32863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x133836))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf61cc2d853)) (.fork (leaf 0x15a2944682d) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x72064)) (.fork (leaf 0x1c22844e891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xbd5732e4)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca35462845)) (.fork (leaf 0xee1bc33863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021e43a859) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1ac3384f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15229c52889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15e27c4888f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x121812)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1a228448889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c23746a89d)) (.fork (leaf 0x108a0f) (leaf 0x131832))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a232462889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb255d2b8)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca1b432863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da394628a5)) (.fork (leaf 0xf21dc33857) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2fc588af) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12222408809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc357f23c)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xce19431823) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622b45288d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae35469853)) (.fork (leaf 0x1d21c434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x6604c)) (.fork (leaf 0x1822844e899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xba56d236)) (leaf 0x1722d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc34867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d239c638a7)) (.fork (leaf 0x106a0b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622bc56891) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21bc3384f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2744680d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xca58d240)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1021842f851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10760740c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1942a845)) (.fork (leaf 0x1d62bc558a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10d1cb)) (.fork (leaf 0xd219c32849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x85)) (.fork (leaf 0x14227c4e891) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23a472869)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb6565234)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x202304588a1)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12789e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee1cc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b43284d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19623c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc6d8623e)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619c31843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13225c4a889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21d439855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x14e29451883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac718cb)) (.fork (leaf 0x12622c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xbf57723a)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1d239c728e3)) (.fork (leaf 0x1e22c457891) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xda19416825)) (.fork (leaf 0x1622a452889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1de3ac5786f)) (.fork (leaf 0x11018f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10215d) (leaf 0xce595242)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1722d44c839)) (.fork (leaf 0xc217c2d81f) (leaf 0x122814))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1101ef)) (.fork (leaf 0x16224447889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde19c2782f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xde19c17827)) (.fork (leaf 0x1722c454889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1111c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14227c4b81f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe619c31843) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3a4728a5)) (.fork (leaf 0xea1cc32855) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ec35863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2b4528a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x14624c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842e821) (leaf 0x124818))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61d439853) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0x1d21c434867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x4f01e)) (.fork (leaf 0x14227c4e821) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239454869)) (.fork (leaf 0x1021f43d83d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb7d68236)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19631461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10613d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1da1b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc7d8830e)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x123816))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021c437831) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2b45582b) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x138840))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11a804)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca19431845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3945a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca31452865)) (.fork (leaf 0xfe1dc39867) (leaf 0x110619430))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1be35c4f897)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d452825) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1922a444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc4581300)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822f45689d)) (.fork (leaf 0xd619431823) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2b45288d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635469853)) (.fork (leaf 0x1d21e434865) (leaf 0x12c828))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x6d05a)) (.fork (leaf 0x1822844e891) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1021fc3783f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbcd722e2)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1101f7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021e43a869) (leaf 0x115623444))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822c4578a9) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1111a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1e23bc758af)) (.fork (leaf 0x13e2444788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xcbd9031e)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16228448889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b23544c859)) (.fork (leaf 0x1de1bc2782f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d232463889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x110a1f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xb1d5c2b6)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219431845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21dc39837) (leaf 0x134838))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1de2c4578ab) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43582d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63ac658ab)) (.fork (leaf 0x15224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc2d7e23c)) (leaf 0x17e2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xce19431843) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2644b893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xde1ac2784b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21a433829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5b036)) (.fork (leaf 0x1c22844f891) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1021f42e83d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb9d6c236)) (leaf 0x17a2e45a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1a433863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x114621440))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822c4578ad) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb613425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2bc53827) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x15a2744888d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfe17c2781f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2744a893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d639c728e3)) (.fork (leaf 0xee1d439863) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xda19426845)) (.fork (leaf 0x1762bc558a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xf21a433865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5)) (.fork (leaf 0x14227c4e899) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c54869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb5d64234)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023045c8b1)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17627c4d893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1da394568a5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21b42682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19623445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc658523e)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe61ac33863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d439865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd219c32863)) (.fork (leaf 0x1da2b44682d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b235469895)) (.fork (leaf 0x1d61bc35863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e821) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac5586b)) (.fork (leaf 0x20220438861) (leaf 0x126645274))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1ce324638c3)) (.fork (leaf 0xee19c31827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021e42c839) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822c457831) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22a453889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xcdd94242)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2ec5983b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023c4778b1)) (.fork (leaf 0x16224446889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23646a899)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22e454889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1bc33827) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb0d5a2b2)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac31843) (leaf 0x12681c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722844c889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239462865)) (.fork (leaf 0x1ea1d432855) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c6586b)) (.fork (leaf 0x18628c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619c32863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21e434867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5702e)) (.fork (leaf 0x1c22844f899) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1101e9)) (.fork (leaf 0x1021f43a83d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb8d6a236)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631c61883)) (.fork (leaf 0xde1a433863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be35c63857)) (.fork (leaf 0x1da1b42682d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15a2744688b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x120810)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762cc5583b)) (.fork (leaf 0xbe15c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2644a893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021c428831) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1d236464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a473869)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb4d62234)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ca1d432845) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762744d893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1dc39837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15e29c4782f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1da1b43584d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x10f1a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13623445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11f80e)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe619431843) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61cc29833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1b235c2c857)) (.fork (leaf 0x1da2b45282d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21a432829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x103145) (leaf 0x73066)) (.fork (leaf 0x14227448821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac658ab)) (.fork (leaf 0x2022043c861) (leaf 0x125643484))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xbdd742e6)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xde19c31847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021e43a839) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1622bc54831) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3382f) (leaf 0x130830))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1622a453889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de3ac738af)) (.fork (leaf 0x15e27c4788b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x121892)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xbe16c2781f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63dc798b3)) (.fork (leaf 0x340580a012223846010) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c437869) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2b45588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b232462889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb2d5e2ba)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xea19431845) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e2744d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc33837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2c45788f) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac3282d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15226444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xc357f2fc)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61ec39853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b45282d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21a432849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca15426845) (leaf 0x6704e)) (.fork (leaf 0x1c22844e899) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xbbd702de)) (leaf 0x17a2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0xde1a433847) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c63867)) (.fork (leaf 0x1021e43b859) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e22c4578ad) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3382f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3945686d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcad8e240)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021842e859) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63cc59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x132834))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbe15c27847)) (.fork (leaf 0x1762bc5588b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x10f1cb)) (.fork (leaf 0xd219c32829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7)) (.fork (leaf 0x1822844f89d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23a472869)) (.fork (leaf 0x102a03) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb6d66234)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17627c4d81b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc33857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1b43282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19626c45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc758723e)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd619c31823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422644b889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1d439865) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xbfd782ee)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227c4d897) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1ec3985b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1622bc48831) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x15a29416825)) (.fork (leaf 0x1722a452889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de39c5786f)) (.fork (leaf 0x12223c46889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xced96242)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a9a1b3c8f106cd0dde55983f107ae0dbe1b4836b03e90db60d888cb06cf23d4101435b954e1d945af875e86b321cc4c3895886af229c45581f686a70d9c1b281f483632ac446381b111950d461ab835303e90d2619f834503f10cbe7b88f8085130a246d6432d851236aa191c2891b510c761448da6861b0a246d24233846632fa17fc23319790b861198cba85bf08cc65c42dd846632da11cc23919610b6e11c8cae85b308e465642d7847232aa16ac239195108ee11d8c9285a708ec64842d18476323a167c23b19190b3611d8c8a8597002c64142c984fa30b2163c27d18550b0e13e8c28857f09f461342bd848a302a12cc25917f50ade12c8bf884bf097c5f6428184be2faa11ecbdd050208f45e742b585022f2a159caa111010ab655085fa853b0fcc559429b856621d455a42999486189c3e342979546023420b80f0852b22cc559840b07a90a4e1b081f485231b7c3b1428f8ed21b243a1428d9b7e3704145c2cb155d0a266d080011b450a1e64a86d1192d06be0d78aa6850b27dc5538049155d09fe49c893b03ed09a6556830f00560c5a129caa50e862d1c3a0424798063014120c6291551024631d8091155508ee6438215191108e66528ca7027704ec3768ab682772a9c09d8aab0dde2ada11acc9515fe325a0baccc1198605a60b48175154a1c4c55342339966086465a40eb98e631c457c8c4681d3316c0748c5c8017002c6368c5b18ba0414005827504fa31b40758c1d185a30fc005827d048a31b40758c6f18a631546238c3b18560a1460d410598622bd461940eb98ba316c6098ae71829002e14380eb04fa30bc13a8c2104d2304412c8c01020a08d411c823b048208cc0058f7f1efa2e42005c00b173d08ce1198bac8483091c5db423b84822f1211cc23b17a908d611a8be4820b094c5f940eb84fa09d4122825904be310c6228c31186630b460e8c1f182630546068bfb17da03ac11e8239179a2f3c5e48bbd020a2eea075cbdd17ae2f64075827e850f09f413a824518ae31646238283187e30b460f82859816300c5708c048507311c6188af118650a061408bb9040a2eea140c239177909fe3458aa284fb308c10b8c2484eb09141348c0e848b09d413e8245047a08e45ef8be117b22f345e78bc9177a040c5dd427d84be2fba13ac25917f909a6134825f04a62fc2134c25917fd097e5f3800317d109665fa820b17ed094e11a824517c508d611d823517a508ee120823b1785090612382411769091e12382531efa3dec5c7425380162e72123c2331755091611a823d17a108d611d8235178108ee120823b1765090612082451ef63de45c6424580162e6a120c233175108f611a8239177d08d611d8235176108ee11d823d1ef23ddc5c5423d80162e6211dc233174d08e611a8baf047208ec7ba8f73170d08ee0058b94847308cc5d14235846a08e47bb8f75171108e60058b96846b2e94119ca9f1741002e54d8b92801300245a2800a845f00245a1800a845b00245a0800a8453002459f800a843b002459c800a800f002458b800a800b00145698006843300145688006842f00145678006800700145668006800300045658002842b00045648002841700045638002840b0004562800284072a8454e8abe83f32a7c54d8abc83ef2a745508aba83eb2a6c54f8ab883e7282400541ed922e002a0f0c897000d076e44980068377224400341b1911e001a0d5c88d000d06a64458006834f222400341a3910a001a0d0c86b0005062643480028307219c001418190c6000a0bfc861000505f642d800a82ef1c1c003415f8e0a001a0aac703000d054e380800682a31bfc003414f8df6001a0a6c6f9000d052e37b800682931bd400341478d7a000a0a2c64b000d050e32480068283191c003413f8c8a001a09ec643000d04e63208006826f18fc00341358c7a001a098c60d000d04be30580068257182400341158c0e001a089c605000d04463018006821f17fc003410d8bbe000a085c5dd000504262ed8002820f176400141058bae000a081c5d50005040600385d3000903fe00385d1000903ee00385cf000903e600385cd000903ce00385cb000903be00385c9000903b600185c70001039600185c50001035e00185c30001030600185c1000102f600185bf000102e600185bd000102de00485bb001502be00485b7001502b62d98008815716c400440a98b560022053c5a5001102962bb8008814715d400440a18ae6002204fc5710011027628980088137144400440998a1e002204bc4210011025620f800881271074004408985be0012043c2db0009020e168800481030a6c000407f8532000203cc295000101de149800080eb0a44000407385060022037c281001101b60a7800480d70534002406982960012032c1490009018e0a1800480c30504002405f822a000202ec1130001016e088800080b302ac0024057814a001202ac0a30009014e050800480a3027c002404f813a001201fc099000900f60378000807701ac000403380d20002017c065000900ae02f8004804f0174002402580b20012011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x4166238c4b020a097a05acc31016a30ca17dcaa90c4e290c36887bc8323064455242f385e60bec0fa459794ce1e8425540c3818e030c0fa4595904e189c33b4593954e04b40de81b88b232a8c13c804301e1163e67b877119f1163621981f48b1700242da40f781ee2a8a148caa70ed20a422c4caa706b6130c3b682028b0f23fc4838ac28a9b15345ed42c385863192202c4051e8916162028f428b070b0c6334247848e301a28bc517182d16060e28781154d15fe4f889da8afb0b94557457b955218942bb45798eba2a9a2bbcaa90fe21f022bacab71e4227e479145739c2a0d1c70b4571842e1894485864c8adf352c3fa8d4c8ad3399c47b8e688acf1dfc0ef82030acb00140fc45619b0e09c46c2455f9ab2356c6a58d4d1a7e2c5469b455b92022b0a2acc7df1555154e55983d515de0f7a189c313155913fe27f8aae8a9f2ab418b8ad506250ff61b7853887b7032412a41b7836e2a9a1e0c3db164e0f521d5c8f311de2b0a1d3cab307c610041ef415d89fa057426342778e2a1c640fb427184e209dc555885315450cde12d824a859707c40f781f4858f2a9c374847c857b0f0447b8ab085070cdc557427d8e4e1ca40fb4275840a178a122c7230e3a07da11dcaa90f8a2d743e042399552290411ac6c70f7908ce55586e10fde1f8a074c3fd1555039e1d583a71581002e11a854f046608e412c8ca304760b1c15e800b048a09d413e8c8318e23214618828301ce30cc63986611809039e6058c1f01d230cc6188c7318e2304c60a80e70cfe2a8a074cc2d183630ac6208c5301d231a215ec2bd18760b2c0758c4e858f0b2c07582c718a631ac0058c848a9f05d4666423599c2337c2a78ccf046a33422a7c259193e0b6c17f82d382ea332a12cc2d30a9e0b0c6358259058e31522a7cc810586319462d8c5d18fe31cc57d8c70858709646288c4f0506097e11e8c3684b308f415e8c3c847b0b0c2a7855304b2097c2a6823c8aa7091c604454f8a2e30622a6caaf0a9e15345518bd90bf22f5a2a7caa717b201345eb454d97ae012c5ec45319b26001c6ca452f9b9a00146e7452d955e376c55982f91bb9149e75084191d45148e55685270a462ad478b89ef1e31149e5528f1709ce3c62291cf1708fe3c62202c4051e82129479f4405880a2ad228fcf61045e3d8a164cf6900123daa163c2bd18820b2428b827518390af6163851f048e0af228fc517183508261048aaa8a332aa452086cf0f79145e609808f182914566388c730d6e1ac41014513842e07e2288c2c105e60a7a287c6df0ec1141e00082eb0a0d143653e89e913a9141e152829e88df1f0c55443f387e60fa42378676895b3bdc2568ef88a0b2ac4312890b09b9140e32885e70bc51406458861d0c2513de09d808f0fb6082227acaa3026e13ce327865103ed13be5548a430f7d13b60d381a309b9138e554814d02921efa26ecab109b22de446644db956a256c5b9895c89b3231455844d38f762aa2261caa708fa052c3af44bd810a07e2259cd4b1a9a201455444af9cce39a41d78909156112ae5128b7914590a4e1ae82928427084c55540838732020c1cf44a9924e24a40fb44a78e7e2a92252ca53155104de5518691026e128e34e820287b32acc064840f07b1128651f891d145d127e55980c907b112761f8829d0cf1126e224844703e9126626584d31581125e55784190675125655888cb16e6233209bcaa30d2204dc346449386920c42248c8c71561123e2a1842f0a7112364ab8ab489171acc35a8ac2891326244c28983130e080c35684878d5e2b0a242cef713163be2241c36707361206482890b040511fe2718aac88fb1d6c553404b80962aba112cd4b044a353223dc6b90d762b0a23cc995131e2b0a23bcf470ad63d22202cf3f1e8210145228ab0836b2c040da4475931a264c56144738c4602445584471926624c40fb446f8c462ac219ac335155d11b667e8d1288d71a7c350843c88d3233c55844679556214431987a507e911862598ac088bb1b944ba44598d021a2c33a44578d021a2c33d44559e5608a479644519622092a227c26b07a10ebe73383af1cd1113677b8ef91332266c101409195660f6459883d4811f023c0488aa2889738e472744459d5e087475844419e96110207acaa304e603d2221cab306be0f521fdc43d07f5100e2018f548883100c7a9441d883a2ac221fc98513062b0a20cc419155d0e3e38586e5071d10f652f8a57158510ee428884b10ae0f44555443592f62ada216c69316921a52215cab7085225d44ca8a5f158510a655b8977170625ea213c7171506276a1fac3f51555108e327861288431b2c10143d787ae2aca20fc7950d7d10761c08b1d0705106e55384fd0365104e4ec8b8513ad10463b5876f1585101679f85471e81100e7a7822d1ea10ff642883f487cf0f9c55143fb92ea06a44be43f78f521e9c0fb43f594ce1ba43ef43cd916e0f321f6ca7f152d0f9e3468b550d1d0f4e59983d687a3079c12443cd916a07da0dcc1b9154d05060a0815104050f261ea8ab2878f19cc5aa8670878b0f6455943c3906a2aa21d4c45f163a118210dcd4b043635321b6c36d15610e4655587a114ce1f7a19cc339155d0ba617482e303e90e3e10a879b0d861afa1c6c79b1486289a1c3c2150d861c5435f437b875a0ea40fc41b38366) (ReplayFast.packedGroup 6 0x2494513465b8cb6166a35ec92b125a07da0d0c1a10306171a14dc29b15591aee73a8e77075e396c71e8e468d733b4c773431d9d863a5c18e46b59cda3a02358ce431cb91abe7218e568c93386c718463f851a381231ecdef1c0914c66f78e0a8a5b14c4296463b9aa23592314cd511ad5186616e8d3a8c27349469d46119a4a350216ac2d51a2500a60148cee8c1f3354677460d805233a22b0ccd519d114be186863f1cdd0c3616b863d1cb10b5e16b863b1c890b5e15b86291c650ade15b85611c390ade146852f1c0d0a3614682b705ae0c346db428d851a37c215bc60b056e18646be460b8bfa184c6b345fd8ada18446a9456d85ba183c69e42dd85ba183469342dd85aa182c68a42d582ea0b7467f417580520b546754029859a05d466b400d801e0034102804505d200a22b3c77703ae159a20fc71b1242085437286c7083d108e45b861b04161e7431a84228a4729d4441451f94ea1bca22aca8b0bf901f62b6807c847b08f43244281847a3184140852318f10b3611e82cd0a3e318a202c4550809190632084048c8b115432246ab8c821912354cef51e0d1a9e7798f068d4b3bd478246999de63c1234bcecb1dc11a567658ede8d273a3419646919cca39ea347ce631cf51a367328e788d13398c73c46859c72394233fce3b1c9d19be7088e268cdb384c713466b9c2638a2334c2e11bf50a266b882888ccf35cc14446659a923572330cd491abd197668d8d308c9b3474699400b8016342a325c00b1a11192663082cc847b192411e8c388c9330d462642c99eb20b2217fcf5705910b6e7ac8f5c85a73d5c7ae40b5816a33ca15ac0b519e1002e05a800b19e9096615a8cd8816b192416982ff05b602d412c8ca08c930ad466e4647856a336a164cf5b0591100e7a68402880b3cf420246459e7610122c2cf390b09190e79b858488ab3c5422a46419e2611522a6cf110a99149e787854c8a2f3c2c28b432d9d3e0cb2191ce9d0645111674d84450a4e3aa2222c4451d6d18fe72a863d9c8218ee71786299c321586701852f851a37b2170cdbd05c10b7e6dd82de85b336e416c452d9b6a0b5a146c30d0a5a14bc6d9828d1b8514be2978dd08a5b14b46ef42899b060a22167cd81059d0afe6bf82be8a6335ec15b430d8c320c342988d790ac23622298c5311b2d18666b186139a9e184669c860f9a461836688860b99f60b7667382d582ea334a166cc77050105d6291817505ba0b5464c8c75059905d60ba8cc48a47317c28fcc351891091e5e48246865f2f1c12342c9865e0b2428f8f6685930b247b7432f865e148c28f8f648a470b247b6445588aa3ca42918f1e88ab1154799454d8a9a3c9c2918f1c8a9b115479845178a2e3c942918f1a8a2f1154797432d865a149c756432d888a3aea191c3230a4e3aaa191c4451d710c7618e85271d4d0c762228eb485c30b8418e828d1b950c762978dd885c314b46f342df85be0b841468dc885c314bc6eb42df8a5a379216cc2d905be0a346e342df8a5e375216cc52d1bc50b5e16b82d9051a371216cc52f1ba50b5e2968de085130a2416b85611b210b5e2988d9e859f0cb416785611b1d0b3e2988d9c857f0c8c15f85611b190afe2988d9a856f0c7415b85611b150ade2988d98856b0ad417080b5193a0b6215ac17519910a0614082df05ae0b3c64d428182ea331a123c2bf0a2e091c15b8281056a1532304c6d3155111ce49686c70f3616ca0b7c473078d045e10a816f0266045a2adce671cd212bc2ad460784161864309450f954e1da4287460595660d8c20583c08a2308bc53e8a8c8a070004288450184161402245c20b0c9e1402244c2050a0501c6105808b00e10fb64c1898509161222004c00907d9180e10584228c03278c4f889d88bff0b04557428f851e2a922fdc675169a19ea2d6caa90f8a2d3c3e144d187de08bc26885ac8be7189410b8801120e19321d4c3a915690e3e49b838e8be31d9455345ef8fce2aaa2f1c7c1155117863df8aa88bbf1f9455545dd8fc22aaa003c00710bd176e3b08aa68bb31d8c55345d78e8a2a921bec37d15611756000886c845308a450545d392b22ad22e8c977156d173e4bf8ab68b9b25e455b45cb845a29ea2e4c0051131171e4ba8ab68b8b25f455b45c3845e16b21efc3df15650f761ee8ab28b83085c32645bf91922ac22dec13b15421bc214fc001053d16ee4658ab08b73000c307445b88b62ad2212c215022d0dfe1bf8ab087030e045584385870a2ac210ec21d08490e0e1c18ab08b6f0864384430f861e2ab22dac2050051118e2318ab488bf117c55a419983322a920c9c1931549019e0018066831f063c5524195832a2a920cbc197154916ce10a86be841b0834555420f841e2aaa108c21115550cce1998aae862f0c5c5564315862a2ab2188c311155916c64ad8ab48b5f257455a45ab8e862a922d4c73d1549169e4af8ab48b4b08bc546433b86762aba198c331155d168e0048a968b431ef4554459f92aa2ad2078c0f1154516763498aa28b37082c30945998d2e2a8a2c1c68d15450b4634a8aa285871a3c551425f8d222a8a082c0090b6902d616880b518f603ac6388c7318fa1a8c5518c5d18c2312c12f8c31019630ca05ac5830586317462d81050586316c2c180b504be313461a82bf0a2e091c15b82810a9a0ad45e38ad71791))) (q (ReplayFast.packedGroup 6 0x145a222c85f0889191e14386468a5b1e24296428d850e1e24123828d1c150b663c482d88bfb0a1c12385fd1ad50b7e3c482de8cd31e2433442b5850e0ad212cc28704b100a61238287005102d614380b485af091c3c4828705ae395a31fc247050e1e2431f4619850e091c30c456d850e091c2b6430d848e1e24143830c856f091c1438789056e38c2306c247050e1832305c287048e182a465c247050e17f46b242d5850e091c16a4175850e091c0ba42cd850e091c16640eb850e091c07542dd850e091c16e8d408cbb002c32e464d80161932355c5750d5510162ba84048c8b15d4322454d8aea1532293c5750a4d1a5e19786968d2b0cbc34a432390be0c8a196c85f1d1e0cb2464c32f1d8d195e1978ec884ff195c32c827e918f209c44848c58322009c0cb48c382da05c40fa48c195620abc1f4834b06f909d6328872304e922ee0bc817b03e922d63cc8791155609ac12848b38abe347c694489d93c227945614899954603e42fa8136912f200c3ff8202912b101c1e4489386820874560489190961c84410488f915e22c40fb482994ce28fc414488d954a175c5ad84a6883b2ac41a5837b08390ece1d983bb1581222e17582ef03e922265558a670dd217ba1e0c3c11565221e63986a318e12216618865518651fa65588e3f075e1fa2441c91d0de616ba35ec6bd03ee21c44b048818d7a192c0fb487b82e621e6135825090ef2a942f388350b5121d6123828702ea11b416a858f19c90d061a08343158121b601b84e1033521ae7008aaf1c463894434c5731c1237a46f948679c3e38842b98de90c7921762018643088221723cfc5dd16d6156211ec8490f3e08f23c9c793155121964c58ab690c72acc17687b987e20f4e1e983c48c972ad451f88710919002e143864b10c6338c43087b90015218e15a800a90c30714667432f9d7a24f475f4287992a0cbc64a8c9710c20a1c5544861824a2a92197cab50c12325a123c861048e17b41974861954a2ab41978039048d1e263c48aac90bf3a4c1fc8e9090bb3d7c16447b984b202d2058c0b104e61ee242dc58f19a100b60b2802c8dbb06f436e485994ce24bc518485790f617520d4c1a90b890e1e0fb84710dce0e1a016c02d0b69214e53487b0870709043138382909b2ad455486cd0bc205dc2e948478d3a04ac33c4843969619d241fc69f0d422b0a14dcab10536189c2484469969a11a23a2c1db035616fa37cc74516961be2301c6330c0520de2038aae8df32aa43f786f88e8b2aa43f786cd08dd1a2e34f88310cf51166340868b0e8a11623d4c16515491b660fb82450db21ea20a8c5a102a2178a3a5caa9106a1d2a1fcc83707f22ab241bc911156120ce01885b4826304c40958670905f2a9c3b486df0af106a60d485c68a931524416c53b0a71154e20385528ebb393472f875c903f207c5554829923a28a240fca670dc11e16135878490331da41014813811e0822406cef10d521d4c7818ee31dd5202e17782eb0f7d20263198244900b33dc0e88cf89003340468187fb8b1e33942b045458a8a170a3f4ce471cb639c2140caa90bc22d642f1423d8c661562075c23d01d60a023f3ce1f0fcb37cc704478399ee1e0c67c47e38d920a6641a82988fc3273c4e48a268fbf3bdc4d18ef8838b33dc0e28cf88fbb399c1df8e688fb71d8425347d9825e129a3ebca4315511ea613f87a88fa72a9c36f85c502be17623e8ced71dd503c604680f08f9b0b4c17f4111954e0b1c37481108f9733dc3bf8cf88f8b348469447c385160e8a240c115045104f673384811cd104d609e81350b7504fe0a2813f0b75177e2ef814d0ab11f0617b82f103e91efe0f181e503e91eee36181f68f73096c0ac824c8f67352c3ff8d4c8f6328ac5c28a28822304442ec475d8d221aec3498e890d2a0c8c3ae46e195561fbc37047a78f4e2a8a3d4c1f70d8216ca3d3c27301e11e8e72f8e748f1336bc1588db08f0b05cc12442c5858a0a7a3b8cab3017e0fc41eb82ef05d60b2a3b2c26d07a1026604c8ac08ec716a408a85aa8ec3278c4f48ac28ebf09dc4ea475d8d323b243a9875b9db61d567778f00857b0af40fc47538d56149c201864305a6110417f47518fe2080a3a7c2f705e20b2a3a6cd291a7d1d2e36485a08e9300040fb4745969619e23a1c61b0b351d0624681530b4d1cfe1248b09049d1cf60bb814f0bdd1ce6267815c8e6f18d42cd44e989d2131a398c69d02811cbe31388350ce51c2e415870a8e4b04ec2e3471f9546032413680f0894b29542528ab08e37168409f846e8c431a6c310867687e70fc434d83f285630a6c1588ab08e2b2ab426a8037061d1c4e1068b01041d1b8637085ee8e171c344104709954a064c57e81988e0f05e40bd82928e0b1c7c38d81f682c7058c0fa4703954e0d6c3b7876b0879001e0a18145000d1c061888b1b06291bfe311869b0ced1bf636682028df716bc0dd848c8df31b342f046f7904a1bd638b8820839b2ac431285e3028a16ea0e3c1c7039a0dea08bc1e3022d1bce4c3898904051bc6555821115d2084a0dacaa7036a06ca377c71713ce277a2c6c4310b191bb62ae8ab714ce2aaa375c2a3053d1b7609181968daf0a9c14f46d5837a07041bd46d3826610920c7c18f160e06422a3c1bd038207e2252c4a50a8e2ad2362caa5006a07040ca46bf947e) (q (ReplayFast.packedGroup 6 0x20ec2d049938bee264a4decab111e226f2539c87d0b9d29c63cd879d03ed298e3c8885894c3142c25c89da94b71b9c55b4a599386289223fc47f09ce2ad44f38aa48d6725cc5a386fe8d5b1ab4359844c8d2f35dc41d8d74816b1a5c05a8a5519d902d605a8d0494ab33dc67c8ce5161e338a529ce2d138638aa11ecef7047a3be2285c50b155d293e5548a410b41293655487991486189c09288270b41287e4288a1e94972ab401c81090626139c26a89d48a3b129428e8a2c89ff13fc2e24a47924a2ad2522c2a5061d28f63cc8aa8946f070c0df8ac0943f03245514a1993ba2d944e94a0b955a0fa4157826893432aa452188350f362682504c2cb12ea1092503cd010b1e2802502ce75127624aa501cab30696101c4d74a0199a2183c5528d011a060714671856093ff02fc12d845188a209324fec5bb13f70a7455649af95660b944d7457b8af627e60a882028997132c27449f39556299c3c886e10ea217ba4f7caa7048a11f237aca831092194c37a49eb950609f442489df8ca620824e5ce7d15660f1404883e5156238f423086b10d3239dc49d892b1dde3c0432284030f9a1104321854d1dfa3bac76b8967139339c473985691ca61aba026caa50ed21b2c2d5404b809a012c55149c5956e1ba44fb85c6850b0a140d749c386c62aca4dec8730eb926de1f48aac8287050c33849b387de2b024d7c3e907bd1b5e44786d693272a9c42882c6930b02fc43149738c461a6c33c495780b61df20e7c219094507260e481cf06f5246670f8573155d232651f88c88ebf279c3af46659492172a330c6650cc2352c6a68d431a6e2c5469a471b9552290438d48d78022005414982c1080e0e62464ca2716de28ba349caa318b62214075465795660d7444a432d8d26195a16cc32d0cad0afe15f82d8856b0ad46824697816a341a32bc6570d2d231e32b8edc85c311147368e8685bf0b7c3c482e11bf9226616f8df891070b7c6fb4445888a2322191ce8b06451df606689928ef30ebc558813d0efa1de42ad450b956e27dc2858aa68cab032c32a8aa2907720ec554465f8196197c55146bd947e1af2440c0f313091b5e072895685e70bcc0fa858d0dad1f4e4418ab48f53220455a47978ca6231a3a2c7d3156d07360e68aa88183039406046dd91522462004c9fb00110dce36e8aa480ef03cc44c407580ee01d41b983a28df31be4554465b904e20ec41a87a9049912b62038aae88d31e5c30f865a86b328fc48e8a26869b0d6455a40ed81da25ca153c5f7095908f625b88d6817710c41a682a70a0500b605d802c80e30794066836100e1076e11e8aaa835706ac55881db08d21d12380c701155905a60f48169102e092203dc241153601ea400c8010c1f191c30749ab887e0fb441886768f3f1e7c55549a984da2aaa4d3ca65145d269604d8ac093471e6451349a18d86168228ccaa90c4e20d428c499f8bd6080a49dce8906450e3649d838c89872a9c4fb84c2930b261455a417182e2267602385b489cb13942e148539152290c3c888529327033c0fa498d8bda0c3a4c5cab3081a0f7a4c2c6f30d9a174a4bfcaa50bce16a24bec6c70b6525ee555826b0266084a2f4c2750bd20c3a13ac5f704e925e655b898710fa1732060c0c1114e21fc4ab497786820c5a2d2ca4f0b4924665218791123125d621b843903e92536554894d0b4112362468ab489eb07dc138826d04d62a9c2fb8245098613d24b9c0d7017a1e341c346958d261a524b7c485156d17e60ba82d508da0714671404d809a17e4553496b9ce2259e4648e85088903d6551804901e91c4e3898aaa92bf19dc5a3867890331db440c495d82be080a4adca4d0b4925662268ab692af12a443885d48d6b1ad418e4927954e05cc49347438e4e24cc4e94199954a066456c8196894b129455446378f1e18dc3a140f7954609b407b495582c205940fa495193ee09144e9448d8d9e279c246494d96d6134a17cc2f9155d250673387dd1273021c0fc4937955634d42b789359a7e35523adc6570eb5002642a800892632ad452088828abf356c2af8d351a7d123e5548a430c4a134a1a7c34f0aba123a496cab7123a1c3e37985c4866b2abc1418b1f066910b62168aa28daf0b041a686d68da3299425044ad8e1e1222230cef71df212b423041dd9a96225c6a641d983b207745604125824a1b4455248d7896a2adc0fc899911ad24ae32b8eda924f13f40d749238e4a10921c0cb190701182631182028b3f2ad4304859e923329a4518439d873e2c7c1ce42b185622ab248bc13304111f0e43f87c292270a2c488cab70b9e2d7c2e648fb904e2aa2303cab1026a181a47cc8270c4e19ca47bc799148628c2476c7a114ce28c2474c003077207e246ec7991551124e55682e709250486090811d154a2aa4412879911b7290c2d048d78006080a469c87f0ba923465208a308f271e4c55448cf923a2994518411f9552047c08e85a114822ad23c9c7990a3104960928609156907a63c981e91555132626484e883af33dc67c81d703be07e2251c69b094501960c880650325022604481f88b532a9436789e70b5101360268aae919b195433b485f8432080a406cab114860a6a3aecab108d216fa2bac57510190cbe2ba885f065e1d723a9c5750ea519062ba86408d27217c349431d865e217c18e45178aea) (ReplayFast.packedGroup 6 0xf1459983d687fb2ab438a867302822b741f4830e833f2ab45548627104e1e645218a83097612e425f85ad0b422acc56d87151632067c37b87350e5e0fe433f8aa310962a9c27e8aae833f2acc55488270f322a0c52684b9097e13040cb8191118a0c1c1fe89c3116222bc1eb8af304fa08dc551882113d6212c398823f154e00140cf837303f21ed437843fd898212e45268aa9104e06441838031032e2acc3cc8a43150612ec25f83fd0e422a9c27e8aae87fb20842fc8ab3160613ec5188a270dda1f241af8aab07be045c0f383ff07fa20b42ba45f9954e1e5c2fc8aa28cff2acc2fcc40b093d15d629f8a36807b0a7c01e81f488ef294c23b867e8a5f11dc2ba444588ee294c54340cb95d2032c2fc431d88ee272a143ca5315d2032c222424794a6032c5748697063a1e2412382870a5e3a0243acae9019621d2197c477065d1d4e23b87528c93294c324428d95d2032c34b828c8bfb032c57485fc8d0b294c342444b94a6112a014c0cb00510b5e52980cb15d21a5c16b463f81962ba431f461981962ba430c456d81962ba42b6430d94a62ba4065869706190ade0658a5315d20ada306c0cb0c19182e0658ae90c15232e0658ae911950b560658ae905a905d6065817481d7032c075446d95d211b216ecae901960b7232ecae90cb9002e574800b1a3634ca201c4770805110623b84409673294c71a4b3795d2346259acae91a2d2cc65298e36965f2acc4d98ac107fe0f7a596cadd0e760642594c92f14ca28bc25084a508b52c965568b25062d2b6e18b83f9155a1c5456d831296332ab44138595163217ea2d6c23b0b592bd60d88af4964f17dc4f74af387ae2bcc1ef4b2587f22b6a0a0c1b102812c8e20780c907912c8655b86df02ee2b1258fcab70dbe26245624977936625da58ec25713651d463f78750801b00c40064b1b8c4e209c5568653094619ec2ca8b1995ba2c5e1fc830e94f7047421240c78062031c00645ad8bc616b42528a7a962b00c40214b09956e2c24269815302922b12256c1b1095a0fe41ef4b1382521092587cab70dbe2c2421a815309a52c2e2058442961305340bb84348133117c04c80a188b6028422f4715955a0fc438a4b0790761142582cae914a6032c70082b690bb11dc322885c960724bc55b459f824a174c5bf859e9603355c690861295ff279c38b89d495fb2ba4065860d08da218416a46298c520afa57dc92f0b2d2be652089a295ef2a9408e84e10321105620a81048feb0464212447788ee2adc7a38a6f1e9111de23b8aaa8c9b2ba468c864c8abf35142af41c9950624bc51641c7838e072407347058e0a212c41047b58fea088c55541418f6a1654339811302811eee2f387ba95eb16840a085e295e304743694ae99a1a07a468748b3955634dc6a188b295932acc05f83f107ad0b365568ab107be0a7456441a3955a2bc44e18ab315d22ac42be83dd1222068c1ef829d15922aa2059c0cb0d2602cc62382cc81672acc1f880b295e32ba448881a30eb92bbe192831695db00d42494ae995d22ab2575c1a3122216fc5568ae994062aba573c40b15452b964958eee95c72b74187416b956a261c2d3416382d6058a570c63b0a59118e55a82af08c52b762f680391549118e2a1846295b700e43394ad78d5e1ad21d0c3a115d20e8a56acd4b043e353249ac2231a3e3534694893495a707a45b88ad184da032439f4911834e078448848dd82ce09b40f480c911ba09221eec407155d02ce559840f01660f72567c0cb1546316c4438174910b0b34065cc31186622140658aa2959b34ac69f895c8347068c0dd89109597220c7064ac98c4e1362166c2cd01d6221c62e4ac793ee246c4ec45b38e4e16ca562c43516ea171255fc6790cee257c01c883b032126ce1f289b290bf0ee4482885e957b0afc6aa8d68957714dc1254ab980da07e2550c05d04112a6654c8a2493f31ba44c045778aee27e254fc37d00ae0e1254ecab10c4e2a6a222c697088a0a1c3c482470a5e3a1a15fc697057d14b634b852c859f1a5c16746678d2e199a144c697051118fe34b863e856f1a5c15b4a9b9562290c2484a9996da28ba519ca33107d2a5e36684a290bf217c0fc447f88fe2ab244bca97112e1fbc3784a978406225c3f886f085730ae414f40638b1a1334263406180c601840cb4a9594fa29fc41f45759dc62adc4638eef0aea1aa476b87531d9e121478049a19552189c4d0454184d60922021c0c7008616d229ec53d0a8228da2e1c5410b852a4e55588510dd218bc3cf40f7811a03da01ec033007a0e62028c3a300a20e62548c1e90f321e443c28aaa8eb7290c4548a288cff37cc7078a8f0cd638dc33f8e4b0d12397c34a8e750d3224ec3ad8752951f383c43547a7954601243d34a8d8ca6209c4104929925225f23e2cd590abe15bc3e24a8b912e2aa23c3ccf70f0e33e2544c7b3155125766ab8d1f0c251d8e3b1895d0b55135e26b8aac8ba32adc2e38b7d0ba12a1e34b8ee3156e18446aa8d69057e37cc7048e1f1c6a391c72d8e7112ce231c77786a90c2618ec296863d0c921abc35a8ed91dd63c0c293840508061f3422085850a2e2a1677e8eff090a3b3c35c48cf947e233a53dc45b024b0494554461f9552187c3ce85a08c1318245584a7990321b3c129406b80d6118a53bc27104a11826304836c94eb)))) (q (q (ReplayFast.packedGroup 6 0x282037c0b7098212e425f806f023a101c1e483290525028658b867680df067c05b873f012e13041258aa9148612ec25f84b9156e0e3429f8aab04da2a8c313825d107601bc117865108ca16842038091078a0fe42488953014108be0cf80b70e7e025c260824b1552290c25d84bf09722adc1c6853f155609b4551862704ba20ec03784b1033e02dc260824b15521e4455584bb097e12e412e873f00de08bc2a885ec845f08bc0cf80b70982092c5548791155612ec25f84b90c4e097441d873f00de0b1a258c7b114ca15ac1634465897e0e343138a43097612e42608a71080e02441e283f9092221c4050c0a10bd90e364e18894858f101c56d83290bda248c19084b108ca028c1d1839b09f60a4a117c4c1097612fc25c8ab7125e0574553819f016e092c5548627148620ec39f8271066e025c2858b2914ca273c3a281a3094619dc56d83f9064a0f1205bcaa90c4e02dc4e18ab7071a273c50d822f155e2adc0648aa3019e02fc32a84bb097212fc260850b02ba101c2818aa707be1df43df8aad07f2047455580e9157e287c34082c6845f08bc557438d816e270c0678097097624bc1c681e90956299c55587bf0a062aba1c6caaf045f02dc45489c31552189c0cf80c91546195425d84b9097e13040ae84070a062a9c1ef877d023a1094268827110a22ab41288aab07de20ec12b81290bda15441c640b7956e2aa45218097016e14fc55581e3045e2aba275c1b1027e080a05bcab7155e025c5548a430a7e2aac117811d0982067c4cb84bf097612e40ae8aa709f2132c5548627019e195404b84eb016e094441d825d0dfe0a4c212812903e51bfe0cf84c1016e094412e883b012e2aa425d84bf099612e427c815d154e265c2758407125e189c52180c9154602fc32a850b0a060f7c3be83f9084a233437f813b02521a744a4856b124525260d185c5125a128c4cd845e8a7f1e44241ca670f6108be06784bb0efa0a4c28141f3924615442f640b7845e273c53e8a7f139a067c04b8aa90976130425f84cb097213e40ae8aa7132e13ac203892f0c4e290c0648aa3019e02fc32a850b04e2089c05b829306960f2c10a84250bd204ec0ff8129040211f42ec85f508ae1ec43a285c714e20a2c0bf8482816f09c4203815d01922a8c05f86550a0602dc3be8425027607fc10085d907320a2c2e3842903e611aa241c4830eb9115e5078a570c4e2ab4187853f007207dc345848b08ae116441a890d032e160421e422f833e025c55484bb098212fc26584b909f20574553899709d624bc3138a43019e1954517856b045e094441d825d12920a4c2128129124525260cf84c1045e094441d892f1552290c04b8a2f0ad612ec25f84cb097213e40ae8aa7132e13ac31386550a061df421281290719248e2038aad15b617b41a48321077602141cd438d880e2ab456d834906420142117c92f1552290c04b8a2f14be295c2b58a270f3a0e340cf84bb098212fc26584b909f20574553899709d6101c0648aa3019e02fc32a850b04e2089c491829306960f2c212813b03fe04a44a4850b0e2209141178190929311f42fb853f03ed248e0cf856b080e13044cb84bf097612e427c84cb1552189c52180cf0a061e243be8321084a07fc1ce8aad062e0fe41f489228a7f0c3c117c62714862ab418b834900720c84345839b077e0ecc2dd875d045e24340bf8871158614fc214492393660ef42dd4789807a0e6427dc1ff084913ae49786271486032455184bb097212fc260850b165229944e687b109d629c42f482750bca2ab41fc83e913660db458f80a089d7000443f89230ef9134645788b11386032455184bb097212fc260850b02ba140c553877d042a1094447813b164d119e000877c830f0fa40d840b7955a2afc1fc809b95de0f7a04bcab3012e14dc04d84bf0792101c557409b812e14dc0f784bb097e1df42ff829e813300e424e409786be2adc497819f097612e425f84c10a16119c5548a430c4e1524125825d10761cfc03780ad156e026c3c48097155602dc275818714ce253404c8aa712921ba42e2409b955a092c12e883b0e7e01bc05683370eca20b45518789012e026c01c831707f20f1a233c4bb0a9203245518ab7125e142c55684d11552290c233819f155a134426084bf097212ec41689970bda2aba233caab0f22299c27d8aa708ce1ba450f81a913e617d408889ef139e22bc42c44fb833e12fc260826709f51f2655b82150dca1f243be44fb89d613ec59745ed955a132c27c83ff0bd920b62a5882c932f095c132825090db26444cb8ac29037294437c426784ae099c12847c98b8e0a2c14f478f8f1e180a3c4caad13662b0418b809307c1134612e84d086532ab401885b506520c4a38ac6b5048e0ebe1d78e3c8def15343228643080611043e646ed822a15e229fc99108bd134629f84d08d2f2adc7718eeb150917e632184408bdb26cc18b453b9566026c29d4097861e0c4c04b89a4833721b40cb819b0bda1cba29dc9b31582024c1ef43ff89f20d021fec53b0a7e2b020cfc4b9097629341fe84bf033e197c3298aa3052a09fc54183ff144e15d65858ab287ff206c0cf43fd894a28fc22d419f9552189c4138799148612ec25c84bf033e2acc56d85ad0b420ff44e1823107920c9455743fd897e12e455988270c4e290c1fe83f90462) (q (ReplayFast.packedGroup 6 0xf2211acaa90c4e08e20aac62714a208d208fce01155e2ab46f585730fcd04661fc83d681d31c74371892881ab183432540c187f20f1205bc54d10b900f601e80c9154500f655b80e9154e00f41e584b9138603040378ab5147e0d7c3f084bf0caa02dc2f486bf136a29f453f8a83124a28a45548519019e02fc1e784bb0982142c41489c7155603541a5835d052620ec41887bf042a09444cb8271023204940cb809d155e02b4138821514ca15ac212813b03fe04a423e84570bb1046655a84db0f522ab41878969087e122c01c847d121a116208bc9c306be1afa074c06f156a030401e80cf138628fc49284bb097212fc2608ab701d22aac55486270232189c4e18a83104e1afc1a9811f022d04660aa853706de21ec08c811682ab0d644da835d138e1efc06a883b10f5046641d811e81d30d7c41440d59552294431386550b5a168439881250d9e03540cf403d81d200f455b40e981922a8a04cc7b503f100f625d850b00de2ad40608aa914a217b40678099007a1efc2818aae81332a9c4928aab01d2299c50f86e90c5e1fd4088892c807b01bc06085ed02aa195406780bf154e2ad44928aa914a2189c25c84c1007a20ec4188839013221cc4e3834d130e167c4dc89b513c21b1c5568b2d04ea223c518846b087a243455f4099955e142c25f84bb0caa03042f680c9019e01bc55a8925154e0c843e4815509462aa405f8603098200f441d8251015a265c31384b909960264192811914a2189c21184f4823304642a887c307bd0c8603780c10bda0554251865515522a9c05f86030982033c01e883b04a229942b58aaf0233033c06680c91552189c25d84b9097e1304281840703ea026419082710caa0e640288789011e04642cc804b06720d2455640998caa026201ecab5124a2aa452886270caa12ec25c84bf0982142c527819f024a1a7434d84a30de6271c4da89e513c21b5c23585cf0b8a12ac1ee828b02761574212803c82ab2a9c55a8aa914a2189c260850b0dbe1f4c3668151137613bc41384c302aa2d242ec45ed89fa2aba04cc3170626026455644f58a162adc48d8b1f1546128c0cf883b04a209c427a88a70bd9180e55a891b14a2189c25c84bf0f2e209c4da819f138e128a06ac0d50c051fd64e787230e3a223c51847c393662ab23d5c7dd03f21bfe73383b91cd11b5e45488ce8c9711b442d80ca8c8738045578df51c12219a2d1c9150b45180e06981908ae3399c73487dd11d204f2256c61d0c05030632a806f1d9a2ad425d84b9097e130428581e9124a28fc55b8ee3090a28f46b080bf0192033c6238aa318b61a4c4438647016a00a43268b3712922a9c5038b351a5e198414489a5095a0f2c73e8aa90f2203045558d3711662ab46f5831704d2394c2f48d6d0cd20d7c1a5829314e20b3c79a8e3d10e2220c2468aaf1c02383466885730cd6388c065844b16622b347258d691cbe0afc3488df30d2a382434c8e1f1672391c35d8e5b127624ac7778f010c8a100c3e684410c86153477e8eeb1dae259c738894102521fd2256c9a5129228f406480cf019a02fc32a8aa9155e01bc55b8aa3154e192c28584c1097e12e455a80c1147e189c556879b124a12ec281840703ea12b4556879115562adc0378ab5147e249425f850b01e603ec10c89890dbe22043e98429125a21c44da828b0ad629c402882750692292a256c4ad1426286c447809b034609d41fc84a30bca292c55f8203068a0cfc08c851289872aa455386cd0dbe130c2ed827102aa1bfc12844ad95462a9c55a8a3f0c4e2ab449284b9097e15c44398857095a29c41f485e88ae32a8c553864b156a28fc3138aad0f222aac3ce879b124a07a425c84bf0982142c251819f10761eac3d7825104e2272c0fb87a910e21b5c4da85d3051622544b683990f8611f404785710eed272e55184a30bee17a413a859907f20fa42f281350405192e3ce8627156a28fc49284b9097e26ec32589c70fa61ebc251819e81831e44555879d0f36189c5518ab7147e24940f48a65163e03040d184a309ea067c41d825089eb09c455181f709ea17dc27d49a581922a8c05f8ab700de2ad451f89250caa12e425f89cd1372271c4d289c307962aa43138aad061e00e4345835f0942297c3e984a3033e19e43d78839121a272a4d2c655156e03244a4806f156a249451f89b9155e2a9c55180bf097612e425f850b13de284c3e48aad0136223c1fc810912e62aa431389a493df26e40648aa3017e2adc0378ab5147e195425c84bf1552189c3cd879d155a026c1f483f9153a21c40fb810912e626924e5c43f0b5d1f4e55a80f301f61b343e949c7956a21cc0b549a5878e12743d7869d0fa5252627e8aae92472c7c304c9bd0c1122562b5855d09411dfe43884908eef17d410145ed8a162ab404d83f907d217b237fc83b09a5192e55a89251376192c12246818eee1dfc101419f833e2ab22f6caa3137a2c7c3048077894601dc2fa84fb96a61662268cd4b1aa912c625186768907246c58f406f80de2aca078c40b01e1025e55181e908ca025c555804516220a5a194c217040502de4e389cd144d025e25f81e908ca2aac32b87be80df2abc5548a4300de07a405b8097097212fc26084651556195c19487be88cb12fc1c68483156d01be0378aae858f0fe433f422f85260f220cfc5fb15ba) (ReplayFast.packedGroup 6 0x15ea3aac28b0b8d1d2e4a7894b09211cc616c89670a5d1bde23686128deb0d2c377c37b09791b8e7338e690fba0caa35fc40b01920f0233fc5170cfb161422046599bea3822195c90b10bd022e2ae8ab3080e0334045844306560e62321ce1f1672391a09ac8d70ef902b63218b38813b2a8c34d81350b3101ce056809d00e626ca325caaf05760cfc19c46499a6a2aac6238aa318b616cc44388cb0c7615bc690463f99ee33e40eb82170d0118666958d35126e34fc580460b9cb625aa25ec3a3073e0aec25e46039ad20afa2f6c46d1a5634fa2f4c2c10731175e5568035068a0c4a2d9cc471546316c44386188af715ec556429f85820a7a2d6caad05ca25da2c4c11f167115ee18b8ad9062915d6305852c8a071a6449587550ea513fe25a84b703f10f4e1e98ab289eb2a0c49286ee875f392472d89c9075e39c2265c6e712f9130e36086db0b6507ae0f58af08983290c53143e186be0fc405f83e0897f07dc234c63508d112e631f8b050c9211f62b98de888cb24bc5418a6511ed116631e864888af2aa4312813f05010f7655683f1061d0b1e4398960856f290c4d1427f878a02444fe41f390de1d72069cd4b0f6a3532054c3f915de030201cc0d30caa00e455284bf1552268452180a904fe2a0c32c86530f32223c5518575144d04be0f4879113520922054caa9148600e455288350c4e034c32a84bf09822adc49780a9052a2acc163840b0aea19fc048853f03622aac228826d01c609240f487e1144e0f2c4da85eb094e04bc33840a980722a94667869310022cd44d080d3154619444478ab309e6316c55b892f1dc62aa452188350c4e195425c84bf0982142c55784fd09f22a9c671858f0e22158423680a9154a20d431385a910e2198c4c689b7092102a655a8ecf079e101c22181f31e6a05fc587853f1bd62ab45548627012206c471e83c51c02096405a864d166e347c69686611ac20a24694855f1ada0b3c16f8e7d110e20d45558d3708a22b346b482bf11323834335886b16621a1407180a9188e0f1c725811f0bd62ce409e820303ba391c34681cd056e398434a81e9063a099412443cb955220d43a581cd0405052e3138a430361034e06984bf08ae116455b892f1552290c01c8aa5106a034c5598aad097e12e41fc898d121e24345a687110296261434585fb0796128c57583dd13860f7a22ccaa709fa2aba22bc2c715450f3e08c8b330181091e123830d1ca615a435a43219dc63b6434b8eeb06410f2e552871114ae297c070411394ae28ba070caa508221f6a069c039154a034c41a8aa881a72acc01c8aa508ae146425d84b905f6116c55486270b5a290c3a584bf02262abc0698039154a115c28c84bb09720bec22d8aa91486189c3a583cb0e2212fc55b892f01c2149451389b5012e0f3a070c4c1097e12e455b84fd0796115c5548a430c4e00e455287110a16116454180e088b31c4444880e082272a8c0648295022603242ba4113822624bc55b40d380722a944d083cb111e034c153445795662abc554879115561e640f484c108ae130425f84b9156e13f4554879903d2290c3138039154a26841e587110a16034c153888f01c1115e551818784da032412440e1955a061c05f83f10496038418741878d66061c1eb832504062d2428740d39552290c3138039154a26841e58711097212fc4dc8097051e034c1e786730877179c44743d78bd60d6634e85fa830f061c33941139486189c25f8a270fc226d41ac811309d50f3e3138aad01a61acc3978203030f061c4c643cb954e13f455743718f421bd2069caad10c60fc4069830e86b30dc41ac8af2809b2a9438889e700990d661f48aac864b0a4455382030bea1622190cf030ded08e6064857482972a943b486c90bad044e0898aa4822f2adc55289890d962b140a58252822717ac3ec867c81ab1b3c4a64097954a1db42f584a6807300e4559406f9552189c0cf8673022615ea01ecce301aa2a9a01cc4bf007a00e41c68aae807300f401c806f156a045c04b8aae839f044c33b40978982025c0e78a3f124a12ec25c84bf02ba11942078aa7156e299c3748aa909fe189c0f983c9128a29d455d41cf897e2a0c2ba86be822f00f401c806f156a28fc4928aa3022e2abc2608097097612e425f850b02ba11945538ab708761ba442c8a67155206a44e78627022227cc5838576822f28fc4928a8311da2ada04bc791155100e601e806f156a12fc2608aab022e114441d8039046a073c04b88af052a0c8204bc06f007a2ad451f8aab022e130411c8aa30eca09b41248097155d0c862798aa284732abc25f803d022e130455584511552073c0378ab5107600e411a84f310e2101c0f9c0c101222a720e7c4b90976045c01e84c1155611445548627107600e42d6806f156a293c4ff84bf033e2abc55a8a3f097e13041c68ab7039e2a8c3b2826d012e09220e7cab5147e2494398887302d626d44f289e108d628c201ccaaf00de00f45558aa90f36237401c8627097e2ad455184f310e222bc51f8aad080e280c060849080732abc08b8aab11ba2a8c25c84bf098227fc01e845110762aa4313819f0d3a2a44553825704ba01bc55a8a3f124a12ec285838d155a2b6c19280c10ce600e418783e9124606c40e781f2822f2a0c0378ab5007a12fc55781170f322aa208bc117080e))) (q (q (ReplayFast.packedGroup 6 0x189c521835f156e24bc53281a3155e101c17289af07821ee41ef865513fa237c46c842d0b9e233c2e345dd86be2ab4553850b0f921772467c14f0945219e4958ed71dde3bac7808efd06eb149c1ba45dd95462adc5558a6d0dd218e442881a9138a17744738aaf1642101c251842d0caa0f0242ec1e715a11f263498aac8f73235455789fd05ca0f7a2e4c87d10e617223cfc2f907bd1d965558a6d0c722144374879e8e9f280459a47499c422ce2349c35f090114be0598d548a2b21741d14513940638f2277c7b91565138e25184f30cf102c634988850162311a236c46d000a24d40eb4375880a145c201858505b6110416440ab815614ea062c13d0d690036062800c82af055c578432f95060ada0a9caa91486138c2e2815302ee13ba119c4070e9e110a10fcb510465053641d88c4816715bc69b40a99dee3be422684b7096a144a01bcab7125e00dc5418aa914861e6415b8ab3104e189c1af85e30b422abc0598aac8137041c4ec40998e921df2045c6cd029a134a039cd4b1a9a087c04c403795662a94556832f09c237ac6688259016a193459b8d1f1a5a19846b082890cd22aa452180731a6e2aac7298f09155e3804203857305ca19bc01b85d7188e189c4428a01166a22cc6b682cf110638347118b310d0a39f45018e3d1c96397c34880a9155a2abc5018e3d1cfa2a9427082e5006e311c4428a01166a34a469f85d70ae6101c7008d611bd6394c2ae81e706be110c568809b0116033c3d9829d12ea184c4ae8375053e233c6b4863b0efa0afc296811d023e23745048b39075e04a435d83230f561112054cf350eca078c3e4851503620a7405483df06ba1df228acdeb19a2096405a864d166e34b433082890cd238045568aaf0ae619bc623888514022cd44598d6d059e220c7068e2316621a147258e5f0d2234dc6948d3f1556316c3d985150c2635a415f852e8f93217c0b280c6888b0b6422247659cfa37ac6688259016a193459b8d2d0cc2358414486691c022ab455785730cde1a14623888514022cd46948d3f154a2b4450187b31c7a184c4ae8e4b1ad2397c15f86910a5f047c59c8e470d76396c49d82d90a5e259c1d78e7111ba23a43d543b9907219da1bacaad1a9635342a987c9043e15ec0fc84bd06ea0ee2197cab7155201cc5568ee31a3e3c2455a8ecd090a2acc1978ab3156e2ad42428ecd1552290c0398ee31a3e394c7848764865f3cd419783f1017e0f4c1728aae865f37ac6688259016a193459b8d2d0cc2358414486691a6e2aac7298c47110a280459a88b31a5235b469f82cf11060cba3d9cc4719a22a945518c5b110e032a3a9cad1019212040f281e30cae25540638292865f39f45568aaf1c0215cc5018e0d0cde38f4711844b16620cbc7258b391cbe047c34882bf0d2a35a434c8d550ea6352c6a687b31e02087c4338eee8ecb37ac6b08cd104b202d459b8d2d154a2aac0f38ad10d26280459a88b31ada0b3c4418d371a5234fc62d8aa306be39f43268661051219a45568aaf1c02101c2b982e5033626bc706866f07be311c71e8e23053a189c443844b166206c40658e4b0a2a184c72f8d690d220afc34a811f0d322ce472386bb1cb624ec4958eef0ec923a62968ad50c751d967808527080a100c3e684410b0a145c77e8eeb1dae259c1d78e7111ba14b431d8d4b1a9a1ecc10f85708dfb055c0f542258dfa136a10dcaad05ca086c11285530ec9233e0b08165119e2552464cd371aaa257446481dc8a2b34dc6688aa51aaa25743d9851501951afe6a58d4d03ba088c10f85648aa7352c6a68223043e0d221dcc3b90b7501ce55b8aa900e62a0c26043e1918e3bba0cdc40705ca0f820a0c65f0ca62b9c1e040b38c4e209c20382e51406154c1e083df0cbe0a740a04073956e2aa4521853f0f22394c552850b01662abc037caad09c22aa43138ab306be101c17287c31406026c1e0829d019a033c32a81b112ea23a40378549053e20ec3be895504a20474039819a89031afc55940b395521e445218ab50df22adc68f856f1ac214fc2608a7f14fa3b3455b84850c4e2acc1af8e7d1bd6334412c80b50c9a2cdc6968661051219a45568ee3154a3c245578e01080e15cc17287c30166280c1e0866f07be311c5008e3d0192195414e8b3508962a8c62d81b11a52221c25180cb0abe19dc33c86111ada20c46aa82cf1ad2220c15f8e0d023e21ac59c8b311c9a391c72f8e5b0d221aec34a893b0d3224ac7778f010a4e101420187cd0882161428b8efd1dd63b5c4b38e710ab604f44f08983108e1202474c1f103de0b2c4ba88ce89971e3426548dd9bd62ab45578e010ae61162467c353053d23263e5846c912b263c41f41cf839e19ca448caa719ca07142b64337817e0cda43dce090fcd0ef67338e69076b0ed41de8ac090cf15c450248639ada0b3a42fcab307bb102c064829307810cae1df832a806f2ab401b83dc895309f425489da90bb0144017c02f1271216e6808b3490b3275c5bf89d290af11fc2708a4713b520a649288c8900315c435a47f58ace33e23f3ce1f16711f6e521879d144d1ee617287b88fb3158423647c9809e01641ce47c395660d7c2a9c55315650be617c8ab283b3399c73487ab077a0ed40ec47b593b22da44ee47898816030c1e045039cea1a5449d85028ed311b469547659366) (ReplayFast.packedGroup 6 0x6a439e820285930b6c164478d8aba0d4c29c46c195521fbc3c686c10bc11dd63ba8aa8816718a4059806e8f9f0a2c46c83a2847308e4559407781e601da3e6c77d089d111649d84448f93208c33b479582ce27fa3c7ca5d0cc91e2e44c8e0c8f1339cc19147758c4e209c0a847738f021762398c611023d187643888d285ff1ba40d442d385a60bfa268c61d092111b623684d08dfb1dcc3ba8ac282ab2aa43ca882702a91b6e07585608db3388c31b46ad82b221e2349c78b15191a167308e748b23030c2c8446d9a6e2aac464846d12b919a63fa8cf68ccf3bdc4328ef888872acc20384428b6f1b342db4013802a004c5044233956608ca1b8c82b06e1130e499879509851936559898485bf199c16f428985120b7a201c6670cd10b6e20182da85a7100c169464996621a1231dcb311c9918de5988e4a856b0ad459b40b5816a2cda167cd6f059d17f66818b348ad72adc537856b15550f2e0d883ca833f067c77b45c98f122aca22bc4571561170653886d887b30f64559412f8f3204ba273c4e7165916f607d88808b5b07a445a45a585f2226a130c83b04c1099e41c82668b3f1a4c559458588721bf2265c921099503a63c680e88a5f186c3c7452d8b3e2ad2281cac5156d13c623f8a60855b012c15642b385160aca1d7c3af0fd100360b2800c890f1cc4296444190da3be21fbcab713121b6c562415b85de056a1bbc90f12b50afe465852c82b7056c58a429d93223be20a3c1470d9a16f2133c90f0b49086e1b5836f12ea1bf2016c02d156e00dc2328aa883d72c9418941ad9aaa18a20cfcef9089a1ab44c88486823f14bc56640af921a2272055c3670de61724101409b87ee1b5a045ca830dad01de55180f900ed01be2fe82be805b2a9408f8159006e2acc016806f01562aac4ff406f956e00b4497803714ca3cd45598deb155a2a9408f81591ac23b8c2b48cd104b202d459b864d0a163c24623888514022cd46978661051219a4037826b1552347c3ad885303d222d469b88b315a21cfc133883b04ba35b455187b30caa0b3c5668613110635a415f8df3151e383c598866b0d0a06b4270809b156e29944978aa9148628bc53f86270bba022c0cf82e5155d026e7678aaf155a138473e8deb0a1213c42d6821b015e18ec230852d0a62246459c8e4d013506b60378ab7005a24bc01b8a6515662a94554875b03d22b444298d371a3e110455740ab90a62aa204dc68d0f72140a045caa9156e299434d869d07da24b42e7887d0116128a037c02d006e2aac4298aa8805b2acc5568aa5023e0564037825b017e0cdc12681ef03e206b4445802d06ed01be55b892f15662ab4552811f02b200dc285806f04d6079c42e844f04a2099c55180cd019e1954554883b04ba189c04d84e112ea07ac3be888b06de141c0cf882d05161a74055829d07d2290c584836c81372a94559811f02b201bc227885d154609ac55481e704a220ec3138d1f0caa00dc2858ab514a2026c69b8441155d02ae556857b01560f7a220cdeb1ac2334412c80b50c9a2cdc623888514022cd46978661051219a43d98d2b0abe35b41678883159a35a415f8df31c1e19ac5478b310d0a184c55b8ab5090a3b3473e8ab3155a2a9408f8ee3006e15a4784850909e2086c31d852d0a62246459c8e4d0d1a1ee434a8e750d3224ec4958eef1e02149c20284030f9a11042c285171dfa3bac76b89671ce22374289409b95522adc53686370b82253456281a90b8e1b34363894310fe128c0fb867b0212026a037caa9023e2acc01b87cf0c922a945578aab14861e440374649955a2a940ac81c51ac21924139824903de07c44458b1506de0f042078aae8c932adc6f58c47110a280459a8aab19a2096405a8b371a5e34d46a187c51ada0b3c441864d0cc20a243348aad0ad22a8c3d987650c3233946b48649057e14b46f9853112322a3c7078b39166219ac72686850d1a1f223e7cdeb1ac2311c4428a01166a2aac6688259016a2cdc6978d351a861f146b682cf11062adc01b864d0cc20a243348ab3155a2a9408f81c50ad2032455187b30eca18646728d690c920afc2968df30a6224645478e0f16722cc43358e4d0d0a1a343e48aaf1556290c3c8806e8f9339f47668695155e2adc55a84851dc61a647668e7d155a15a478487b91cea24ec4958eef1e02149c20284030f9a11042c285171dfa3bac76b89671ce22374289ce490a261ac23dcce610a26391a2e0c7d50f9e08ea27dc6310b8111ce3728472826f2a8c25184fb026d0f6617283d88e63347c465466d86aa26ba2eeca7d147628ba23cca710eb5047e559811f017e11e4557411f823e2aa223cc4ef1559047e2858037154e2acc2ee87b91bd635846688259016a193459b8c47110a280459a8d2f0cc20a243348f35156e24bc5328aad0ad22a94784875b10a6290c31381e9034634dc4598a2f1ada29f453f8ad3059e39f45518c5b0f662abc4418887159a0b942b98a030cda35a471e82bf089637cc5478b311c961a3423c8d1f023e15ec14e89fd11be235446c842d0b9e171c32a814f0e7e0db413885f50585047e5568ce3154e154c19f8e01023e18fc25c8b391c8e39843588e751ce224ec3984479956e1a7c25186a10dbe11e456247b99556214c55445dd95522acc55b892f006e2ab45538aa50a1617740f38ad11546)) (q (ReplayFast.packedGroup 6 0x269e49789a69403033c149864d0ef927fe54186d315562bec55b44978582125a08dc11b162527ce0b38251155220ec4f6c6271199200e6728aa7188e221c57e456799f233dc6a58d4d01a6200c2b342ff85fe2ada4efc0d313bd1d7e4ba81f506a61936152829e87e3193445788b1124a0fc43af8a1b0a310fc64578ab313860be428c8a71021a04245578aad080e0fc214ac0c905290fc61ef83f107f21cba326caad13da2a8c326851893df101c557464d8c9a2acc17688af138629c432885e70e5e27ec1ef8407155d27b64e18941155d27ae48e8af893bf15bc0ee8aab00062b540fc49dd956a246c24649d7954e17d43b6835a881b09bc27c840c8f072a9c0db8adf03710ca63c183290395272e38889c9925e27dc4ed47158e2a2ada4dbc925136d09e65548a430c4e178a13bcaa5156a1b3c4f386fb04ee09e24e2c2fd06ba00ea4ddc1ef14f526de520883c935311241b749a595660bd422149a383ea163453d499386be296237dcab50d9e279c37d499184e22144108498f94ca269c5b68a2490eb19ec315cadd1559041620481048c2f157425e42b7911e0ada2cdc6170c56166a01ec8850079032e43a80cb154926364fd83de8b932acc14985c8930b27f4158830e92ef2ac407780fb06ce22a42df48a3955a0b9c57142b5856a33dc05a825919a2333c5868cf8868f2abc5568347114502ce0598aa883432d9c0d0406f823e01ba16ac7a113d5047e16a811e91ef0b5447b425b802a096a4a4c799129124864908ab491932324553487b90f62aba22dc65308b5004e00780128ff70b9c3fd4335866a2aba336c66d15651a4e424869290af135442b44659152119241eca2d16f6289a161c2c315450dde41e837688d322ac23442bd857a399a48cc91910cd1fd63fa874e92db079c4cb401b8036005c0e5401d804200740e541a5827606942ed495b84e2212410447c98d3e1f22440c7bf0f09071e55381c711011856556803512b50cce30a8332831f063c55245d3956e2ad44c485d30b8925a636f84a292c31044114405f80be2a824aecaa90d9e29c441a8a4e92b70d1438047d9947228ca198c331035e01fc02e877c807b00f43ec494f80fe0ce24a6c3490671252e0db80251571245e555826b122d0ce6557833915be0cea15cc9e708410a8615082b8849f20ec415824e92932a0c3cb40b79dfa3cd405b47398b1a1ce21f1c3eb07c628da15ece690fba0af222ec45d156d25163cc8a411459250e1f482a306f91be65548a410df106ce02081b28b532a9441a85a892832acc17a891e927309b43df824891032a9c0b984fd04d606d40db8041110100960db8025035d24de09d81ae926b249457f486790ce1d3a491ca9f005e0e12412ca4114511c6e554879915521b3c412871a92431b3c52085ae892f2abc20c849715be0ce224cc167132e2b0424c84e88ceb17ec33d867504820fe41be491f96462aca48cc85b0b1e1d3a3eccce3154e2a94667858f0fb1117649989f708b923de08f860291d31a643f448db9ce6259a468c79911a1153e46d8aa883d7153c0f548cf955a135400b801915d9232e0fc87eb80aa1faa464c1bd025a06da34bc05903f10dd67718ed91dd61a5c781837484b70ba414f40579076096c339403f80ae00fc1cf47c783ea0ba4461899c87032a9c0ac87c686ff2ac41c0837e8fd72ac402c83810fd5219e3238aa719ca33b443348b59a5222cc6a287c4900b04ec374820881ab2aa441a80d48fd7016402a837e807719541e44033806600ec1e442dd85ca2ab208fc8850c8e33b442d8d2b05ba047c55447a789aa2ab2316caa3081e03243d345d38292174a059c56d01650afe69b82be8883110477b43338c5a166a0ebcaaf06662cac19c41cb99ee33e40eb8aa50b1e2a9c40281ca8a8b1df43df854089bf137c2a2479386aa2962317ca670c5e1faa385c26d0f7e1cfa2c5c58b05ea2aca2c5ca830f26162c554870b127a10c421982b70faa2aca385c79309fa05cc55684cd098d116e425870a80d701ac22d458b8f2610bc27e8173098e1334556440d881a155c2c5479395522ad441286270f250bc61ae82f09137023c168487b867e21ea2aacab513ce246c2aa488988961a221bbc9ed06ed220609681f88f8f28dc0db4555956a1b2c4c484da84f709ec2aa46258c4a1f1a43dc2bb0675187648f861c8ec72434208443b90e21232210cab50de616bc4e3842084f31d8c2d740fd88761cba061c4070092023413c80c301f910562b1841490f31e64521877085870b445ab82c290db20ac4ef46d182e6131a0e5c1cb03f1049e45486d08027046c0938012897f0a2c2ea435786ae12fa433c7f510cb218442d482d94a20a6a411c5e70bf515562aa84149013012c02485828ff713540ae47f58c1e216c3fd85fc8fd3394c1d786bb12ce0c8c433429d853a3bda19ac041068a0cd2398cd1f1a521cc4554477194562e0c51347158b9e2d8421a44458c6e397c73a84448bdf388c32445b38b660fd6570856f15510b5e16b8714805b00e40164169819209cc0b44107820e223a09cc993154d04465538aab156e1ba40888559027217ba178c2f1053d06865558851156e1ba40d083f4866f2acc3b8833687eb20242ac42db95562adc5338aa70dd20fd44448111027304e416d47d58efa0e3239ecaaf1c0215cc43d42db8b8a) (ReplayFast.packedGroup 6 0x17c408809904f9017e0908a83156603245518797002e2ad44db82310cbe08dc12180bf012602ac0a38ab106aa2ab41f483df08322adc413893d0d2627544ed8aaf0a160e9c4c5805f0586012c085821d0b4a07dc44f861b08aa19ec08782ac813318d42ce405f955e2aac5588aad07d20d5455380c9154602fc0908827002e2ad4121823f046e197c118808f0c6a0264555821500ba017c0fb851b0a96088c4bf40998efa01e403f822d013225fc09682830af60c9c0da422d955a06bc10483270a3608b418a428395620674141853d124508b656e8674844713941c0414795662ac41aa8aad07d20f7c20c80c9154624f4121823f046e197c11880010efa017404f869313b6142c0d7804b05a2023c294805e813f017402d8ab315620d5455683e907be10645538aa310221c5c2ce825f154a06640478639009606fc4bd805f155606bc04f851b0aae13943f5853b0a8e0aa42bd40ab81922a8c00b8ab5156e05ac05f8121104e24f432f84690b2a17ec487890d0156051c21f8841151a0a14438827c828f2ad4528846909b6169c363887106ae09f408489d48157005c55a847f13ce088c5524093956e05ac3cb893d156a1a6c34e869f0d42024c3798a51056e27944f0889d075629742e587f30ffa128c055834d12f20d1c0a3851f1149024e55886a10d3e1a7434d87971566209c49e8ab5156e1bcc0b5809308fe279c44e8aa5155a08b45248a5d07d220f43c985c30636128c43e89790b9e2abc09d850b074e262c1c040938d3a1a6c55a8ab70f2e2a9c1b9869d0d362ad4520809286e7128c366893086372ad452486cd0ffa11ba0b5ca6b109e27d42d14093956a2adc3798ab1156624f441e816b0b5e1bec1aa8aad0562049455283e903320f7c2bd81bd0126248c204853c856f2ad452889c7152e136a142cab514a2271c3138aa30b4e1d0421f8137021e1bcc3fc84fa813304ec02e8929013101860508383010e09041be851b0412083c030869684272ac41aa8243047e08dc11882a305521df402d805d00be23140cb82130a3601b44654223955a02fc121865f04622c642fd807912ae139a10ec97d083e24da090cab3155a0b9455740538a160a12015c73d1c8d005e00b80cd1565005e00b81211566033c029802a833f2aa456686931a6d014e55788a91562280c556402b956e2a0c4ba893d131e2aa2011c9f7163d005e00b87991551005e0908243046e2acc0648aa3156e005c40887170e422a945538023037a2abc3c1813b00ba04b43be8aab07220004319827c80472acc00b8717154a1c843948727019e0484066897515062adc49e8243046e08c4557840700a62abc5538aa5019a04841218237046207043848783005601743be8023129d014e0cf8aaf12ea2a0c49e805315622a0c15b8aa8833f2aac2cb8ab114062ab2029c407154e25d449e834b01020dec2b585510ac60e84255807f057607d40fc805d0f060f8c26f841d07be28dc029831b0439005e55980bf0192316c55180cf024203344ba8ee3156e1634121823f046e197c1188373002e1ecc1118c47110a191c05a800b110e00a448c8d2f0cc234ac2af8a671a6e2b3416782df14ae297c6688aa51cfa2a0c79a8f091ca624f45568deb09c2220c22d8a4d118a06443d58add033e2ab45018aae833f38f45548797104e23e43138ce510ea243c34e846b033e15fc4f08ecf00de11da22dcaad1562280c557422382422acc06680cf12ea2a0c49e84ab15622ab45018aae8103101c37a4017846208dc11f824302422acc06680cf0b1a03245518373002e007c541845b154e2abc20382bb0bfe2ab200bcab301922a8c05f80cf024203344ba8a8308b62a9c1b88231046e08fc121858d06e62adc49e865f010201743be8023052601fc1118017155e101c19c83491559088e5558a8303f2021428e8aae81032a0c22d837110560204285802504462ab2040c37115060204420882b1432109c55682f908fe27a44f1822314162ac4255846b087a24342ca8aa88bff2abc172894c8a3b101c46b83a10ad60dec2558ab084471bc455581f9010a088c02a820904f22304278c56b0a390dce541837306e2116c5558aa7025a1bc40368783155d0dce55b8373154e25245544373954a2a0c49e837308fe13c44e488c915561a4c55440818e2e21b2011c081004607d22b2c9f10b9d076e56a856503b904865598aad02420b945574121955e04840ed8aac87b7133427e84c6814321d4050421b95ba1ccc0c841b3954e07040d941db94062ac2090c243047e08dc118812115460f6c5594157899a00e4263412193fe08fc0908ab3019e076c5548949154e055c3be8949154e086c55685ff0a0d13ee34d88f509f513060cc8aac83b72aac0ed8a67156d076e55581211552090c11f84c114f604ec0ed82d5156d13064ff8ab3019a033c39842d5904e2a0c16a88af09811cc6556875f155d18a608785fa894b2afc55641218242252455441218242033c5594121847e090c4ff8a07154e04845578a07154e12945548799154a20ac11f82430b42049431486d306e22aaa314caad14022aca090c12106e22a92090caab0f1a0484369406f8196347c30988850fea1cc4554862900de034c0ee80050395281e3138aa8940b101c1ef49ff955a293455980c91546090c11f8aaf140227fc55389491551))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac41bd81f9007e0dfa012c017156a260c55982370486014c28580ab154e027c4fa893d002e2ad401785290369001604d893d000a17345598aad031e2a9c541809b127a005c55a8243047e08dc1188a67155600945578aad140500965588a3f155e101c172806d0a160094198887b15521e6441386270a3216845528125024213040fc819d011501b60028428804b2a9c54181b3066a2a9417c84c5126900165598223155a026c0c78213033e017c00b8243047e08dc32f80c9155e2a8c09d8aa7150624f455a8783080e0b940db8aab01161bc427b806d045a276c25d8147004a252c10e8081000a1a7434d8ab10406052426d422d90221c5c4048aa50c96151a111caad15662abc00b8ab513ce2a9404d818f0426067c09d8aa7150624f4121823f046e1e0c20381bd036e022c2a382bb0bfd06de49e8714833f04ec5538243046e142c4f889f500a625c404f80ab156600be32f823f15462abc11b8243036e2a9c541893d00be005c55a819f04462abc20381b710920b74555808b0de201b44a584bd057600ba111c583011e08241ce83710c662a9436a8aa905aa2ac210ecaa304be0b44047895a833f24f42998363033d084e04d893d002e2ad429481b5950615ac4a28aa8805f00bc19d419f954628bc51287d9101e097a0c7cab301922a8c4a48aa88137026c5538ab301922a8c4a48aa882ab262436f84288137026c55941038a1613f4213409b955a033c00b8ab5048608fc0aa8a3f01360d7c1498363033e063a04dcaaf02aa005c55a823f00be28fc1728103154a101c121823107be0f941f7809b156e03245518017156a05544928a83147e23b445882d51551026e555818f0efa026c17882c106120c2c1d081930a8e0eec0288563146d067e5418828831f2aac3698aa9024a23ec3cc86270f790556557840715620d2c4d7412d8ad615745164121825a06f43c1410381922a8c05f8aaf080e005c32f8aad02062ac41a589ae82072ad455b891b1056279c51f83d70e36108204dc0cd019e1df444582930541022e555808504122aa42b5855d128901563788aa5124a2a0c393885700d2022c3788aab010a015402c820902aa13c41bf4099824a063a045c1f9006a07040c9406980d201b40cb405f80be2abc5568a028057380444c8e0d0cd621ac22586371cbe1a4434a86991cea24ec4958eef1e02149c20282d30cfa145c77e8eeb1dae259c738802b1cb5017e02f80f915622adc00b8ab50cbe2acc05f80c90242022a02fc05f01922aca02fcab100be0d9c00b8ab5156e197c55980bf01322ac455a8a3f15622ad445489bc8133080c04c880f102a1b5a04ccaa3156a2ab4558862309462acc55b8aaf080e0b9451f8103156222b42df887115061b5c04d88070131040e1ef83f90b2a2aa204ccaa3094604dc08185fa80bf017c55180c91565017e02f8aab0c72212404c87a10bbd026602f8a691555017e00b8ab5156e246c5418a6500be1c9c39483cd11a22aa202fcaaf15662a0c00b8ab5156e246c0118aa71312017c00b8ab5013234dc3d086f88133005c55a81b5156e246c0118aa713ce2a940e28cd11c022abc556857319ca0ad40058ab3017e311c44288671a5e19846f580c918b62a8c4018d2b0abe100c3378a83033e0b3c4418e0d1c4619244438f090432090c11b80611be61cf431d8213002e2ad40da8ab71236008c55389e7154a07146688ab301922a8c4438c5b017e311c5568aaf14ca33944c48ee31e122a243ef821902023b3412182370cbe26b473e87b907ee140c348813b0d2a026434c82bd1cea24ec4958eef1e02149c20282d30cfa145c77e8eeb1dae259c738851311ba347c2ba421393a6142c0d982bd0d1a07140648c5b017e311c5568aaf1dc62a2400b8ab50fbe3b3473e87b90d2a39d434c893b12563bbc7808527080a0b4c33e85171dfa3bac76b89671ce2144c46e8d1f0ae9017e1098ab701f603cc02f8017048608fc10e86d3024a24c4554421d955a0b940678ab714ca005c55a898900be1df40e88ab1147e049c26d874106de052415882c50b99084e55289211551074655682e507d20d4415186eb135e0c7c2bd41b5955e017c00b8ab5048606d455682e7098e135c26a8aa50d962adc07d80f312622aa2011c023156d06d628584fd156e120c5534147809604ec3ab892680bf017c554412195461a74079880f100e18a409b41178c4613ea04ccab70156000c2e7850310fe2abc090878303820744552882b13ce1c5c44689db022e179c40e8815013207da090caa310962c7c3ab81368157142c4fb802481332a8c43e820309460264199405f8f32017a04fc04b0a161d640d740938b4e2d742d8402b9be600aa03cc6cf0e8d018668f80b280bf005c55a8ab3019e033402f849b156e290453281c880bf2acc0648aa30242209c00b8ab5048608fc11b865f04622a0c3cb89b7012602ac02f847f13ce01e430d8061013e119c13e4061802e2ad454189b7156608c411b824302420324551809301562ac41aa805f155a0fa41ef847f13ce1a4c1cb80608133238c470859c80f302fc121865f046221d4050819100f2255a030cab1155a0fa41aa80bf104e090c11f82370cbe08c4109831704d2018202fc017156a2a0c4db8ab30462197c11b8243024203245518797012602ac5588355155a0fa41ef8419028e) (q (ReplayFast.packedGroup 6 0x15746b081350ebe021455a8ecd0cd2121411688e8815b2a9c672826b02b20714356844f024223dc41d8aa91a3e03340a38627112219242d0815103a204942b880ad0d1218ec72f8e7512760b6455b8ee3047e25d455a8ecd090a24ac35280b8847f2acc55784070da61df409a82c1010a17fc55642379552189c2a7423382a6138a118c669090d08b624388dc83372acc557819b155908a61148ab3155a0b945574229955e2acc5118b79116222bc4e184070f860f7c01d83f90425087610e8aae844715b40e8421d955a2acc0cd8ab305ca101c4e1803b13862acc1728407154a288c5bc88b1115e0f7c1fc8213955220d4313872f0f7616820f8c8830126112c3448e0d1c4611120e8c3f5057d058e0b189a2838f1c3c55b419d9266254206bc7491c0218f205cc0ad017101d603a8ab2817323743f44075833a02e406b85370a5614d417c81ef038e22dc4478ab1080e08cc1ef80750ef9071e0f38aab155214dc17c891f033a14bc551407580ea0a7a0cec5370a5614d429281e905f2079c0f881ef123e2aac5548aa3080e08cc3e1803b07be033c3be83f900020b0414f81c705622a940e88ab1039220343138a43026a0e8c5108a1509b2023c282890504262a8c5548aab05f2296c36085590946080c428810f154e06741808aac842707dc55681090ebe213427141c9956222a4406410f833e043c16841c78002072417c8109021a2ab456481c683930e1c55b41c7906a1cbc3398ab10482250a018c1f500621f1a0dcc7a5095906de4c18228836b0bb426341af85ce05cc1ed419f908619e20cec497155d066634f883113d9063e43a83108313040454541839cce240473441479c02051a0afcaa513ce094a0a7c40707e60f120a4ce01155e024c337847d1105051e44c8e0d10d504b6205835d0791042e5538ce30b1e016a083c8b510c5040e5538159024103de0af814f0bb502ae4618540802f06c409f8818800b00145018aac800b005c55a8ab71566246c558800513860d7c1978aa8800b2acc05f80c915462adc1218017000a106455a8ab1147e2ab411882e507be0fe432f80ab13ca278407b86870d361a7423586f302062ad423f8ab7123621cc1a6852d043623e4554410384062aa4541891b104e23e43cc88d10986041c41040f7956602fc5588aad000a106417283df07f2197c2ca8aa881572acc05f80c915462adc00b800508322ad45588a3f12362ab417283df07f2197c4e38aa90b2a1f4c251403d807a184a04fc5f50dd9014e2d280530565026e69b8d3e812719ac7008e0c811707d41a985e8810f22142b0408188da180a02dcced10b500860498ab4803f2abc00f802100b501fe0f386ac80db059c064812f1551017e551840b01ed016655a86cd02ee1ff43fb889d0b5d014642288551585013e0278059073d00be67b8cf90ef61e04561400595660324551800512922aa2002caaf00a22aac55b8005002e2acc0648aa915462a0c5338ab5123a23443498183005d01563c3832880a32acc557805f080e014455b8017156a24745538005051608dc541871713ce0b740818339082a01542038aa70b162ac41a583a107be021c1d683eb038d01564ed896512422aa2028c00500aa2acc5538aaf00be157411b8243154a0484145840706be01442ff8aac80bb101c43d4055846e090c5538aa5155e04845548a83156e005c55a891d154e0014145805f0f3229044f5812d13862abc5568ab3080e015202dc4070bfd00be13e88b1005e2ac202ac0510bfd014e29188a0800b001455b403f93ee27e2017ca031559009627b8434800b0094533800512c615ac00b8ab5130e26240c7809b005e2abc55982f915562a9c541893d002e2ad412182370192101c55184a3007e012c19884bb00aa2a942c98aad154a017c2038aab127a005c55a8243047e08dc118864b00a6016c02e81990116151a029c4070efa04d403f80850bfd00fe064805f047e197c10e82d100ba00fa017c02514ce00144b1856b031e026c557802f01922aca017c017156a13d45528aab130e2624541805f047e08dc32f8aa3094600bc02e8053098a12ec036804b05a2023c09a8ab280db2ab411b8243154e048420d8081010a151c1a482bb00da2aca040c05f026a2aca029ca8300be005c55a865f10b22044029402f84120874047804b0b3a249c017406d880e0cf2029c59d156600fe0478134805f204442c4025802e2ad404d818f000a00942e8813b007e13d45528053130e26245538a83127a017c121823f046e197c01780c9156500be55184a3043a012c55681af037212ec0e081bd10b21ed43a18811102e1ca449f859d156628c40e4808f1326223c290802f080e2aba017c083005d00fe01f8ab280ab279c213403f819a033c04d8017156a015424d803e80ab026c0c7800500a62ab45578a031562101c00b8ab51312261c0648aa71546128c0128a83127a090c11f82370cbe08c402a89451551015617c893d0a66174409d821d0096042c3258055101e1e84409859c80ab04ec51f8a831462062444788b10dce01544f384a880a7005c55a8a83013624f42948945155100fe541893d128a2aa2012c017156a2a0c49e80250a5225145544025804a0174557850b002e2ad44c3898900be090c11b865f1566033406484070efa1f04551833111ae128c025889a805f) (ReplayFast.packedGroup 6 0x1f4120883b01b60f1c0a8899e80fb0cbc126407b85ea10c4219877d080e0f240a7826b154e037412d826504e20fe4120824305ea10c4219877d071a036455b83610e0e0a4c1e189f7078e18ac55685b507de012c417824107860f1c2f58ab1155201ec521880d00fa06c4275826304062c6c24784510e6a09820a7c2f5086210cc3be8407029e036c12a870707a9053e17a8407086210cc3be825b04862adc1e483f904821df412783c7155a18ac55882f5071a0d8438387c704922a9c425870d0ca627dc0a783250fae06c212dc43108661df420382f5047e0a4c1e44131840620642f581310d6e16e2121ca03155908fe2038aa3011a011438f423585ea13f436840d9899a2ab2061c1e7069d012621784c6808709cc1b0835d118603241af8ab7125e0d2c558836300860cbc554404386be2adc1a58ab106c60d740248231049a2aa441d8a430a7e2aac3df81e301860a5c17b804301b20f4c1fc82338c4e18ac1e3416b82d6216c2fe8a55010d08c60648273049108b668f8aa9157a06742b78d370ded026641d80988453080c37982c6843b2a8c62d88870c19086e37b88610325017655782e500b907c62a383b1076e28da0edcab114a216fa0ecc587103103ae0cd88b281ab2aa43138a5101a90226231806b0111029e075885b0bfa295436d40a58cba029204ac00b0336198445980a68053025401441d59c4a18da0e9ce250c75074671286488127226404941b99132383a0d4c883012506866ab82ce833b355c30140b5816a34b20cdc0b51a5d002e05a800a8197032c30841938196184a0c4c0cb1a5505ae442860e823f221432340eb81d6183a030c11f00c1057617383da82ab0ba43af40b3823e02ca051c0a3156504b60968ab2828f142413d4135824a086a090c155156d0446171864c820f10e44dd40d3938a2aca05ec8b1037102e6540816a8163229c30e40ad81e60622052c6610149029e4318288814b041c14440a385da127a04ac0eb0c8d0196069801b0f0e076a029c0b5001634bc330402b83b2074c0ea83bc8027004c551859f1559004e55780131566001416e844280272ab455989c300a608740158159002608541148a2311522abc203844307be0334067877d0ebe0b0455a8339046a0c0418283071076096c0c980650a52145203ac3f91199014e5598aad05ca2aba015c21d0056059c0098215156628545108a231152270c5578407134a0bd406680cf0efa0f7c24d82c100a60bd420381e7081a0e843c680950146029c24c40538f4e0292015c013142a288450e88a9116222bc55380bd156e1174372819d13ee06a40294013942a2884511802b15562adc0908ab7015a3c240158d351556223c5598d610452334412c80b50016087450a8a231cfa22a472988af13860564058874f1a5e19846a187c510c60b7c556859f066e1ecc69584f3002604245578e011bd6101c2b9866d00ea1e7c71e83f9155215bc313819f00ae1a7412882710dc204f468f81f080272aa46b08229043a2acc058874f0056270c0ac88a9115e22c450e8a21111e02b455683370b3e1ecc30c8603155634d46688259016a34bc6a187c510c622640e28ab712a233942d98df5151e1cf431d800b0cc20b7c04986491ca6397c34886bb1cfa24ec16c8ee31e12081409a84850d322abc05c88dd080e0b943368ecd075e0f0471e84e112ce033435788c70ebe3bbc009811d02220dd209ac02b155615bc6b08229043a02c43a789c302b222a445788b1143a28840568aad066e167c3d986190c0634d46688259016a34bc6a187c510c622640e28ab712a233942d98df5151e37ac39e863b0016198416f80930c92394c72f86910d7639f449d82d9110e311c62d81351a3e2c1209ace7d1152394c35d893b1d9e24ac7718eef0d522ad455b8f09075e23a44b38ef71df20dd44cd84b70ae21ad43578e3d14062aba090caa7034221444fb82da82231b143d586b4815b2abc10e81670056223c1028ab3142a288451189a505ea033424d80a509aa2ab2052caab02ba131c553850b03422144088402b911e0814559821d142a28844548b79115e270c2ae885d03ce00ac0b3896d09e62abc20389a5081a0bd41ef80cd093614e41bc80a509aa2ab2052c4e902ba131c553850b007217dc1588aad07ca26cc1fe8aa9014602942e982cd0f9e0e7448885c7011e128c09d89910b3100ae1148cd104b202d410e8ab310ba316c075874f1a5e22a450e819b0f6634ac2af800b0cc2358443182df110e311c78481e70aba223c1028a231cfa394c5bc8aaf029202b45598aaf080e22c450e8a21043a066c0f3888f115e270c556857d07be0fe401586ad10762aa431383c70212254455b402b9566223c45488b1143a288410e819b155a270c5578407115e15f41ef83f90cda38f41e0822910ba1ecc62d80eb0e9e334450a8a231cfa338c5578aad0ae638046b08259016a34bc695855f10c637ac4418e0d1c4618dc005866105be05242258e531cbe1a4406682450afa13cc4438c471e12217462d8205156e3b8c4a889f7021204e44b98d37159a180c2c486bb12760b640908161005625d44dd8aa90276189c0d4823280572abc55685731c0237ac4418e0d1c4618dc0a4844b1ca6397c34885890d7624ec16c8ab51d9a1214474802b11ba1f741184121819a2ab4557885d18b6))) (q (ReplayFast.packedGroup 6 0x8b20a5cd3702962aaa038cdf300e1037e3b480de829f0f3c33b4071837201c20a5cd1f0e9a052a015c6f70055052e11680651579049655882af0a860e12085c0051ac103c6558813f0c4902665548a5104760a0404c85e0813b06c404e820281cf12ac0098a3081372aa468f87911a52026a071c6d910d2075206fcd3f0459019e7298e5a80830704020806681b710bc0ae40c795560d24063834081b303c455140d395c2019424340d187f20fa424840cb9bea14c2061c4d5036902ee5568573155d01ee0b5810b19a101c60ea8e011c1100260048ab2805706b43f2400985ea101c004800501222aa417a8009000a101c1ea8ab7125e00240028ab105ea0e341af832e80132adc0388aa5125e059c66880df01b2101c17a8d610f2a00ac4cb81871546316c00484510f0a20ec12e8aa719c62aa468f807b05ea0024203809080f70f2417a8ab1071a0f3c4068aad02ae10bc31383c7148606c471e8c47080e2adc1b080bb14ce299469b8e5304b205ac0cd88870312157c005866110c60b7c0658193033a024c225835f1e6a18ac77182f5155a37ac2eb88a300fa0c4c2b983e51be601cc31f834308c206e458283bd0db21cf428983af0d1a397c73b832300f6052a05dcf351562189c1e3862b148606c44068a9d1c7a311c0b588870312032c12c819b0abe002c330886305be3b8c51487911cfa34dc0c9819d0126112c5568deb0bae01f4189857302ae37cc039863f068616340dc8b05077a081436c873d0a2639243468a710f7239dc438893b1d9e0b6418e407b85b21a62004c071154a059c0158187132e2adc49780df01b2101c17a80cf01a2033439c858d154e27dc264807b01760d2c06182f302c6046c08e813b1552002409d822703fe080446286ef06f6034a004c25104ba039c0048551074e2b02004ca0b15461bbc53285030b8e0a2c47288e711d60e9454c8009085a021453e83ed01b501ee0388aa50f2a059c06680cf01b20bd42c684c7156200e415884c9156e1ce455389f701a200ac0c38aa3132e24bc06f8407155a0a94155877d02c6046c09d807b14862aa203dc07b07f22d34486890f0c2a0f7c0fc836306be085c3ae83bf155214fc0718aa5023a0ac4553816704e2089c57b81970c560c0c34581250f3a053c340858107f5053e0a785d9009609144e884bf03ad053e2bc89c10be104965538a290fc21dcc21e40e384a20974063889307fe1a8c05f80d102ce27cc12889fb169a20ec0c7407b819a01c455280cf0056059c06c82f50b1a131c5588039155a0a940b1813b0efa047408d82150562132455b8739154e27dc0c38aa3132e037c203807b1552189c54e81c909ba270c457888f07be09142fb83ef061626cc2ed83b5032a15440ef84bc81b713fc1d440d394ca1d541d240c7810a1544110820e80f72ac445884d08057078c0f2802b019e1df42c6829302222ab2015c07b18b62a8c0f381e503c607a40388aa50f2a358455b816701be036420382f508a220ec12b825d01223344623816b1a3e34a444380cb04b2066c45a8863014a3cd45548aa51dc624bc0b3840705ea2ac471e82791486189c1c683cf046e28a40a881b1153a0f1c092895314ce299427584a30c5612947678d371ca6045403e819501a6064c67c8aad1bd6277c0158e7d035a2b843e381a91be614c4671844b0372075439e8b050d12397c7238695063901ee0388aa502ce032403d80c7155901ee17a8657127101c617a807b01c605bc55480db01b201c4071824315620bd42638039029e2ab41528623106a06ac556869b042e033c068877d0f7e0fcc43a811b092506ae1c683cf101905be551823f0192195c49c414f81b201c4071824315620bd4263803902de036c06c807101c6090c55882f5098e00e41588235154e1c4455b89f7125e101c06480cf01a20334551814f07f2243448783df06c60d7414987bf1552290c41a875d07ae07344228b4910aa143c10181ab03c2240c3b089611585073641a8aa7064a07840d38903122210d452f8703027610442fb8163084a049417d85ab14e226e42ea414f81b201c406d80cd01a2033c071824315620bd42638039029e01c4160835d0a0e2ab20a7c1f5042a053c554416f871a0f3c4068aa88297221c5828ee30d5e0b84463814a829f2ac407ec0fd1019052e77783211cfa1ad2071c07102f21c1c071877d0582141c55640e38e0e101c17a83c881bf158c13784f90209036e03d80db05ea02fc20383c90e0e038c22840db85ea02fc1e9407d955a0cfc155831280f7090c55882f5000a0e3455b892f08860cbc5544071886210cc3be82f5048601c41c6842f127a2aa41978ab080e310c403d807111760bd455b8243156210cc3be825b0b1a01f406d8aa713ee0fe41c6840701be09c40b7814f02962aa20b7caa70e220a420a7c45101c620ec55b8ab1029e2a9c38889d6829f080c0b7862b0b6a012c5548a43027e123c396872b06b5037e1218ab11552189c21884330efa01ec03888bb049207a41218ab105ea0e345548a4300fa0fe4228883b039a096c0d88151040620ec07180dd8bd60f1a06dc3f905ea26742c58451155220ec06f823280fb10c4219877d05ea0f4a03dc2f5086210cc3be83d30482096c1218ab105ea10c4219877d071a10bc49e83f900f607a458881e5155222ec52181b108ae) (q (ReplayFast.packedGroup 6 0x2ac452180130c4e2adc22183df019a033c1fc89fd02aa25d440681b1002a041c08e81610276117c02084a3133610a42e287cf142e013a02ec407155a0b941af8aa508860f7c06680cf07f212740aa81cf0c5605840da404f880e2ab41728aa509c20d7c558844307be01043be83f913fa2bd408e814d065501062038aad05ca13841af844307be1df41fc811d094900b61af8ab100262adc4978aa50aba079c4fb8aad156a00b43568aaf003e0b9420383df080e20ec5588a430c4e2ab41fc83f30362015c33b81cf040618ac35180890432013c020402d9ac215745588013154a217455a8ecd0c4e37ac5578407155a0b942b98ce319a2311c08f816b0336221c62d81890016218c16f81a9156e071c242835f1486394c77189f71c7a39f422183df07f227f440681b103320ae4016812b048a07dc09c8d37050201c415f86950d32380402e87e50c7e190c2438e5b11ba07fc357893b15ca0932095cab10c4e0ae452181b1156e071c49789f70f3a181c245808f073a0e6448489010516048427184a3040604ac33b8115035620e4170843d14fe28c212cc6b504d21aba0becaa50e222ac455188350d9e0b542d4825902be18c434d8117121e2434331817d0ede17cc16d842c85c70aa40fb429795c2347c0c9417582ea00a406f8d610009093646d87d1047e093414b42e194822b0c44e88390a210b76138884b0e7d0b6e48a8ac285ab2a944f3871114f10b4641a83d68587138466742c1858a08fc16082d305863bf44b7422384462ac214bc2c105860b4a146c65509e60f3c15c422390e624143ae41fd83fa1f42059c0b3044637d414641b781de0a5a03dcaa90f3206da02dc11f00b601ea0f8cf0303e108fe781823e859f3c0c2a642cd9e0207c2163cf01047d0b1676c8eea837337d40dc42c39e1219fa0fccf0903f10b067848640840317bc10041d183a2080215fc44b040106260c4855e857b1da42af40d781ae3922134c4b9155d05960b28ab284ab0f74559421b90362aa201ec26904a9004610d803c801f003c00842bb93ca144213bcaa50d6620d413b42b9956229443bf42b7956600341b7891e8187059c0614259954a2ac44f38a5104b1076e43881da802f2ac43b18016856b1e443f787e285670bac177854480f320d403c42599562189c147809706d906fe55982e507ca09620c6c18b031a0c3a018c955037e00c2157c0470a890ab63c88824855726142df42a3954a20d4151428388460a0a154c5e70e5d07663b5876f03b108be45887da805300a403d416592aa05940b080cd045d01e63b685eb00f10a8e38c897e83fb1f744b541fb954a2a9c0e28ce51546221c62d8cd11ac2311c68f822283cb07940f181e715661f0452181fb03fa14fc46b87d48543277c1104193988e2a8c62d8887032502466728aa71546221c134404595660324022822e80df2acc064809080c301bc3e58060845f2acc203822e853f02ec36c42819a6e311c0b58c5b159e062414041c78e3a11ca044cab70dd2299c17f8089038d0a5e07f80898f220222144c6a1033d03de36f80f70e890a1e066849a81ef2d2407b85c484e72b842b38486849309cc4618248850b10fc2814283854e07da10fcaab0f22299c10f881e8093059c267803900910226374885101110a0669f808084fb1954329878484f715ac489427986d20dac461823084c7128c4ca826284d3311c62d821d04350996152843102ad098e44a84a280672acc551862d081e00ca023c15905ca011c067883284c31abc77e88db0fa1010e5598043123d06be21781ae84b718ac380425988020f120e5c1cb0441044e51a811284ab311c12a4221988e2a8c62d8220843b311c10e42418fba090212acaa318b6221c01e41bb8376136205bcee31d9e2b9455b8ab50dc602a44b58f011dae3b3c55a8ab71dc602a405b424f8caa0f3a126cefd0ccd090e2ad896a84831bfc0e5412d825a1722110c8871609073676c822080f7047c03d40b79dd6085405b40e794861e4453380e683871efc05541c1956a12344388276837f078c2a041bd838206f40e181bf039908a636789e70451016e02d816a847f3c2429340a79e02153202dc86100b500a60538861005108ee0ea82d2846f1a9c771420f9dae083a119c30d1ce60a1a116c6b91dfd089646386a48443231c778421592561a92107c92b1de1080672f868e83ff397c73b400b801619820fccf350d5507c679a864483ab3cd42fc404f809e2aaa008c01103a906560ca8aa88297052c554401f803e2aba083c161020d038e0718aae831305ac0c440298052216a0efc44b0d1906de5218774825b2acc17e812c81131d443174065823e33b40db860d011201920ebcab514a2271c3798224810b21cc26c404f810a013c38941d5954602342058590800b2abc55980050696101c55682e507d20f7a002caad15062abc55b8ab11566074c2038005078101061a4804103f1007e15d801e83a70d7c1b18878839b185c1d981f0815b35340568d4a836f21940b541b590762bda0d5c9f113c206da0cbcaf702a906563ff86c909a505be532875a824b035c72340df9a6e037a044c18910c21da2035cab512360ae2032cd3f00c900d655a8ab10a86138415783e9024a05bc172806b0692022401a8318831f1f9c0e9416f855e150c54f40e38f16038a032cabd00ca) (ReplayFast.packedGroup 6 0x2a944e18481050201c415f8695090a189c09587a3127608540fc82d303aa0b1c107896b1cb6190c70087e4825717dc328813d0ef21a7442385e50b7102763918651156e24bc4fb8a0d14ae25444ed889d02120a22012cab1156e00b44978a43026e062404e86df156a26243e989e50c4e04ac24a818b1cce00942de88710b82081415889e108fe08646b08c4719a205ac08f809501d6218c6f581a9090a3b3473e8ab315562a9444389f71c7a2ab455782e50bae069c1ae87bf15a20a0403881df0d2a06ac53288d9130106ae7338e530f4624ec10a81f905a607541638ae51dc5069e5598407155a0b941e48199075612f413d83a082572ad455b8a430fa627944c4892f0b7a1b7c48688bf00b204ac52b866483172424480812a83132abc5568ab305ca2ac455a8627156e071c27982b90caa0f3a04ecab7005a2ac45218137004a35846238cd102d6047c04a80eb10c62ad46f581a9090a3b3473e8ab315562a94497888713ee38f4556809d06ba2ccc090890d13f6243c0c480251ac2311c668816b023e02540758863156a37ac0d48ab7005a071c2428ecd1cfa2a945588a43110e38f455685f50bee04f40fb8aaf1c0221c42b983d915961d7414086d906ce1f940ef8e530c861a543d18e5b127625ac0bf4189955e38042b982e507b22b2c06082810db2033c3f287bf0c8604d472982bf1cb61a540ff893b042a07e416981d5058e2b94771417f842a083c0fc814f858e08ea09bc92f14fe297c5174135956e26f41ca8393026e09c442288050509048655b81c71562189c15c804103ee0324102870a813b009455a8aad090201044fd8089155d010655b81c71562290c4fb8627092a0ae40d884e3048a07dc25185f70bca042433b8203013a104c41c883110aa27842c34025956a2acc558802d14862adc49789f70fb6108c327879d14fe29f428087b1011e15ac52b80250dbe1f4c4c489e1107e04ac4868041106e0e6c145812082572ad437e80590b6d01065588627092a19dc48088311139009655b802d1562290c3ce87b114ae15ac32785010b3624bc3ed8a7f1566082c55a8aab19a22a9444389f70c4e3584556804106ba2ccc4aa80e9050204ac2fa81d70de6080c0578aaf08fe0d340d888730d160b9409a80c10eba089c11581a7004904ae7668e7d005a108c7298e3d1ac2311c0b5811f012a03ac4318ab51bd606a403882bf0d2a316c327879d0b3602ec55b8ab114861ec452b856b0a02023c49787db14fa29fc55980e5038e121469b8aab110e2ab455782e5022a2434060802f019e1df43df891719c6121c06586431cb607fc49d821503f20b4c0ea82c715ca3b8a020c02d0f3a2ac452187b10ad62ad40208aae822b2ac43138ab7092a06c4251820309c619dc08a8847107620c40d584511586033c0f687bf14ee097a074c627155a09b456880c90d061c2c405865b029d0106558864f08462acc5218627155a022420383f913fa0f040cc812a805b00b40208ab100262adc559817f06be2aac0b0821f0a5e2acc1af8ab701da2ac455682d1040603a40fb8aaf10de02241fc8a9c82c32acc55686550782101c55740e9955a0aa44fd8089155d01060208013156102be5588627156e2ad448d81d7015e2ac455a8a511236080c0eb8873113a23f426c4041805a010410f8ab680832ab4559835f008219544f783c0808300b4559835f155a167c5528aab1562189c55782e5080e02241e483f9019a033c020852f10a22adc37489f71562189c52880e9057209140fb813b0bee0272020cab512ea055408881610082128c52181b082ff2aac5338a92829b08fc77187d081130224559413b8d3a17d40cf81150ecd00b6027814d156604ec0168ab310ba043a08bcab105a20d9c41a8711156e27dc31384a3040617ec31881170be6179c21687f9122a1d8420882530f6e1b0c3d6875d0e6e11c40fb818113b105f65588a51137a05f20bbc50f16920a420a6c04f005a2acc552885d021f2adc4978ab115660d7c55b89f70c4e2ab40098a4314ca2abc172840707be0fe44fe81b111aa237c46c842d12d2171a02ecab10c4e26f424a86090946235446f810e805b2acc016805d155a0d7c09d86550782101c557413b956e24bc1af8ab1155a004c09c89fb01122aba09ccab1148620d43888ab713ee189c4af82a9153606c4350869f09461b2436f828f13d2278c235842b0b8a05fc0bb8a71053101765598ab7125e0d7c027802d155a01744fd8aaf01130b94502408389c2079c35681590b0a062c3e682b3148901765588a43002620d455b89f70c4e1cbc4af81b10e76128c4e585110dbe29fc50882630b8900b6016804f955a1954559835f0782101c557402d95662a940f38aad005a013c13585850e7e03340678155155d013e552802d10ba2adc497855d13ee338c557804f080e2ab4172835f1562290c0098ab7125e27dc31381c700ba394c71e8cd1188e047c0b5819b110e316c0c4800b1ac2218c16f8ab11bd606a45528e0115960a7c15f8407155a15cc1af8a4300263b8c3ce852f091634dc1408d1f011e1f941ce80830c86088c31f89df1cb60c340ff82330f120f8416c86a7058239f416b405d87be0fe406881b105721d2c4a3824503ee27245638a110212171436f84e2809f013c55886270d3a0172027c407155a0b9455284e106be)))) (q (q (ReplayFast.packedGroup 6 0x33440b5811f01d6218c4438aa51562189c5218aab005e01041408ab3015a00c40dc809501262adc36f80251cfa24bc4fb8e3d155a16ec55785730db201f453288d90b8d01f655682e50ae600b440680f301f6256455284e11c7a394c15f8e010cb2190c72d81ff12760b647298e3d1562175c46e86e30d5e25ac35a80a9044a07347678ee3058101065598aad04da120456880c906ba07a43df865b02a100c669b8cd11ac20a5a017cab1005a290c55b892f0c4e2ab40178a7f14be04dc51688af138622c4557879b14e22544044810907f2068c271402f805e010432a8ab3155a0f3c1728aae805f010432a802f1d9e2a94556802509c239f45598d61188e33440b5811f01d6218c04a8d3715562ac40168a43156e24bc3138e3d155e0b942038657071a09fc1e98165007620340d883ef08a20d8441d825700620f1c68f8ce30c561d34043831300fa37ac04083430aa618fc0d480710dee2b84065812501ca05bc1b688d511be07a409785f505ba0f9a072ce3d1562394c01b82bf1cb61a540ff893b015225ac73383bd071209bc08240778d6204a2020caad00ee270c02089fb01122aba020cd61188e33440b5811f012a03ac4318887154a00b45588077155a270c2408281012600bc7678e7d0c4e01047718ab11152394c71e80f901fe04f44ac88890d2a1a640fc82d303aa0b1c572893b0f4637ac038404189460ee45568aa5156201dc4548ab3004a2abc172838d1dc606642b989c30902394c0178ecf09c2128c0cf862b1bd601f44ef804081771e8c49d8e3d01762b9432182371cb607e44b582d30fa208fc0ea4077805e3b3c0128e7d156635846238cd102d6047c0758863012a2aac5528ab1005a2adc4438e3d155a03a448689fb121e37ac0d48115050201c40728e530ad2077c34a8aaf0ae60b9430a8ee31c021f94321868512762b9411b81f905a6075403b82c681cb38f455880e91bd635846238cd102d6047c0758863110e2a945558ab3022a0a040388095035227ec0178ecf004a39f40168ab7155a2abc17282bf0c2a1a54771812101de3804072412992d602a6107823703f20b4c0a681d480ef02a4220884500ed048609e80a90f461a6449d81f915ca053a08acaad15a2032440583ce81d32acc5558aa5156200b45218ab7125e189c0d885bb094603a4729816f11aa237c0f48ad1085903a65568ab10c4e290c0d884a3033e37ac3158069106220e40178ecf154a00942708ab315562abc2b982e500fa3b8c4ef8753008335846238cd102d6047c04a80eb10c606a473e8d37154a00b44438e3d15622adc1408071057e1a540208e5b0c860a5c06540e59bd602ec71e8acb0db20afc34a87e50c86396c0ff893b1dc62b9411b81f905a60754163823f03fa08f2034c1b1096101060ff893b15ca08dc0fc82d303aa0b1c11f829d04861f42017cab315622adc3138aad038e00bc328865509e6223c15c89fb155e0b941e9402f956200b40208ab7038e121473e8d61188e33440b5811f01d6218c04a8aa5110e189c71e8aad005e22a444789c31ca612046f58281035201c415f8aaf0ae602241fc812b1dc61e8c49d82d90d3207e416981d5058e0f844b58e5b0c8638043f2402f956200bc020ca7d13ca099a017cdeb00822adc01681c7090a2a94556802509c239f45598d61188e33440b5811f01d6218c04a8d3715562ac4521892f110e38f410580e511621f6c211879d14fa394c28087b10b3637ac047856b14ae02ec0d48aaf05ca235c4aa80e918b60a0403882bf022a24341e7802f019e1df477187bf122e338c24380cb0c86396c0ff893b05b21a640fc82d303aa0b1c1f0896b0ae204a4104820d044e01a208acab10c4e06c43bb811480832adc01681c7090a39f45598aab19a22a945588a43125e221c4fb8d61155a2abc2b982e5008224344fd83cf01120f64067835d18b60a043df812110e21d7470081891ca60d9c2fa8134831338f43f286431ac2311c668816b023e03ac4318071154a3b8c04a81a915620afc72d81ff12760b6434c81f905a6075416383e112d6062473341219c7a35846238cd102d6047c075886300e2033c555835d0f7e2a947718c5b012a06a455b8485125e221c4fb8ab103ee17dc09a8e53057e38043f286431cb607fc49d82d90d3207e416981d5058e0f844b58e67031239a2020cab3155a0104090800d002a217a0c4c7dd0712242c3348d61188e33440b5811f01d6218c038809503520afc771835d0fca190c72d81ff031224ec1c582d91cce1a644b581f907c2053a0c4cd61188e33440b5811f012a03ac43181a915961b6415f81ff12760b6469b8aab019e1df477187bf122e1a6467181f9090e0b4c22c81d50d5e0b1c46d83e0804b35846238cd102d6047c04a80eb10c600b45588ab7156a00946f581a91152394c4e184851d9a39f45528a43125e221c71e8aad09020a0403882bf0d2a06242de88b91cd21e8c49d821503f20b4c0ea82c7041e25ac72d8aaf1bd62ab42b986431c021f920c4c02513862ab40c489fb01122aba0c4c02d15622adc55a81c7004a223c32888b1115e290c4978627031220e415d4189831229fc52f8a2d12a2042427186730f5e0d320c4cab1004a00b45578aad0ae63b3473e88a91ca638f46b08c4719a205ac08f809501d6218c55b8ab5038e223c6f581a9110e) (q (ReplayFast.packedGroup 6 0x3ac4318aa7155609ac04a8d371ca639f471e8aad154a33440e280871a3e037c0498023006e07ec6f58071057e01447298e3d1ac2311c0038ce500b6047c04a80eb10c62a9c55281c519a2021c06f809300e20afc5568aab006e07ec68f8d371cfa2ac455b848500963b8a028cecf155e040c77186951ca638f45588ab70196012c77b8ef9133615c405d404b9ca6032c0928e5b03fe24ec16c869903f20b4c0ea82c707c225ac46d8e671cd21bfc357890505410116729896b11b6399c73486ff0d5e24144ef8268806f056455980c90902056c1ae89388047008c4fd8ab3155a0d7c0448aae80472ac40098007154e2a94555815904d60f445568ab3019e03340118007154e2a94555807f10762ac4313815904d60f4432a81cf155a167c0fd8d61188e339402d811f012a03ac43181c519a2021c06f80931a3e34dc7298e7d1c7a294414d81b11bd600dc0ee80710442032c15f86af01ae396c77181ff11b624ec1f082d90d4e0b0435a8aaf03661b8a011cab50b0a055455740079562015c5218ab7000e2a8c5568ab30192008c29f86048047001c5518ab301922ab430280071546008c4fd8aad07b22aba011cab10c4e015c52181b10b762a7455b8137000e008c0408ab315460324555826d01b2012c02f808d106a1c444fb8aad09020d741b0807d14fa076402281e915a202745588627148606c42dd8835156e02ac287813101de04fc028848e813b104c25385ab03021eea022cab7026e01143d8407d826e24bc38889f7139628bc51389e90ad607a40ec807c811f0fe4154408195662a8c0648aab04da0364025808d1562290c55b892f0e2227dc3138aad11621f6c3ce813714fa1ec42b58a57008a24341e78411101601f2022cab315462ab455b856b14fa0324555826d01b2012c046871113ee2ac42dd81b103b201f40f1880b008a2aba03ecaab04da08240d2818680cf1b3c0af4057800e2a8c2cf8aac80a320d436487330286080a011caa500462abc5598aad000e2a8c0068ab1156e0b94016c0c914860e3429f8aab0cae1c2a011c0071546167c556400795622adc5568023071e2abc00388af1386223c55984f3080e0b944c682a8800f2adc4fb80230e22001c0bb8ab1043e1b2408080f3155e20d45218627155a00b44fd8040805b2ac40118835000e1b2455b821f13ee1c440bb802d155e0e3c31383c7153a179c0fb818108261cec5568ab7071e20d45588627078e179c0fb8ab305ca000431580510caa05840b883610385014655b892f0271010655982e507a602241ae802f84d6033c3be87bf0266225c269402d9486187a003caaf004600b4556800713f62acc172802f1386101c1ef402f956200b45218023156e2abc003802f1c0214fc5568ab305ca27ec2b98deb110e38f46b08c47023e0f6462d802901d60254431866f15961b640208655079d01065588e3d05a204f40ef8ab105a22adc5218137000e39f4487890d106a1c4449789f70c4e01042fb84890bce17ec345869b094611d403582291d9e1a540288ab313f62ab41728e7d156e24bc30a8ee30242394c5328a7280a3038452b81131206172c51489b10f5a21da020cab105a204f45218ab7071e39f449781f7008203fc437844d0eba23c472987a312760b641148ecf042a07e416981d5058e2b94771404195622adc521838f05a204f400389fb155a0f6462d86270e2220d4700853f155604dc73e890f121a15cc6f5858f110e27dc71e8c470946080c020821710ea2ac42fd81f715662ab404482e507a6033c149835d0f7e04f473e8ab7125e1cec39a816513b21ea40c0870109c21854771897706920284729811b0f46114c49d8ecf05b20482020cccf022e05d472987e50f46190c49d8e5b05b225ac0548ecf13ce1b3c35e815f0ed610fa01fc43b156900be55b802d1562290c29f8aab155a2abc011800715660b9473e89fb0ae637ac2c7892f110e38f46b08c47023e108c327879d1ca60b4428087b10b3602241ec83cf027a023c2b5835d18b6033c3be80290f7e03ac04a891710c6338c0d4821d1112037c03887a312760b6470087e50c86396c4b580a904523b3a003cab7071e20d43888ab1148624bc31383c70bd6179c447813703622a742dd8069040613cc47f89070302143430081d9158601440034023956200b45218ab7125e27dc3138aad00461ba429f8851017a299c3c881b7115e270c5598245155e0b94203808900760fe409d802f0406054a017ca67125e13b401f81e10375009637187ab0d3a048c2524023804a00bc0568e7d156635846238cd102d6047c0758863012a2aac5528ab1005a290c44386271c7a010414080310126015c6f580cb024a01c45578ab113f603cc07d8959156e24bc71e8aad05ca185437181df0d0a3b8c49d82d90d3207e416981d5058e2b941f08ecf12d6008c0334057805e2aac5528ab1005a290c55b892f13ee189c03e885514fe297c09b8a2d115e22c40f4879b048a17044a884f302121d1402b86ac80fb35846238cd102d6047c0758863110e2a945588627005a290c555802f00820a0455980ad006206e404a809301e603ec4ac8ab70dbe39f44fb8e3d155a01f445488af1162394c2e08deb0196049403881d11cb607fc49d82d9155e0b941c681991dc61a640fc82d303aa0b1c5728ecf013a24b203ecd61188e) (ReplayFast.packedGroup 6 0x1fb43f880ae800f2ab455982e506be110c03a808880032abc0058007154e0084559800f156222a45218ab7125e29945568aaf05ca002c41a8007154e189c5558023154600cc064840f123e09fc07a80c111e600940b781370bba07a40b48249000211e42f382a90ce20434300847a804b079c13c4023956e24bc558800f004e001c559800b155e2aac5538023004a333c44388a9155a0b946b0803700863b3c73e8ab10ad238f46238ce500b6047c04a80eb10c637ac0d48aa71a6e2aac62d806500e2077c34a8aad0ae638043f286430d0a24ec054896b0d6223740698d1f0121009e003800b155e2a9c0118aab03ce09ac5588a43155a2acc17288350c4e0064221855d032a0334067821102660552012c423154e09ac55b8a65155a0b940ac89a1004a05bc0f485ad0e7e061432a878302660abc00082a508f2023c0c6402582b22ab42c28083089e0abc1fc865500020b8a011cab1156e24bc0174015956a294455b891b106a0704035864f05a1002e558800f0ad238f40038ce5188e3344043805b023e066c5538aa5038a0af40058d6110c60b7c00a885301be024c5568aaf0ae62acc55b804705ca00b40fd81b90db2077c73e8deb0196190c342893b05b23b8c01188dd1d9e01da011cab10ad238f46728c47010e016c08f819b154e071415e800b10c60b7c42980df012606e436c81df156e12146f580cb0c861a1449d82d90d3207e416981d5058e0f844b588dd0d6100565578aa5000e2a9c556802515462ac40078007154e2a945578ab7125e005436e8a7f14fa2acc55888a914862adc4978a65155a011c17286270b3e0d7c2038443011200ec06683f913fa066447788f311b20eac4f88023156a22743e9805c802b2acc0078007154e2a945578159155609ac42e83d100fe25b40818aa30caa097441d8aab03ce09ac5598ab114862adc55682e50c4e0d7c0a380190112031c1fc81c9002a07aa012cab305ca056411881ef056d008e0aa8725020d005623f84e10fa5003e0038aa7002a003c5578021955a2acc1728ab701da20d4558862714860ad40218aa3003214fc45789c3111e13cc047808880332acc2038aad05ca2ac41af8013011200ec1fc8068801f00542b78e531cfa2acc623811f000e339402d819b154e2ac43138e3d1ac22adc5568aa519a207140ac8087057a218c0078d350bda2af4011892f1486039c53f8a7d0a7e270c2408aa318b607ec443821f03722abc2b982e5080e02241c686d900760fe40cc802100321e8c012893b0c86182c73e8aa7154a07146238ce500b6047c0cd8cd1010e0af40058d6110c60b7c2f68abd012607ec0dc8aad0ae61b6415f832d156e02a47678485044a07e416981d5058e0f8477140219c7a001c5538aa5038a311c672805b023e066c6688087057a002c6b0886305be17b455e809303721b6415f8ab1156e24bc3138ab51d9a1a540108d61188e2a940e28cd11a3e02ca010c6431cb607fc49d802712d639a425781831172227401040259ac2311c6728aa7154a07146688d1f0165006655684e1004a00642b840219356008201fc6af1001009e55a8ecd090a05fa011cab3155e2ab41728443019a394c71e8007154e2a940e28c4719ca016c08f819b19a2021c15e800b1ac2218c16f80150ade003c69a85ed157a024c2cf81fb037215cc36c82bf06be02241fc84070076011c55181591cfa2ac43138ab71486004c10f80690362128c41d849d0c5637ac06586431cb607fc49d82d91dc6065c55281c519a2358455b8ab51d9a121410a8ae5049a1abc68f8220801f001c5538aa502b200545598ab10c4e2adc556826b125e2abc1728407008e0794128883b04ba008c52180e714ce1e4429f8a7f14fa178c4e1800f0fda1fcc044803b07f2073c33b85770d422a5427684750ac9008e2038aa704d605641af855d07a2051c06681bd0f06081c099808a802b2adc4978aad15662ac40118aaf05ca101c00a89c3011200ec1fc82a91342223a00acab1000e2a9c555826b155a003c0118015005e394c71e8d61188e339402d811f012a03ac4318deb0352221c69b8ab3155e0b940218c5b00ca01c415f8e7d006e3b3c34a804113f60f3c0448655019a033c1ae82d1118607d43df825102661e0c0c28ccf1a3e00fc2a986bf004e1c02020ce531c7a3584623800719ca016c08f809501d6218c0118ab1155a2a9c555800f1bd606a44438d3715662abc172804318b6019403882bf1cfa005401b8ecf0d2a00bc2b98a43106a189c1e3880d036218ac2f58e01003e1f9402a86431cb607fc49d80a912d6236c37186af068a237418982c3090d00fe7298ce501222b8406581251cb607fc49d80a912d6236c3ee86ff03961aba01bcaad15660b945588a43106a2aac0078627156e1b3c01b89fb079e19541688041020203fc1144037906a2ac431383c70572179c025402f948620d455b8ab50aaa1bec01f84a300961944411400f95662a8c007802f03c60952017cab31546003c118816d04a90056011883515562acc0038aa71562189c556859f06be2a8c01b8ab51486004c55782e5080e0224221803b07f2033406782d100d206c40aa86c9002a00ba01bcab306be008c5588aad155e0b94203808900760fe415480368097189c4ae40379562008c313801305722572011cd61188e001c672805b023e))) (q (q (ReplayFast.packedGroup 6 0x15cc2ba8659031e080473e8ab314062ac471e80350c8609a472d86af03fe00643c482d9002637ac1234013801e073402c8ee28007311c08f8c5b1546221c014819b1a3e22d40298d370e9a338c10e801103420b7c0a48aab154e39f45598aa9155a2abc2b98e01001e394c0008ab7000620d41c7858f14062ac471e80351486189c0a58deb01c61f9415f86431cb607fc49d82d90096004c00b8aa315522abc5568a031562189c5218ab3000200d455b838f106a2aac17386cf07e2134c035801b00920134151805512ba0514019401b956620d40078aaf155a280c5588627009638f473e8e530f561afc4b58ae111ba1abc35a81cd00b23b8a00bcab51d9e3b8c57280610092333c02289bf139e273453f8a7d136a01640bb82a7048e223c02e401395462acc0018aa9106a003c5538aaf155a280c55886270096394c7008e3d188e316c44380291a3e34dc3a6811f033622d4671821d0022068401a814b01c615cc6f587e50c86396c0ff805305be052415f8e7d12760b642c78ab7071e2aac0098aa315522abc556800f14062ac43138a431566000401a8ab7071e20d455582e7123a1b3c1f8837709a61284089806b14be0b4400b803f004e006a01fcaaf155a280c71e8e7d001e394c3d586bf12d62b8446e86af0d6a01b2009cecf1dc62b9405b8049199e011402f871113ee004c46e8177007d01863d586bf12d62b8402c88dd15ad01265568aaf068a2ac43138a43156601241b1802680972ab40008aaf05ce17ac1eb824f078d009e556800105ce135446785d70562034200dc71100cd000e623811f18b62a8c44380290336347c45a80531a6e1d34671821d0022068416f8149154e39f45598aa9155a2abc2b98e01001e394c55b8aa519a201845018ab11c7a038c15f803504e619643218e5b03fe006449d82d900962ab45578ab7154e2a9400d8aa31552311c62d8a031562221c7008ab3006a334473e8d371c7a338c729857300c2347c10e801104e619643218e5b003200a43a6811f033622d40d080e303fe24ec02982df02920afc16c89f7004e000c55b800f123a2aa45578aad14062ac43138e3d0002135473e82e71ca6233c2eb88dd07f220b43578a1b141a3b8c0a983e1018a0162013ce01188e338c62d8d371546221c5538cd100c200a468f874d023e066c45a821d002206845578aad140638f40718e530f561e8c02982df02920afc73e893b05b22ac45528aa90ae609cc32c86431cb6006455b8485044a1eac0078aaf155a280c71e8e7d1ca6237435786b5039a009c771404b956a3b3c1078ee3046e01643e881f105a607541678efd1dee3be44cc84b5133618fc4ef857104b100d65548ab10c4e290c5568001155e0b9c6b0810b00f6194c413838d079e01a200dc0770036394c7008c4719c6316c69b8aa3110e2a9c66880610052347c3a6811f033622d410e801103422abc556800f1552280c71e80e30ae62a9455b8ab3125e2ac401a8d6104e619643218e5b03fe014c16f8149057e39f449d82d9003201d40368571015a37ac02540778f5601d67298e01188e338c62d8d371546221c5538cd100c200a468f874d023e066c45a821d002206845578aad001e2aa45018e3d01c615cc5528ab7156624bc55880351ac209cc32c86431cb607fc02982df02920afc73e893b05b2006403686b511ba1aba036c1cd00263b8a035cab10c4e0a32032c00104ca2ab201ac00f045e00d201ccab1156a28fc41a86cf007204bc078405f988e316c0c980d280b72ab400084cd15522ac431382e7046a10cc218877d079e016c3c2405d812e2ab400082e7154a35342a984b309d6005c1fc825b094d016e0f483ca80270b1435381f100260b22028c16711021514099805080b31a9c013405780022adc55682ed00da0a543b84051819e03343df816280932acc2038835155a0004176862709aa022401d89fb01fa07aa01acab703a6003c55b8aad028221e44138799115e1c1200ccd1f00322aa2013c2c503e20b4c009c1d5059e3bf4009822c804317ac028401992d60904022401392de3b3a007c001155a167c551801300322abc0d78a03004e269455883f90caa1acc0078aa88033004c0008ab3155a2a9455787fb134a011c1434013955a167c5518ab7154e2aa44fb8013106a1c440bb8aaf14062ac43138a430031004e0008013156a10bc55684cd15660d7c1768aa502ce030c5578027134a008401a84c909f2033c3be8049059604741858549163a0642009c001155e269432a8aad004e0fe4501859f00262ac455b8aa30d662a9c4fb871102ee2aa402aca3f156e2474168822880731b3c55b89e70e2201e44984013955a2acc0008aa5155e280c01389a515620fe406680cf0936030c01c8aa914a2004c14d40518d3a19ea000c001155100ae3d181ff1cce39a43ee8e5b121619a40158642809738f45588c471546316c4438246808317941ac4025956200dc5bb8ab1156a294455b891b0172189c4138595039e18843e4802509461a840eb86f300b21e3c44e4037956e2ad448d80b91562189c4138595039e18843e484950d42075c479889c8067076c558402d956223c40f9402795660d7c044402595622944042400180020012007cab705a2003a000c001155a280c557402381960492010c43706ca0442007cab514a201aa005c7ef0fe6) (ReplayFast.packedGroup 5 0x15a471e8c47154a33441398ee300461a1449d8ae50d4e03dc0018ab11152290c55b8a650f6224bc0008ab3155a0b9c0d18ee302ce01943b2846503d2265c73e85691c7a004c158815708661df40df873f049609bc12e8461059a0b4c0ea80a71dfa1f444b588dd0d61004e0008ab700062ac44548a43134e27344978a650c4e25dc469820308f2179413a40119562000c010800d90ea0032007c00301ba0db2002caa9154e0012005c00315622aa40058aa7115205f2005c001155e2a9c0058aa31552273455b891b155a000417389f709aa000c58f8003156e2ac40588a510c4e108c45481c703ee09d431585e5001b0d9c155400b95522a9c5588003156e049c002400982320092002c0031546013c0874003955e00140018001155a105c173806e800b2abc0018aad00020b9c021800515522ac455b8a6714861e440018aad00022abc173800f156e2acc14a892f145100165558001000a00245574005956e00140078a6715662ac455a891d155e000c556800105ce0a541568aa8800b2a9c558800500022acc557800312821c1c1ae80c91556003c55a8a3f155a003402b8a8312710016552800115662abc00189410e0e105c55680a307f20b9c14a80c900722aa2001caa915462ab40008aaf05ce003c55b8ab3080e000c27e8a0302e62ac44978a430c4e00145338791017a039c51489c3115e0e341ef803b019e03341fc806304262ad4552821b09aa273c53f89b50996271c44784e30c5617940058098800b2aa45578aad000600145018ab10c4e290c0008ab3156e0b9c0b9892f15462aac0088835009600bc0ae805b00ca10cc3ea40119ca63804623811f18b62a8c44380290336347c45a8aa9000600146b0886315662ab400f8001155e13f41738335155601cc69b874d157a1e2c2b980a50cde280c71e80e304022ac473e800f156e2a9402380310cb23b8c3218e5b03fe24ec16c8011156a3b342428ae5042a0b3416981d511ba09840534011800205cc032805080072a8c0018aa710a22adc3748aa9001e06dc3c88a67155e2acc2038aad00020b9c50189f7125e2ac452186271452270c1ef803b07f20bfc0a984a30406027c0cf400399c608745538e7d1566311c08f8c5b1546221c014819b1a3e22d45548053155a2abc2b98e01001e394c5558d370e9a00440d082df0292000c10c8ad5035a004c6678cd1106a280c5588e3d006a189c02580e3057e2b846f588dd027a00ac01186af0d6a24ec72d88db039a0b6402c8ee2802734dc6718aab00062b5400e8e531c02311c62d8aa3110e00a468f874d023e066c45a821d002206840d6878b00a60b7c0a48aad155e)) (q (ReplayFast.packedGroup 4 0x2acc556800105da08e4002caa9154600140038001155e13f455682e700062ac44548a43156e29940b986271566214c3d889a708ca24bc55581e90b5a26d44e6878504fa20ec06780cd00c62ad401789c70fa602c4552847909aa01040054007955200040028173155a2abc06d8ab515662a8c1768ab1000e00345588003115622b44538ab7000205cc55680db156a246c52881e704fa003c00081e704fa05cc55680db05da0024001400f954a09dc45e89dc801b2aac06a8aa50ff6111c224877d0885001e5548001000a05cc5568aaf01b62ad45598aa305da2ac4007800102e62ab406d8ab31562189c0068aa5106a005434d8006801f2aac06a8aa50ff6111c224877d0885003600081e704fa05cc55680db05da000c3fd8047088e11244d485450efa046401b400b9562000c251800c80131fec0238447089215143be8008800b00045598e7d00062ac400288a91552290c5518ab714ca2ab40058ab5099a3b3c55782e719c62a9c623811f1a3e02d44438c5b005222d42b486271c7a27dc42984650f62269c69b8d6101361e6c4e789cd007a0294431819d012637ac03881df0d2a004c41a828302ee00b400784a3049e0042009c00315462ac45538ab71152290c5328deb0002269c4e784651ac2214c69b892f13ee39f4671888718b6) (ReplayFast.packedGroup 1 0x8aaf156602fc2778aac80032abc0008a03155900065548005000e2ac40008aad15660324001817b02f204b2001c003156e24bc097816e800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080004005000000000002000000004000040008000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080004005000000000002000000004000040008000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080004005000000000002000000004000040008000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 87, 102, 122, 157, 204, 206, 218, 235, 243] 0x8080004005000000000002000000004000040008000000810000000000000 hsat ?_ (by rfl)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
