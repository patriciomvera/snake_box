import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22a453889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe3bc678af)) (.fork (leaf 0x340580a012223846010) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12589a)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be36c6789f)) (.fork (leaf 0xf61cc3583b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbcd722e2)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2844e88d) (leaf 0x159eac556))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12c828)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1d439835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1a233c668cb)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722644a889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1288a0)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19623445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x15a29416825)) (.fork (leaf 0x1822844f89d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1005f93f0)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62b45588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2744a815) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdfdb836e)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x20220430841) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc4581300)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xba1540e815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfadee25c)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x85)) (.fork (leaf 0x17627c4d893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xeb5cf252)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19e27c4888f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x123816)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x20230440841)) (.fork (leaf 0x1c62cc51883) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x105e04406)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c63857)) (.fork (leaf 0xde1ac3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e2b45588b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc0d7a2f2)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12d8aa)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da3ac728e3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x110a1f)) (.fork (leaf 0x17627c4e89b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe7dc8250)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d632c5586b)) (.fork (leaf 0x19a2744888d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x122814)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c48821) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1035ff260)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 15 7 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1181d9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x148689510))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15224444809) (leaf 0x13e84c))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12f82e)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb7d68236)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x6704e)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xeedd63aa)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1da3946686d)) (.fork (leaf 0x14224447889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x124818)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2b452825) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x109e0c264)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1da1b42682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d22e454889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023c4768d1)) (.fork (leaf 0x1a625c49883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdc5b124a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x102a03) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11d88a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf4de2258)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d42a835) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe6dc6250)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15a2744688b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb214424809) (leaf 0xcdd94242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f899) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1025fd260)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39833) (leaf 0x13583a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62ec578ab) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba372)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14624c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc658523e)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e27c4d897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfbdf03de)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e42c839) (leaf 0x139842))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xed5d3254)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x151872))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x1328b4)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110619268))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144681286))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdedb624c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc2d7e23c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf8dea25a)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc33857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb1d5c2b6)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1b62744d893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe95cb252)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2744680d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd1d9c244)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227448821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x131832)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ba354668c5)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe3dc037e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1922a444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc9d8c240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xf616c1d81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xff5f725e)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb9d6c236)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x79072)) (.fork (leaf 0x17a2744d81d) (leaf 0x149862))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf0dda256)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xf61cc35863)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x10ae0e264)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b42682d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d22a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x114a27)) (.fork (leaf 0x16625449883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdbdb024a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c6789f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbdd742e6)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2f45089d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf3de0258)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ea1d439835) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1be36c678cb)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722844c889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe65c5250)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de3b47586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x121892)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xde19c17827)) (.fork (leaf 0x14227c4e821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1308b0)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 15 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec39863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62bc558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b9370)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11f80e)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4d897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xfb5ef3dc)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb4d62234)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x87)) (.fork (leaf 0x17627c4d88b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12a8a4)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x106e06262)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae34c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e2b45582b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x12681c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d639471863)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11e80c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x19222424809)) (.fork (leaf 0x1ba2744681d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf7de825a)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23746d89d)) (.fork (leaf 0xee1cc33837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb0d5a2b2)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x13e2744d81b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x129822)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd0d9a244)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844f821) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x103e00260)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x114621440))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x117197) (leaf 0x14968b288))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe35bf37c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15226444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x120810)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfedf625e)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb8d6a236)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x72064)) (.fork (leaf 0x17a2744d895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12b8a6)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14224446889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd7da8248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x20238440861)) (.fork (leaf 0x16e2a4538a3) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x10a60d264)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be3646b857)) (.fork (leaf 0xe21bc3582f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de33c5788f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a626c49883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdcdb224a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023846e8a1)) (.fork (leaf 0x1021f43d875) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbfd782ee)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x18620c21803)) (.fork (leaf 0x17a2744a81d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf5de4258)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39857) (leaf 0x13783e))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1be36c6b8d3)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023e4748d9)) (.fork (leaf 0x13e2744d893) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe75c7250)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d638c6586b)) (.fork (leaf 0x19a2b44688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xced96242)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822844f891) (leaf 0x14e86c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x102dfe260)) (leaf 0x10e1d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1e61cc29833) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1d62bc5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18628c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc758723e)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xee15c1b817)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x10218428821) (leaf 0xfcdf225c)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb6d66234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xee5d5254)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10960b264)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2744c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x2022043e841) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc357f2fc)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x420740c815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12e82c)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62744d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xea5cd252)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15e2444788b) (leaf 0x140850))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd259d338)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf61cc1d833)) (.fork (leaf 0x16629c51883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x105603262)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21d439835) (leaf 0x13683c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3946a8c5)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x14585a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe45c1380)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d239464869)) (.fork (leaf 0x13623445883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcad8e240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e899) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xffdf825e)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x125643274))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbbd702de)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2844e895) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf1ddc256)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a228448889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd9dac248)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x133836)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1da1b43584d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622a452889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de33c5786f)) (.fork (leaf 0x12e25449883) (leaf 0x142854))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdb5af24a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x126645274))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbd5732e4)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12c8a8)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xea1cc2a835) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba36c668cb)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe5dc4250)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1131e9)) (.fork (leaf 0x15626c45883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x121812)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f89d) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x130830)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc39853) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762bc558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2644b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe05b924c)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x12622c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x13a2540e815)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x160eba572))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xfb5ef25c)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb4561234)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7)) (.fork (leaf 0x1b627c4d893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12a824)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x123896)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xba15426845)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x106605262)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee3646b857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2644a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc157b2f4)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x15222414809)) (.fork (leaf 0x17a2744681d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf75e725a)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1cc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc728e3)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe7dc838e)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x122894)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f821) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1035ff3fc)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be3746d85b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe35bf24e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19224444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc8589310)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb8569236)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x6a054)) (.fork (leaf 0x1422744d895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12b826)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da3945686d)) (.fork (leaf 0x1a224447889) (leaf 0x141852))) (.fork (.fork (leaf 0xc214426811) (leaf 0x124898)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xf61cc2d853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x109e0c416)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21bc35867) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16626c49883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdc5b1360)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x10a17b) (leaf 0x128649276))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbf57723a)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x14620c11803)) (.fork (leaf 0x13a2544681d) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf55e3258)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc6a8d3)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe6dc638a)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19a2744688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xce595242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x14227c4c821) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1025fd3f8)) (leaf 0x3a03c0700d119832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x1358ba))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12781e)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x18624c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc6d8623e)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfc5f13e0)) (leaf 0x1de37c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3546689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1398c2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb6565234)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x5b036)) (.fork (leaf 0x17627c4d81b) (leaf 0x148860))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xeddd4254)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd5da4246)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x108e0a264)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61d439863) (leaf 0x110619430))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762b45588b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2744c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0xea15429845) (leaf 0xdf5b724c)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2022043f841) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10210418821) (leaf 0xc357f23c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xda1341680d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf95eb25a)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1dc33837) (leaf 0x138840))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb255d2b8)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762744d88b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe9dcc252)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2b44680d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd1d9c336)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16629451883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1318b2)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da394668c5)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe45c124e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23a472869)) (.fork (leaf 0x11e23445883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1422741081d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba56d236)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2844e895) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf15db256)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16228448889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd95ab248)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023c440871)) (.fork (leaf 0x16e2bc53827) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10ae0e41a)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b42682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22c454889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c4778d1)) (.fork (leaf 0x16625c49883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdbdb035e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11d80a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x11620c05803)) (.fork (leaf 0x17a2844e81d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf45e1258)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d42a835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de3ac678cb)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe65c5388)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19a2444688b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcd593242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844f899) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x101dfc260)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762bc5588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe0dba24c)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x11f88e)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x10915f) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021e43b839) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb5563234)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x4e01c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xecdd2254)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x107607262)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021c428831) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12689c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x11e88c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf85e925a)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1cc2b837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb155b2b4)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762744d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1298a2)) (leaf 0x1181c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2744680d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd159b244)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x103e003fe)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17a2b45582d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe3dc024e)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23a472869)) (.fork (leaf 0x19226444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x120890)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfedf63ea)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13a844))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb956b236)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x73066)) (.fork (leaf 0x13a26c4681d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf05d9256)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc758af)) (.fork (leaf 0x16224446889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd85a9248)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10a60d418)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe1bc35867) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762bc568ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1a62cc49883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdcdb2362)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc05792f0)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12222408809)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12d82a)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc33857) (leaf 0x1378be))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d88b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe75c738c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d638c5586b)) (.fork (leaf 0x15a2744888d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcf597242)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c22844f891) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x102dfe3fa)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1141d9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe2dbe24e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13224444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc758730c)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c868))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfcdf23e2)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11b806)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x6604c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xee5d53a8)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1da394668ad)) (.fork (leaf 0x12223c46889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd65a5348)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x10960b414)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762b45582b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145683286))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdfdb824c)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac71863)) (.fork (leaf 0x20220438841) (leaf 0x12d653278))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc3d802fe)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x7a0d40e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12e8ac)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xee19c2b837) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xeadce252)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15e27c4888f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd2d9e33a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1662ac51883) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x105e04262)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1be35c678c7)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422644a889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x128820)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d239454869)) (.fork (leaf 0x15623445883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4e891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xffdf83ee)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf61cc3585b) (leaf 0x125643484))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbc5712e0)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744a81d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf25dd256)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a22c448889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12581a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a453889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1338b6)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21444c244c18b46259a25fc2d1076112f607a80f7077512ee4b58225138e088225cc7b712e112de15582e4896b0c1418083b08967259c1c884b180d60352257ce271c6d10fe21f8c74895b10fc63944ab887e31c2254c43f18dd129e21f8c6c883f107c5c644a5883e2e2a251c41f1711128620f8b86893f107c5c2442988522dfa24ec42916f9126e2148b7a892f10a45bc449588522dda215c42b16c1124e2158b5e892310ac5ae448d88562d6a244c42b16b1120e0058b50890310cc57d447f88662be223bc43315ed11be2198af488db080c56c442d885a2b22234c42d158d10be2178aba886b10bc55c4423955610d42118a9c88cf10d454c445792ca1d4222ac9650a65114e3a1897488a321145228848889b1f9443c88428897199c5068664888b15a43764443861e0ec2220c5cd0b9e261221fcc69000231aa21ec89b113a0ee221dc96f05ca0154176443985f20d1c158833e88632b4456980798a4201e44b9408d8a6202344b5442b96aa0fbc5ab442996e62dd409cc5fb12d604e44bb442596c627045b24421971e2e440b0c1610c2a25a220fcb8107f22e0a20dcb41167e2c544dd8b1681c30384595400b80162cec595841d0016109c2198b3b08362bac57d8b0d001610cc1018b3b08362cf45918b25162a2c5c5848af908722ba220ecaff136e2c0220dcb2b15c226ac571400b8876107c2198afd084e2bbc2188adf085a2b3c215841d08421094214841b001638d47198a5e8017002c536441b883629ea214c429150910962128a9288431084551441d883a2aca215c42b1581107e2198427040610b42178b1116262c0457d8aeb15da2b8c56d8ac9157610f4211841f15362a7454b8a8b046a2a2221ecaab0b4e2a9a21dc433084e080c5938b29162a2c5c21b8b0d15f62bb421ccad915a2268c5694437962e2c5457f89b3160110d621a8a87077e2a2221ac41f151510ce57883f315e5109e101843115b9080e2198435084e108c20f8aad155e2a9c54d8a9d152e2a2c1018a88886b10bc55e4433885a2b2a218c431085e10ac55f4431885a2b32217cab500062ada216cac307822b12215c41d084e2ac220ec421083a2a82210c42508422a42212c429084a2a0a214c429085638cc7188a5c8857002c5354429883629e2213c41d08462a7a20ec421083a2a3a210c42508422a02212c425084e38c47178a5a884f002c5344425883629da211c41d083e2a3220ec421083a29fa210c421084638bc7168a588847002c5334421883629d220fc41d14fa107c2108e2b1c522952210c00b14c5107e20d8a70883b107420f8e2d1c56295a20fc00b14c91076539841b92c629ba005c95f14c100260048a010015106600489ff0015105e00489fd0015103600489fb00150ff600489f50015001e00489e1001500160028995000d0fe60028993000d0fce0028991000d000e002898f000d0006000898d00050fbe000898b00050f06000898900050efe000898700050ef64b2896113010eee4b1895f12fd0ee64b0896512f90ec64af896312f50ebe4ad800a875b256400543ab92aa002a1cec94d00150e664a4800a871f251c005438d9212002a1c4c88d00150dde3b48006866b1d9c00343318eca001a18fc761000d0c763af800686331d7400343178eb6001a18ac759000d0c4e393800286231c94001430d8e46002a184c609000d0c1e30380068607181400342fb8c06001a179c601000d0b362fe80068597178400142c98bbe000a163c5dd00050b162ed80028587151c00342c18a8a001a15fc543000d0af629f8006857714f400342a38a76001a150c539000d0a7e29b80068537142c00142998a12000a14bc50700050a3e27f8006851b13f4003427f89f6001a13cc4f9000d09b6279800684c713c400342518986000a126c4c1000508f625f8002846b12f400142038976000a0ffc007097200120fec007096e00120fdc007096a00120fcc007096600120fbc007096200120fac007095e00120f8c003095a00020f7c003095600020f6c003095200020f3c003094e00020f2c003094a00020f0c003094600020efc0090942002a0eec009093e002a0edc009093a002a0ebc0090936002a0e8c4970011073e24a80088397124c00441c3892200220cdc48d001105e6234800882ef119c0044169882e00220b3c3ad001105961d5800882a30b34002414d859600120a5c2c9000905261638004828f0b140024145858600120a1c2c10009050615f8004827f0af4002413d8576001209dc2a3000104c61508000824b0a7c00041238536002208ac2970011044e0a680048223052c002410f8292001207fc147000903ee0a2800481f3050c00240f382820012076c13f0009033609e8004814304ec002409f8226000204ec0a10009026e04f80048133027400240978136001204ac0990009024e04b800481230254002408f81260012030c0910009017e047800480bb0184000405b80be001202cc05d0009015e02d800480ab0164002405380ae0012027c055000900ae0298004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x234a281c8ff12e113164b380dd132e0362241c45f043511fe4b6815f04ce0972236c6190c420ee2144c71712da0a2438d896a886f25b413582568867057c12b442b92d204841378188885318c431983b887970f2c4bb4427877e1312212c62d0c4a0ee2090c1210a0625a220fc7db0fae0ee2101c349068a260a070c8471492210a005c4250f56107c214842d16e210ac23f846d0016080c213843316a22cfc5a98aff086e03845808aff16822cfc5688ad3018e15cc4b340e195b22bb40708b011682169457140e195f62ba457c8b0f1646038459b446d88da2c24241841b163d11fe241841b08fe2c8c59c800b16a51eae2108b9a884b2ebc5d687ab173a10945cf47ab885a2db424e84a5092710845cc442d89261eac23b8b39085a11fc59247ab969e11dc5998b2b169a2d044de8b3e88ef10b45908b1f086e10be2118b04885b108c2368b0a884711dc3d587af085a10bc3d484228f5f10c456b47ab8bb22b9a3d4caa709da2a923cecc5b000e31723b5cc95000a325a3b4cca30f1a32923b3cd5d0bbe357a3b2c76512ea373c4788dcc8ecb25bc3b289751b9a23cc6e7476592d237342048dce8ec725d46fb86c51be918d670b84191c31120670f80091c4111fe2368b0f090217642138aea88db11fc31a843108d918d62ec8ae888632b44218896700ee2b4a210cb8f084225b431a8b908ec332244bb82b9190d1d7e039806f12e6216c4b3421b843625aa3aec03307721dfc421475b92f215fc01989188bb32b840468ae28baf2cfc5a085d90bae0ef23acc06d00c51d464b982f905560cba3a1c979123e24843f7857e8e830ef41f983ba8e7b25e44958683123d1ce646d8a4711a91cc64ba8377063e22a22a7c54f09921312397c97512e21cf4457831d06ee1eca35ac139011a1ad410d472b8ee2239c46c47298f8a25ba393c96b0a4a16c416086be851f1984166828f07790b0e15d82c30b611c960dd8982859b197416686608e470bd417883ba8e431c642fc865c8e2725bc204843a8e1b25bc02082f505cd1c2e4b5845f0caa1c164b5865101060eea32ac96b025e1952380c9791232292c48f44438616110a112c22512d51bee46a8a2d11b91bae36289748dbb15a436dc7150b5d1b3e19b814106791b2e4b4815f0802062a30fc89111260ee20b0c1610c3e25b2362c92d12f11b0e2d982a10d7316fc1de46b7837e07041d846a9827e0eea2d0c5a112cd1a9e4d2820c8d4b25a40ab86a392d2047c0d1818e8d4308ac08f820e807f12f41dd803f01bd1a7e223822f04151a1e09a821a8d0b07040314681845606fc08d820e87571e043c383b8861b0e2418683ab130919b605780b307610fee1fd83ff130519964b9873f10ae1f644948658854316cc15085ae8cb31ffc4b94657914e25d232ac22b0445194610d822101da193611683ba8c971bf438089670722191603a80d48c7f08244cf820c8c2b0f444e283ca8a1b21d443f89848a0f0ad41a7833880671fc4283403192da185c34d86e2805f1dd41dc4025806225a4019896f0a1a00bc4b3803112d200d4012803312de167c4b8450d8a1a25c2302c7ef0eea211201ac96d0dfa00d22e7c5590fe221122bac6cf0d96261201ac96d0c1e154438a86e4804b25c447f8971006225a4275802512d61c6401a866b0bee184c334403592e213ac019896f006225a4475802512d61c64017896710c200d430a85cf0aea22043b786050c11173e0178967006225a401a803312e225bc47588610b9e16f42a985a08c1313cc3d04025804a25c2303c8830c0d16b65e48bde8a6f304c1188c14804b00bc01a802512ce00cc4b78861004e00c44b4853711d6182430985ac8c7722044274637941616e230ac96712de2184304460b900e25ca304c96f12ce1dbc2a987a10b3a16f427945879276161a12bc25712d9181e38e895c881b377c2068de08a6f1bf438385370c0625b22f2c8610bc9181614f82bd0b75180e4ed82568c0334a41a68d2a8bff24ec4a0853a8bfb340468945fb9ad60ff46b645f591fe237a2f0ce010bc117c6361896a8bcb1dbc2a04417882e382a2f0c4171c11177e44589708bbb1de43cf45db8bb616d212cc96d04b2275c12a45db941216da2e7c96f09e61dc43d045cd8e8225d22d6c9690c7e0bec31e45ab911613ac2c945a98a9a14422d3c7bb141a1ee22d1c96f0f3e29043ce44179c0a105c703450d91d6184c286459f890a21843b785408b1713ac2c545998d3a1a6c1dc45458fda15122c9c5af142e16c22c5c7150aa216ba2c3c941130915fe34c8697077114e629c89668a931dbc28745478c26237a2a2c7eb0771150e4b586c3146e1aea2a0c5530a7f2204423453d8cba289432f453b8f7e1f044c245398b36285c2cc453792da1c1c27d453392d218f4512863a8a6324e449f89848a5b1d3c3d841a1826e10440d0452392e21ecc52087b08a431cfc49488a68a3f09644b6451b944225bc2f383b90eda1cd43cf425584aa25b2289c3cd13ca0f3a287c7e510f22132286c8ff0ee2235a285c7150dc9142647789748a0f1fbc1dc45058d2625e2235c41708d5140e2f8897484bf25b4145825e89ff097c4b644bf85b212fa27ec92f123513ee0de825e89f30d2c1a383ba89ef247c4bc44f592ce01d413480d889e71f0c3de83bc89e3167c4b344ef90e621ec4c244c390b2)) (q (ReplayFast.packedGroup 6 0x2b45df4467815a2ef2005c0ad00162f02216c467174d02b64a68493094a1274056842d16dd25362338baa9297119c5d444819c22120220bce03082d1d8e6f98762929337c43b148079bde201a4a3cded100d10366e5840c8bb3371c2ec44d79b86135a4a2cd8b0ecf24f46be44ad9ab612b2255cd59095517ee6ab85fb0ece35922fdc5fb1ae524f649a893d1aa21d9c6b0493d8bf635ba49acd3f126334b4497cd19125b341c48fccf7123b33843ebcccb0ed71d8465a44a3990a128a250cc830941126e640849a8ed331f424b4761894e1da43b58c7b0ec2322a3b5c76b19311da63b48ca6887f312c21f448d98921232237cc4708dd1e766218468894f246c253879d18821f5c628479d8f3a317a48dcc2d1233305c48bcc010f532fac3b2cbdd0d532f1c24fcbb3092b10845d04489968a10d2210c6850842127c24a8b6716861222210c42117251a16596863596062c62218ca97086112be54a8430890312bc24086351c3912062408e24895f12bc34286351c351a162408e22881b10346ee87651ba910362068de68bb317646ed87651ba517662068de489af135c6ec87651ba1135e2068de2895b12b43b38d68895b17ec6bb44ab89561d9c6b344ab8bf635d2254c4a90ece358a254c5fb1ae1128e25184a90ec2324a254c76b1941128e3b48cae8943128425187611921128e3b58c9e89431da4656449b893612843b08c8e89431dac64e449b8ed232aa24bc49709361d84646449b8ed6326a24bc769195110fe21f84970fae316224bc79d18cd1236256848d0fae315a246c79d18c911be255846f0fae3152237c79d18c511a625484690fae314a234c79d18c1119e23384a3015a2dac24d446788422e5a21ac4350942125c2468b68886b10845ca443188de17642188469086a119c3d443b789ae01144b342ed876e25da171c8990bd21a2c14e42a59a9e35341528d4d0726353a152c85d12e5035e000896f05da10ec35482a481ab25bc4b3804301ae0354171899d0e451946328896a810b0f040428684922b25b40af8436870f0e044b98929070d244e1e0806900c524464b687150f5d243e1e080a5010a018a353c22b023e1a9c350454f877e153a485c8ff12e124261e0808900c5241e1e08684920b0f0403582fd00c50026004895c8c0f002430342db85a60b6c2268970920325b413484fa91b325e449588971235234619e89e5067d1d6605c83c1010e0bf40e48758919f025c02f833a9197018404d833a91530d044d4833a8b3b259c2ce8a0f0981096e4228a1f109906364b68257139a096a0c5c969031626fc0c648898e3a0024480888912b9169e2d389708dcb1b944b640a387e6028a1e3c3c712ed1b06360896a8d7b1af44b546bf8d7e25aa35dc6bb12d50c9e19389728e5b000439647b1915225d2247c7b112e1106620c848e81b303644b3459b8b36259a463c59d12cd1b9e373896c8dc71b8c4b6454b87e6152a400c80112e5231600082a488ab023422a4501800614023d3c7a712dd1e963d2896e8f771eec4b847b98f7225c23d9c7b312e11ed63da8970822f0fbc08b4325864a25ca194c32912e50cae1958972865f0cbc4b9432d865a25ca461c3c100c5034e069896681bb03744b348c181aa259a458c0d712cd036e06d896685cb0b944b7402d877e00b2457c2e312dd22b61e4897687a30f444bb43cf879e25da1e6c3cd12ed053e1fc814e832306444b445e3831625a20c3c18712d1063e0c78968853b0fbc2f1421f843e25aa110c22112d5087610e896a800f001c14e4223844625aa455c2ed12dd0bae175896e85cf0b9c4b748a7915625d2452c8ad12e9190632089688c87190c4b4463d8c7a25a244ac8af12e91e7e3cf896e911b10644ab47a38f4625ba445c91f12f121ee004895c90d724644bc46e98dd225b2434c8a512e9201649089788dc324744bc4511923625e226dc25b12d9097612e896c89330f0428844918dca25b223bc6e112d910be0048498808f25a430988eb0c810116023804512de136c4b440ad892202b45a48b4b16822cfc20d842f015a2d2459f85c5168110be4b380fd16562cbc58d842f083b2bfc2b68b00815b201423b8b2b083a11dc5958869100a02b42178b1d160611bc2ec843108d210d43d48467152a266454b486988ee2cac4028967162e2c6c056842e883b2c5458d841d085d02b657f80ad1601219e0de828504c121664b686e314561b9a018c96d0dfa00c20c4c18912d120be05f80bb0761208e4218a43109120865e18673178914862908974834325c4440876f0f71013e02d804f0341207e02c83ba8f531ea4554447788ee2cca3b1c7631bf5201e3b18df8900b11dc59a443188622b522ecc5d915c9140e4b7804100b60b9a16bc2d305ae140c469480392d6022c148821a8f431e844b747ff818607243fc47fd91c223942c3438792e60e0c1c3896f0ff71cfc40347f987820c143ac46c998261b2460a47f79a52209c69546cd98261b3460a47e990c21814422877b07711f9e27588f90cb905164b782e5028a0b9a3f1c67903720ef400283ba8faf313c1448c4c8f8730846118c13182a301c4ef8bfe8f8333743e28cde85d30ba44b747bf92ce03544d780d28f6f1c5437047af8ad21b823d5c96f05da265c174471b91d21ce238bc97309f216964b982f706fa0cba2b9c8ff0756) (q (ReplayFast.packedGroup 6 0xe4c4b34aaf9c2a1202556c42d01592aae2b1852909312aa64b8888115012a9e2b384e513b12a964b380b304d600dc4604aa390422e7a45fc8bf117a0ef2550c38b072a260a1cdc39b06f12a7e431838104b52a764b389d714a92a6e046852f06752a661dc842515292a5e2ef887d06812a562b384e5084d105620a841111b922a615a834711512a4e5a080fd167d2a464408970951f0e041bc4a8d8e6a195a545c5630ace0ee2491c88f12452a2601b802c821b259c1c5810d01b12a1e4bc89430dc12a162e085c313092a0e2de85250b71283e507860a89c30ef427086c2950325c447f84eb084a0a3a53fc5bd0a4a16d2026c025009a00b253ec41107ed23ee4a088fa948f25c447f8a4691e323ac2a3487191e225d2437c97111fe13ac247431f8f420c7c3cf439390de21c41c9896e90df21bc4b94a7b807600b22e4c52f0b25019603e80648b8f17242e3898494f325b4135815f0a3d28be1e383cf056a04441dd473b92de13cc1de873b0f4d0b064b68283145d0a8e15182c10b6129de33583bc94eb0b541678a56886b0af414f85b08847304c3688c148837108c20d843494e701c44ca4a71808a13544604a6f85aa0b3c52a4a6d895e01142184a6b99763342534cdaf117e36c2533c0d900a623020d5cbc303562f12532cd911b49298e36983bc94c32f0c33c8bc494bf2fa45f84a5d98261b4c60a4a5b820e0eea47dc8fb00110afe30582bf0cb1296615b83c694af074c0ea83b094ab071c0e483b0949b01fc0514a3f92e21ed451f84b8949731dc2e68c7888c7118c4bb4a499a9a21b46a746158c2a25da523c9710bbe13ac3da4a45807a0eea521cb41167e2906082810b077528f614e83b88c2b0adc30a4a399a4234d2032c065118528d663b82af18f128be0b5825490f723f443d4a2d82720f1a515c60d0c220ee2513cbf1180d272e442852f09d616ba28ac51509310c0e32b830311291b064b682551396136a263c4c7084d0c2618482f30d8109e63cf82790f4d28962de85270b6928762958498942b184c317843712d128364b6826504f6136a401c6fd13ed114e4b5845f026e200a058c0b1016a0ec2157c453055e25ca504c96f0802010c1724a07843e270c1104a01877227b421349ff88c221aa4fec08d010e16ba4fdc2b910320cda4fcc6f513ef183c37649f592ce00f408588b081cb023407285ae93e705c40b9844293e311dc51386e6935f14942de85ba8997132c213412b92d608ac09589ae93db189c31183b893d3056c1d849e5811a022c2d749e1874202ac1bc49dd91f219c433049db85060982147c48f0f6a0c5c14746178c36185c1dc49d9899a109a4ebc0370c89227e44f8978939b0a2404685ae939325ac10f850704560eea4c8c30f01622642479c62911fe234a389c96b045a020c10f451992e6146449b89c8887710ec38988f312d11e6e417879a939325cc39f892e866322941988656938b1cd439649c188ca21aa4dec269016e06f413042ed85da25d44ddc92b0a2101e603c8966936f25a40d38041031526ce4d2832c935f25ac11189ad04491b1636285108c8b259c137864493570aac46249a9806e02d40aa802c93470adc462499d8e2225aa4ccc289050611da4cbc1a3034e13e20c3c187139206224cac1a3034e0eea4c9c0c10f370e841bc47998f321e6c32b46158c2a25da4c8c08900d2241a362c6c512e91c6e30e871a931f25a4137898d823a06224c5c9791252223c288486d872e21b44b9498985ba0b7c1d84951940a259c022886310ae230403a8972929f225c44c83b8928b225c49ec74f0e59218e431885d072625ca431c86312dd24d642e885710b625bc4b3840100860b9a498cd351a6e180468f8d031a1924be4b988570cb124b64b686270ae211da48fc96701ba2684458491d92ee117c09a83c69237259c082891980e2036248bcd8d1b4112a66bf8d5309511f8e6978d408faf342468d47cd99c633e2234c46919991f2665b8ccc8f3b32dc66947698f3a1da23d4cc19185d1dae60c8c348d531aa4601476797da300a3b2cbed1811127e24f8bde8ec72e8c5dd442188422ed23b0cba317691d563aa8db3128a367a3aac4a7128a368a253c755094e24f46c047558ece363a253c4a7095224d46aa44a7894e24c46a144a7894e24bc69844a7894e24b468e44a7894e247c68544a7892e247467d4497892e1f5c672449788d21dac66744698eaa11a424b84a718fd1d563b08cb888d31d54234891b18891d563a3891918611d1e3a0891718351d0635487a918091aa6354876517dd1aa624f86a917c1127e24a849f179512562108495176d108624484211749018e1e080af00d6075403143a58bbe0e9238fc2f50f8e1f2417887408d0b19d40d887e28b531fb428a83c10d1a14ac2d445358e3e14d231ac9510ea912764a787468753253c3e643a787520e9a211c423093910d62118b2f086a1a145a344898846122431a8b30881b10343b14949881a25224c3cdab1b7d26066d68dbc92ff361c6cd497d9b0e36624bdcd49095925966928d3a92c7349c69c495f9a4a34e24aeccd919dd256e66d8cf092b3128c661443f987210fa4abcc3b087d25566088c2492a73044613494d97ce2fe2005c00b17ad12960058bd4893b2cbc2444423893a108c583449d96062c72240ce0f0901124e7078e12815b) (ReplayFast.packedGroup 6 0x4fc0a683c88e8b0abc4b087448ec7252c3b14ba785f20d0a5d2c85b0aa6212248cc91912cd2de65bc896a97471e2c3c483b89743250c3704b9b87660ed41d84b998d1214425cbc9ed0dd92e5649489789727157c5c8c70f0d26200a5c7c73f12dd12ae6a384aa971b0eac4b84b8b89d619725c4c40708312e1e4bc878b170b10f44354b83911e24a44024b81818a0ec25bfc0b701bd2df62f4829c96f725c4437874f15012de614284ba940f030c46140b9817202f41d8449f8c3e1bea24ac97b12f9029e0538155151106ae24a849f0b5a06ac5d8405f80be023c10545fb9a66155e2ab8d450bf51a463488476916f22dc6d84a03940e25aa328c097013a082a049c0930132082a2d0c021003225ac142865089e3259c2788a030b4129de3378a7696ef1c4437646918d221a3c1dc4a4d8042007c00c864d14992dd6010801f14862b1c4b34b738f0622044214b718f062d7a3f1c9710f8225ba254c7e3095100be3bd802e96df1c8c5b6c97116d722045b4c4eb0f69288e44085ae9433220442d884e8dd325a40c8899b031d1afe4b6847714321ba235ec6bf14461af25b3c15902ba0ec25b2c42511a52d8e4b484d50e0e18f25b0c14b07752c264b38b171611286e2268a1b0a1d2d7e4268a1b1085002638e8008949b12f4526464d845619325aec967008609bc0694b5b92ce02a427a4143878e050c1e74b5992ce0e044b380b513ad1b564ba85eb0cad1b366098c150d9a1b544c24b4f82e6003416c8039169d2d5e01c82e48f87308c3e18bfd180d2d5612e89b104a92d4e3f2887d10452d461d989a2969f0ec4336802c899313a430884c9084d2d362118a5d07791a1e4b5845f0d0d2d2e08e8192969302e4043450b8a1625b25a3c96904d6178a597cb2f1085278e4b782e913c60b9a043c08711852d1605280a70761140e0a2850307752d0e22d8d9491db25a40ad8b32911b1be4476888c967b1814422877b0b31199603a866496770ab41dd4b3993c60caa59bc97708220f1a1ebc3d712ed2cd62b8856f077121a609088688b9b1cdc1dc42af855e17344b749a192e60cbc4d08328944325cc1c88075065501e6510897480ef01dc03c4b3392d210045984003917e000c1dd4b27964e25b2510c7b114422252598c04303112cbe3c2875c836f225c0db4b0792da2c1c3748693134f25ac11189a7043d2cb608e826f040d06de3ba89c4836706cc0db820291e31de44784b2985121c3c594896a951b25d41dc894f15192ca6045821a964f1c3c4964b258252056c08b4b2380e60caa19accc712e2339c67487c119661f2213cc7a704f20cd41de4b219182024c4584a7992da121405b8a7883632f0c5e281b103720eea4d9c08b066d1d4617c82ab13661d4235cc5bd0d712c7e0c480f90bc528462d98a110b6d2c7643088469637081c07d820a963325bc15688aa962713ac2d9411b823604a408b4b1185f20adc4d549f98e2a27e2587c78316092c3601d8b0b82ba0622584c41b09122a4c595461b8aca186c27389d8960f0a24387822293cf25bc45789e705d50c964b9832513d60c9a582c8810ad2210a285c5690a152c0e1fc83bc9603253c4e24aff855e25ba536c5cd14da1cb2507c973141e200257ec96d0abe2162253c2a509b212bc1db8393094e36824bdc2a512f512a626c82a5095117ee15285fa929712bc4a5476987261da224dc393093512861c984a092b30e4c4ac4467895e119a216c4af085902b625780ac88d30edc257839308d11aa625783b70d511d0625783b70e81125e1db84af0726125c67c4421876e12bc2104747876e12bc3a38c2e893f12bc1db849e892b12bc1db8494891312bc1db8488883712bc1db841a929b002c4a6440d886210324a4c4311291176621885d892ff13644bf497d89b225f2255c2a5095512b61528d4b0959155e26c8d8288b713646c243a38aae156c1dc429588b6103c1d1829508f210ba57dc96701ee00f406e4af9826a045a57bc96d050a240257ac5630fe2210a579c3b108860adc19b4add8dee2b723dbc7b712d92bc64b380b715df259c1c18a6695db25dc09b822295d725b412e89b909fd2ba60b8817307612b9e317857295cb14dc61044df91c223944c241f983f2137c3614ae3910225c2570c78312e12b7e4b4826b02be062256ec7150c521bb215cc2b912ed1f863ef87e107712b6e0a383ba95b3337438f8cde95af259c1c18ad580722302569c2890e320882568cc1304763052567c2cf05aa0ec2566c9790d26250c4354acb8d2625aa564c96d04d20632563cb410b8a2cfa562c96b08be04dc10e4ac3890a2122560c96d02d60a0c12e4abf9b5e22fc6d84abd92da0a1405484da95770edc2578495104216b255cc88f10092ade4b6826b02be13fa55ac879109d2ace03a80770cb1267e3bd88571089036e4b388b1133e036a558c06f045a083a557c96700860e4432241d98d061a244b581d9050613fa556c417128e17845574a6d8eda1dcc1dc4a4b87b225da356c5110d5a2012524c8e711b9129637e807512cd002e25784a514922ec451a8aad00152926233800a946b06ac5ce44d99af2227c6bd44af96c604845b2443192e223fc6eb43b789b210c41db84ae89b325a451a843114da259c26c84ae946b25bc257804908610e4e51a8a4b12dd0a966a78d4d07260a94524896e8727)))) (q (q (ReplayFast.packedGroup 6 0x259c021896f11ce25d262ac88112d21fbc5af8967008625bc4738974812325cc440889b0df621c447f88dd12d223cc4b681ef03e22b9c3f781e718de25cc440889b0df621c40f781f115ce23fc46e88f30fde30142a9884f10c231544b7897309d622043f7889b11fe006400f8c5905ca0db41b1848f05721d3c4bb80910e2e118462d4c5590de21844b7855309d62204000874b18aa21844b7896905aa0dcc1ba8bc698ab0b9c5b783f90d7216ec144871912d625a44b6826718a931be5e08b5f12ce09ac5a38b21163e247c02b83bb18ba239c4ba4a198aa62862636c4eb1102226c37d887111fe23744b488f312da07bc0f88ae70fde079c4b3826b18da259c44d86fb11fe23744b48c6f008625bc473897498df226c37d896711e625b405b88ff11ba25a4135887103de07c45738b4711822c840c48b1f03d2095c1b9850311ce25d2636cc17178225bc0218b4711822c840c48b1f1162015c1dd800518ba0354157812100ee07a44ba84ff12520a240ce80e910021ec42d882c30b961a14179865e98d7213c2a9896697a3117c5e84c6992e60eec27c82ad0659319e52b896a98cb154c430884e98c707342884c6188c2201262fc04312de239c4ba41d38d0e074c4b54c5d92de0ab406ac0d516d5316e375880498b313ac3f781ef14da0ae43a7897706960bdc62b896b0e32288c1d08081067d315e22f808306752c0e58183ba98ab25bc4b4896d0bc62c7c5758a750a05301644d86fb10e223fc46e896911e625b40f781f115ce259c629826b016e2c844b380b712d209ac275888111fe178c58f8057077630144738974980b25bc15680d50f6921c64388c0512dd314e4b380b711ba25a413588b1008625bc473897498a307b444e87dc989f0be415888c4989b23fc21288de9897218c3c1854104b6259c3ec8c49872225ca623c0cd0142063a359c6b10d6616d2334c96d050609522f9c0bf00a200b217dc5f3053a0bec3344c45816e03044b38555139529ce197832b055a29ca621c97111020a3a0dcc03d03722d1a620c2b712ed30fe4b3803d123d2d962fc82e28fbb23fc5b242ff85fe1f744b94c3d92da188c48840918682024419b4c3b88c2222a4edc26713b513f64bc87d909f930e64b4804315bd30d62a886f70dd930c60f881ed09d62efa5bec89316f9297e61087c30d92297a525c6eb1256081a1ebc3d714960eea617c86307060e4442287d912e5156e272855a936325b456089b1058130b627587150599000e525800293971c644e54403880621c44b74c2790fa2a2c1dc877b1095199e1448666984b00141de49f98d1227e2001c3d70005308e03780de983725ac142822101da086a079c0f307a1306629585ae949b01bc5264b37850a086a306c1e503da18342f385f91479168603f85a0845f25dc09b8b36845308bc1148982981f1e2c6074c178ef2215c12d48f792d608ac09789a691c7238c47b88de98231a2c34683b88a1f1e0c2874c0f8ace2eaa604c979176e21aa602c40912ea23a44b44bd181160e8419b4bad92f2223c5d6497f987e09cc61e40ad92fe02b44e98bb8815b02b45e849d397862f144e98bb0980733d467982ff0fba25ca2adc55b099528f64a78a3c85d3099c060815f10cd09364b78049049a0ba4204840111a9174637589290655172e2e585d107790b2614d82c907713006375888a837f06fc1da8af897f325b431486be97ef01d4137820713aa08125f7c969008a09bc0c84bed92de1e8c4a887a697d71b145f0c88f12e92676144826104b206f44ce4bdf92ce09a45904bdd92da1c3c3158476828304f40a0832c82a305440a4832c8963259c1d880b109610ace15988c497af25e449281f897ab1dec2634bd392ea1ec451d88a48ac315842b283b8835306a40d289828a2f145c24c4bcb877619340398a298126194402f80a291bb237451488d2979325b405b826b0c0725b4301851e978f25b41338a5504ad2f062b6803310852efe212865c93b706f44ed4bbd8aa21bb25ddc8ff0a8d27be4b682690cda095a335cbb70bbe27bc5af464392d219ac2f58642964b109c2658b24976f0bfc3ec89728a9f079c2a74bb592da09a405b825697670ecc1da80c2975f22142e4420d841a26941074bad8fb225525d5c7e510fa210a2a7c46d0a9d2ea6609823718292e064b9832d134a0cba5aac44908312c96024896e9623177c43e84f911a1277e3c4878b0afd26d64b68257136a09724aac92912f9254e4aa8953182630546058bff13be2ff2580c9751256195a57fc2ff05ee208a463c8570fb2213a2cdc78b11a90af646382bd0b350e6632b8399114d25f64bc8511146e20124bdc28d04da16da22dc97b08b512b6256845a893712b44be446f88de126a233c46717a125fe0568bd288b7116c4bf44a388b6365a250c4a10726128c662490389423302383c4a1197d030e0618b8084ef240c4b8427384e625a413b870712cd28be517897694db07c444d83ab14da2bfc3964aed83de2c0256ec55115b923f62428269016e05ac4ed400991fa0022510c6eb14412ae608c8b2488c7250c4b5846315d92a9e3088aa683f32ae44bc41f783ee07e250ac8ff12e127ee3148a14928b11844fd47eb8fd62512053c051014d27c616883b3162106de3f781b692c32d544b641d583aa030c1878908879327c44b6413f92ee) (q (ReplayFast.packedGroup 6 0x118422f896b150a25e44478974950b1cf44ba4a6d87f62c7a523c9790fb21c043708a5312e928fe22f8acb12f128ce4bb8dfd08c237fa3e1cc0d0f8508ee4f687150dd908de11d823707751a565ec81c517b507364b58bff18162b920e2c1cd12da1a540e2896a93ff21b44b749eb9686369a4f4c77f0f0a0ee24e0c39116ad26e60b189e892af1a9c4ab49b390b620224d8c7a908d126b601289e280c7022417e8062899315743c284c8934b1f5c25449578c9a0eec039820e91bb0cfc4d68340919f25b414280c10d8121ee4b68485136121965a08b3f0baa174c4c24859910621ea418cb8d147d08963268224891310742448b08905b022c59b47ff8e0e33523b4c7770efa0ee23a5c3b101120cda244cac709111c5e4b988570c15164e3bd8aa68afb01dc03a88008a2f18c414e45158242195a27dc969006e2c2a265c34f10522c0a1b3c4e906cd11464b380f7187d0dbe22f89b286cf1574265435f8696020446842bb92da1a2442c41b399ba1c8c66f41278ada2184440884e818b11bc60e8c328093012462888ff0df623cc46e88d30fba25b4317862d018a049c4b5857f0fe214a41b789670ada11442b6836f12ce14544b481b309f615b424c807706be0aec08e86c506ce0aac28b832489f725bc473897483671b140d944518a2e25ca093c0490fba158c093436f816e1ab21afc56d10c60d7c228436781861ab215dc967016e1ab2093c8ff11a618b402480c512d61f7446e88f30df6049c2bf87f112da25a44b3826b0576239c4ba42bb92de30bc02188c100ee2aaa12ec2f9076106ce4b4826710e206244408843109e0bdc431885b10c225bc01d8aab00ee081c19382ab14a9049e44088ff11a618b402480c512d615fc3ee87f1109e14a438c8aab0afa13ac2dd40c580921f743f888ff11a618bc46e896911e6314438b8a8b0d5a0dbc479896d037a1bec02487dd0fe21c5c4408c5111fe234c31688f312da0aec4b38c6512de28644b98a8b109e1ab4062837106ce26e443184eb0c5e23744b48871024e099c362825d052e06ca1b7c7f1110213ac4b6826709f6180c144836f06ca288c4f2829713820cdc15c886e83670a245114127878225a44b6826704ba2e2414482870b26279414b852913821aac19e86cf18820d2c0d9864d07620eec093821e8e2f01243ee87f111e625b438b856d01822dca38bc8f312da0a1447f88d30c5e237427d89688d5b2a2c5b946ab866e27ac19c44fb92da099c27d438d871a21aa303c4f907760ad419c45a592ce036c06e8863156506ce4b480410366062a260c4f911520cf404083ba892f25b4142848d837a2baa04bc327012e0cba237c97f08dd11a64bf8768887f25fc246439d92fe255a06ac97f087d03464bf8468812325fc24b404991361bec02488e712e9012644087ef12de0e740248863070631aa024c39d012223fc44d88dd12d225bc02486fb12ee13ac44081ef03e22b9c47987ef0002079c437874f01aa154c427858301a202342db85bb01161692068c8810aa6213c4328a1912e60ae44b7887112d225b447f84c101a20b9c5b78267163d03561ce809111fe226c46e896912de012437d888110e223cc4b681ef03e22b9c0f38967180a09ac15d8b4712e6062458f8c6d024203522d2c71912d50e7604888ff113623744b4896f00921bec440887111e625b40f781f115ce1fbc0f38bc116be312c4b3826b168e062458f88b11642048402b80d5077631b462e8972812307c40f3889b11e625b444086fb11fe23740f78ae7012216944b382bb12d209ac43886070312048458f8b4701aa226c37d88e712e90aee05b8bc081ab25bc4b6896704d621c400080d507062c84260850281ab25bc4b6896704d621c43f7889b03de23fc12d8c4b11622304590805700ee0eec00280d518ba0abc0a38a6d12e625d43a78851125220043d882bb073a20b4418853508aa1ab2303c96712d2010c4b788e712e9169604684eb110225a44b687ef113600040f388ff14322d7c2a98c6512e6213c4b7886310ca21bc15c874f12ee0bdc260871700761d2c23085a5100a0d2c3758073065516962a9808d10e225a44b6846113fe117c30381cd12d6149438c86ab04ce25d43ff8aeb11c22f5c1d88a85023a16cc0c7828b0b491d2e5af82f7066e0d9c1b28bc68e2f21c447f80d112de25a41738b6f04ce2c7a2d2c6850cbd130616a837306ea2f1a1c6ca331009034617b855309d622041a58c57067e0cec4b583a1148e118438c88fb14220e343a18975019f2494542409191361bec3f78091019e22043f78863109a213c2a98967070625bc4738974819f2864636409191021fbc4b9809110c62a7c6354091910223fc44d88dd12d223cc37d87ef01223154067897311021fbc44d8019003e317c4b38553109e3164430896f10de1d3c17b871706961bac19682b9119e31844bb40cf90de1d3c27588810df623fc46e896905721d2c4bb8bd10e9625cc27588810df623fc46e896912da07bc0f88ae7000201dc06780d10aa631944b7803b0082314c35c83f9077613e415685a50dd601dc4b9896d12de010c02089670aa6269438b83f90d7216ec260828904e6318c5754c5392da16ec26082890e3209cc6338aea819f259c0678c5297a331bc4b982f70aa631944b7804118d20fe435c85b70b761c645e8896a98df) (ReplayFast.packedGroup 6 0xf5c6d844cb86a2132a1a7c8f7069d01263c1888f0091294602d8b6091af2f3451048d391ae29444694bbf94c22d325d2c87117c2236a3a5c4430e952e6652a811692ab25e44478954971b1a145e24b8999ce2aaa5bec043168d2dee3b085ac96df215c12d4af7823e06424dfc04500861e7a417c96d01522bda10ec9d504391afe34986be810f20bc0434209841226fc1054b6b8b5a2fca403c5ad0ecd178640385e0899720ac26546b58d6a087a5abcce71556343259bc96904ce054c37442bb8dee0aea203c4071305251e4a3800516990fce5e18bc503620fcc33a4b0d961a25a2484cd1f0bf511be619846e8d9f16b45f98c0680cf022448486cf00ce0eea598c08b18352cbe4bc8c1109f9266e4cd896e96531e0c024499b9156266c17544d189a21e82140c96b011625ac114828104392c9639f8929057d2c2e6d784b71b612c26144870f165225ac4ea808b04392c0e2b083b91603139c2134a5b8202296a433c0a904d2219a26ec4dd17a92b9e38a87b71462124213fc97104fe13ac4428c188f9b1f243e64ae5816e15b45b94a178ef2237a2a6c97109d6285c4428ae50a9a2dea572c5270b6104ae0958704959701fc1dd482d850a030412a459d905a25aa267c4cf0b7e167214ec5f905392b064b4861311d2190a55dc70f0dd91a1e34380b892ff2ec44bf484b9102212a390c5df12e2109427587190b561c8429283ab15012ab60e2869304ae099c4b64a7f8c4a17e45be497f884225fa519c4e9084d24f639b893c8cab176432a427f84fe25c2509c96d037a2b02505c8e70ee2237a4bfc5ad154606aa270ca7f09c10c7618e84b88ceb19d433c83bc852f25c414b82c7186106fe08e81be88cb11944024947982608dc60a47bb942616e234ac87d109d0a5e4b8888509d616bc14b827f87561a5208bc11d022d098e131827f0cc11d563c18a188d2b25c4275888505422dea025c4e714210096012804a81a303443e643678ef218b41b344b992e212e450587ba89b319d42f1427d84fa147a26bc4e9164912be4a385e0894f21f442544318f9e21f45d2441d88be25da0d5c695083a06aa1dbc695083a2aea1c9cc03083a1a544bf84a6854b300c34a841d12fe10c425784d9054a0e4c1db875509ad1f3660187cc8bfb300c2fe40d1883a1a5406846a9883a1a543544741883a1a543a04421883a10823a3c41d0d2a1d1a20dc41d083516b634a85ac929b1a544a6400b8d2a002c5f38bfa882f28cc20b45e194661782555cc0319f92a1634a8be494431a545f14a07980633fa03ec07d00ce281a31bc62911ce223c3b885f48b6b18dc2da49e792e22214273848e8097012c01649cd89ca2efa2f9c03b0be5272e442886e917f157c376471b92de0e0c50440918d2a300c20e8cc70121195651989491559165629b8bfc896f0f5c1f988be872f1bac0658324869f25ac097896b045619544e6821e85ff0b141658656849f04843d88a5110d109060658a4a831321c42f1413b91ce25bc43888e9166225a2065c92900ea25ca063c9790fb2262a04fc975016e0904127856b12e22204063889f15ce25e458787830e361f643f887ef108e25a44b98429072e032c39c896f10e2010c0c4809f0cda04ec25b40c7815202dc4b8888112ea031c120824f0ad625e45878783111e0bfc3ec87f10fde211c4b9842913960e5c4f38a8510e2239c474896f12d2010c5a38997034e28841a785950ea225ca2cac66d07de04cc1dc84e7084e16540698071145d2a1605b897112f22c3c3f887ef0f0625d44478c4c845f117c1174a478bd22c0250ac4eb05420a3a4f3c2770822234a4e5c9710f06220438a84eb05422aa2485c8810f06211a3b5c76b08dd1ad609c865c8c3b25e44958b98869f28fc61d40e585fe1f6419640cb91ce223c46a40c78c52031c4b840c98dc2294c60440c781521c5406480cb018e02dc12482450ad6220427585af01ca18740f281ed03e20fbc4bc866d0b320adc35a89cb0f060d3a35ac96b08be1ad410d813711fe197230ec0a90e2a02dc440856b09d616bc30e81ef05321ab230ec979016e27a42b580a90e2a046408581051102032c0638bc1165e03844238a9505fe23fc275888116d6123c18b87930b9625bc1fc8c68869f220458280e105fe0cac19d897508c2253c6004165856e0cea08cc88116250326064878312e10326064897511d225e4447861d142a237a083c52913d1032608c8461147e291c1a7811912f21164227896902ca0324120824f020e015c2f183fb12ea223c43886290e7225c21a7c11912d2032406382490482093c4b98a8509f2047c0c88333821e083a08cc09b0482093c4ba8119113e2b9c581862915c9046612782410192032c4bc897512d2026c1a781190ad602dc4ba897913ce208c3f787f1111e1de447384291216237a08cc96f1556026c0548249048a093c2b58333056e19b457189710d0e046438883bb021613ac2d94aab95562b2c1dd4b0392d2032c064887111ce062458f85e30a06027c09d866c95cf0ed41d9866c95cb1ce44b84acb81fe25a4565811f03212b2e06683ca955725a402b85e30d96102444786290e7225c207fc11101fe0642553c2a11885279e4408970869f0d1c0a3814b069e25cc49487d9025225bc4f382eb115e1e34204888f0df504a639f8716823304a408c8116950b))) (q (ReplayFast.packedGroup 6 0x5fe0c0817f118110662388418856726241d883b305652c8e07a891885670aa41594a05940a1e8a1abc973088e0d5c5914ca3850a295c12a49e78f0e279a650c40113c5327e2b48c9d91020382518c491146211da64dc07306960caa566cacd12f132660e286930d121a844b54c9791d2239c4b48c95808625ba5a4c06b1691324e2b6855f155d2df64b4840116f92b5e0588ad707610896112896a992325e43f28acd9742294c5664c8f929e25e2104c07304113236375888a984f06f413386a6980715845084b7b91ce1bea315c15f0c5625b259dc9710ede300a4d3cbb112d22e744108b7a81e703cc1e3463f83ce07840f28c268847165421189b0814325ac050801f145102864b5864d077618fc05089a6854f0a9c159493d887a23ac5dd427992e625bc42b8975125223bc094893d04f114b643c852c935b25bc25f89ad076127f653384f88ebf0abc155865713fa25d204ec073013a0822197c86312e613e4194832f0ebe2cea57ecafd077518ce4b38b1f191918c658786310c6600ca646c4bd123d025604a809c92b3265c4ac4c0d82860eea59cc76f118d17764b7873f12de239c2ee4a5f92ce01c41c5810301a51b8e4b3839116410ca64b98b39065102764b9809d16721b8a0e6cbf1039a303452f4b1d8ef22c72371c09d012a0ca211fc273038a08fc37149d987722a2c4ec40818696020407a80a299171c642a98c8989d6288a643c45f06852c0e1d58b02990b25dc15b83b3045d320e22f8991037e2bca640c2b706dd31fe4bc87d90a21235647488d48d6f023404586dc80f725ac35b864d00f514664b987db0a3131f64bc80330a2101b603688c2836306c4410896897531a4c435479b85ee1e6a23ec1c50d1210da23ac47508fa260a55ec96d04d206f455e486795d2219a573c5d915ce36da521cba9148531ee4b788ef171d1f3e4bc89290f9d31464b5813709051f3e4a785108d2b1f3c34a4c258dfa30924fec8ef12dd118e4bc8511100a071423145e78e221a4c2f349058b32144236ac9fd120901ee03d8a028ba72d042e98b3e84f325bc39f8929171e09e4266894f0da928a63268a2907752ef64bc892918a1179e37e8bbc8a4325d447785e71132148263cc29112d52e864bc8693174128664f48a1898ef05ac24283f698e305246384c7592ea31ce474888f0cad0f56081810982120eea1e9c3d507a6260a638c13d11592e0e5c18978870b0e145334c6f90fa15a441148b7916e36ba06ec06f01b928a60378a2898db09cc37e88c098d715a44854c258abe1b8a11bc6d1184a08da633c5c501bd22c602183831161318638884e080bb01741304a498ee22922354c8710cad16562ca86a918c1318e3e08cb298c31b244d84b7d96fa25a262fc7d912f12e3e5c7879e98bb25a41378b3295a329745688a98917f1d3c31348098e1e18a445f434d8cb2202417b834c98b329544f74c5592da099c52a89b498a713ac5114c51929e25f21a6c34d11a117c629285f08927124c24048bf8dee22fa425c85b10950dee1bd839a989f13ac1504c4389d60a3a15fc2bf04f2182a043c2dd010e262231dc5690c7530fe4b682830919108e21185d6954f25c438a8881154d30de4b6815f179130d64818cd495fb00f40c5458d8b1a2bf208bc15b022d06fe0ad81be97a7100c28a45e98bd22f4a619c5e90cad212e2a9884a97cf2c7c1dd471b92de0b4c38d4bd992da1a2437b8afc979f32cc4b78b891556337466f8bd90f91041e0838a2284c7098c1de48919682172c59f47d191221f425d7c41b0ec12e366758a20969f010c1c188c0964b19f461a4aed89d61c645d74ae79b12245a55cc56f166a27b45b2420192d209bc1008b328e83348c69a41b5978606d45e245f38ade2f9a2cacbe90e8226c42ca85f295332e345e14a739286248a4acc973072229ca306c1f10d2e1832250c011001e2d3a06ac0d509410e761ce8958950b03544ac4493882e124a503ca071a2128865038d0e88cf119c54240ad815a2a12230cbcf144109362308976847b08f412641278ede049a53fcba315311ebe3d7896c899f133c4b349cb95ce25b23aac7d90ea924f659289728fa31f4449e49c1938225ba117c22f12ed189e4e58970819303244bc41b9837225a22adc6270ab50ba624282e893f315a44fc454f83c2153a3a8c75112e523f60f38aec90b306f447e467f8cfe29fa38ec71d10b1093e12789748f530aa462745138a2625da3b9c4ed0512039c2d9461b8ee6186a164c3b51571094612882c888d31ea42344be790ae2ad2487c069121d290e5a08b3f17ce290a0aac2d502a9021603680848e8f054c4ed45f38e8e11a20aac1550be530c603980a2983b086c04782228ed730743b5448d92da099c2464b718ab215741dc47bb90f22dc2361c5270a951ae635c87bb0d8516b62d687648f531aa429b87a8955733a45554abb8c522aea22bc2b908ad306e5678a7a98330ad41dd47218a521c82602c971110221ba601c4f316d92f3638c8bcc8b571c642d54bfb8ef229264478a488a03138c2804be7800a172a5f2c1910242195a5f1cb6704ad2f863c188d28f5f1c443d74bdb8946369a5ecc7c705e211a41f988070f510cd619a8aaa97af25b405b843697ab33445c44bd190ae1de44224bcd8bf230c21bbc5f70cbd0c761bb831c887f30dc21f4b619b5e) (q (ReplayFast.packedGroup 6 0x26125bdc77916f51f064b88cc70f822f52127c24f12e90a76451829c872f24a41cb47098e121bb2553caa70655179e5db80c884ab185c2f341a785ee0952020c969034e01043654c438f1631f244ac96f015e19b425f82ab141121a6349888a90931bac06583268b7b239c50b433f8b6616dc046833e8ad72154424424f824221a452988a6849325cc17b837d066d061e4bb8187013e259a122c0fb021e063a0c3c187188a25ac6218977026e0924122887d12e2117c10d808d0b15061e2b580c10b7a25c203cc24f00f222544388186997f21c420088da988718a42b58c430ad603042de897098871c5443e8a2512e21e0c47f8c428b4316844b54c45997e31144b84cbf92e232fc4b387bb0fca25e265fc09f12ed042e08580d28b7b1e0c22689788a3b008c00f8969023e265459b40958a3a16f2039c9730ca201cc04a80a2997321c447489b6994721c464b82e48ed31da465a4c9f89da16ca600c2ad13352ae655c8978824f00cc0934aa7849a300250ec97309f20ca2412c97109d62a9a3f6c7ed14391b0e082807101a514fe3b7853e8b7b16f441286c2985b1e0c64f47c58f16109a178c7c505e225ba131cc2d04c5326e046808b19131c542b48c5298f727a443c848e98ef0eec4ca803d168d291615085b3051a0ef2351c96904de1a8c5228b4692b325642f14a5994b225da61ec35d10c6096a0d1c9690802068c0c54c3192da0714314891095e7117c5794c25951600bc42348ab872a22aa348c70f0d210d6e1ad896894f7058c16c8a7a981b15a444082a0858713ac1614a71870229c25d2c28318a12dde52a8bb496d3133463d4b398d262dda2cdc7ef0fe200cc236859a965f1e243c58b2e8a5b14b44b84ab9911e2ce21a3c2b506770d1c19d44559422115230ec8810ede31922b7c5710ade253c55c87ef0c392d3e4bc87d30f9d2cee16f8024967324ac29c4a3b887a25e2053c2df014d27661698c768f4b100425f89d88f431e8451d87a493fb27f41954b2592f21f643e74b1992de100402181448b4f0ae42d34b039002283c03b88c0843f0234297821e8beb1e0c2fa40db8156036a56bc97305ee1d2a10ec21d04352af64b6826914aa13fa55dc92509ed29ce17b8a8e848309044024a5d810630c2417c96d157a273c4174a4f92f2223c39e47d18f021f42518c8811671281661e8032885f11e421747a792de28143d34a01806625e2217c39f085d27660ab8a7c93a306f4385497f891225fa1dbc1bd04d22ac20d5c3b7035625a249ec693157507f64b4803b163d07ee0fe81fb1121248629b8a5d12d5243e1dc84e51401119e2338bc3015a10b45cf8b9d13a22f12033c1c100cd01ee00a807a916300bc4ec47d58ee224f22f9c7d50be5219e2148b0290372c644b7480995ae259a3fcc7e514e51ece0e08cbe8e9b1bf43d9474b993625ca369cc2512d91af645889668d6f2d3c4b346818cfa2022334c7111649199e2008ba4825304a44b9453992f2222c52785108a471af44b544f1946225b21f5c92112f102060388080846f1b4c11b43e58382243a1e3cb6912e10dd6039832886db007400c81b086c7008c00f81b08673117c19c435b8086263a19fc2890e22086a19bc973055a0d1c5c042c9808a23020eac6eb1256032c596417592e60d1c5c0813d067d04d61ba878d0cd20b7416f82d312e225bc65c8a5712f205d427588810ad21adc4638973078e05d438a85690cd225c444084eb026a25e40ba866905ba32e41b981d50f1a25c444082d312de15a4463897306da0dd42ad8c6500660fbc042898883ab07544b341358542046436e89790f1a0b4c4b788c712e60b7c16e8cb914ae0d8c1ad836d06ea018c4c4826912e222041f783370ad2231c4b984eb0d6e246c1f289f912d21a244b888810ad2231c4b984eb0d6e27d448d81350fca25dc46882c909f104d61f5827712ee117c1768135059230321f5cb3b0a460fe415c881b04a90f9603a8a670d020eec27c8141190e25da1e3c967066e0fbc3fc8988866f156c65b425589f223720eac99110cd05d63c68c05198219a44b884eb12ee117c1ba837305be0b7465c8a5705820b4c4b7836306da0ae412a83e507d605c40ba815f15d20f1c3a5896903aa04e43a680771322259c43084d509e214e42de8ca714ee199a12ac2b9110213ac52b8ca304aa0a2419b8c88998325e433482d312de25c43c685530ac6159c4b38b55127a25a265fc0890ff132e6334897112da0b4c4b789790c6e25d2334c78d0cd225b44b888ff0c52234c4ba466992f232e44b78669111e25d2334ca7512e20b3c16a837306ea1e3447982d71652189431789fb1946095433489670512154c13f4cb98f1a25e465a8974996f00cc6324cb5911e2dea19bc9e510360cda657cacd12d532b6447861c830f061c4b44cab8dd60c9a35fc6bf12e52ea62de84f0934f2ea44bc40cf924e033a4bfc97f134d24164828978853f16f414f85b6995325cc03a832706562c6c0a38a28994f09cc37e84da8cab36d46f48654986f25dc1e889c707992d564b68485186d22ae1ff8b548f8f25d44478c8c8f6709cc509414f8456068c0a746db92e21d3429187b30f8e22aa2b2c4e50aca1b6a652c6891256222a58cc973055a2c640a5c14b170118ce4b38969008618ca5d9c16b090a2ecc53e46bf85560c9a238c6bf12d9) (ReplayFast.packedGroup 6 0xe04426438f90c200cc31d43198eda18aa0b9cca112dd058e3f28aca81b71c5458940298a6e0312013c161004e05cc285402782e625b40b1896902de00a40138011001e0efc00681610f5a25d44bc85990fde12944b98273112e24a439b83eb1606204c4bc85990fde225c252897312520fac139873716060e3c34986d90dae071437e89670de21bfc28680db0cca23bc3ba88c710122fb41d7853b12e1036e49487ef0e6e169444b896712de0e0c4048b21156620dc396831912e220cc1c7824d12d6259c64d897701b619c447c844b17ea04e407b83a11391036e26183ad17ea0e8428380da8a1b25e42cc87ef112e12944b9892907d609cc39b8b03071e1b6436b869b0d3a1bc437f89710efe1d74396864b0a191eb60b981611221192e3d689dc894b1b6437e8967094a192c636896f10c60e0459e40dd92ce03d406e47f78fee345c68f49cb92da15a44e5422185121c3c1104b7589f20bdc1a146c98d922fa40e64a7d8aa62d4a2c7c0770b1e131237cc92b12f117fe37c86ef0bfd036e4b388f7097a036a304c16b14f90af64b782bd0c112b2e4308ab48f3b32f43ce479b86fa1e6a54cc13304bb0bf412e46b78d6e259a4e7c767100e2dd454c49bb937625e226dc96d09fe273c26d462b8e6a1faa112c96b159608920b0c1610c5625a25fac4eb19e22c4a4dbc96902ae10044db47e39b5e22ec6d841b383661f8a331c4890cc62e7a5f9c821175e201a104c22d041125ee5d8897a92b7256c562ccc719a101b604482fd00d9274e42e838304b5188e3118b6491af259c1c0864488a725ac045845313aa2b12244c48911ae11844e98760915b05440a088ac94e301d45384bb589f20caa5bcc5ad018a11bc29b8a1684bf10b420d890f173a2cac58a826f04bd2da60a98c3e96932df407c8b3296772da44b74a218ec2201a50bcbfd100d281e4bb81370a2511de3148476904b15a4412497b88362ee42308663173e2eba183c94d060d256e6768a20929733b450349039206256a3b2c90319ad1c1e383895a88df307c237446788ce2fd2005c467001502b60568bf4835706ac3b2476783561d9a3b1c1ab17e512262448762921f12244a5473b8aa61cea1bac37512e515be0a98c7688ab15bc4bc440f99ba25e2146c40f12d909b644e8a1683eb09b40fa828d08aa25ea2b0c561121d01ee00c807a8be71dbc2f944718c5211c24d7c553135d2c8e4b5808b16f124ce5da896c84bf097c4b648ab890a3302446c8e7194521266528978850324a442442759646259a0efc9331119077613a88aa83b70bf45a441d783ba077c0ed81d7050102ee6568978810b02ec042438d871a25e205ec0bd05b205cc01240f189da0a2407885b2817f02fc59d4cf18542098a677c5c516fd2ad63b78ab48c3b00cc30e4ceb92e223fc5b6430792a60c1a602c26b18090c1e18380d48e5723fc3954ce98c52261247ac8f511bd106e20d894a99cf25cc1c882ad064931c621e87388d9325ac5fe86c911712d0607a807101bd2cfe25e80de93ff117c4bb413f827e31c445746b784d61ada2eacb410baa2cfa042c305010913164b384c513fe0362238c70f08e1339606581d50d220ec2671caaf12d1308e08f83bb097a308a670c075165932164b982f7066d2f9e4668b2e97ab0abc39f871a961715a45184aab92d20ab42008be68e131b7c59e467d8cfa1bbc38442bd92ce135415e40db81b6259a33ccbc3178a0db433c8b0a94bb08b41a58a5c950f07140de8a8712d50afe18182be90e725dc6428bd48f932edc4bc46bf9556331c3e4469198921afa2b5c5630a52314a0f7c1ef03c207b44b68629166a1a4220cc96904ce1b2a1bfc8730ad509c6224827106fe10623c7c78f0f2a1ed256ac96700ea0e441348ad499bf09bc3504bb5890a2ed234fc0750d3d33764a1857f10d5336e4b686250d361eda368c6d1046225aa433c97110ce22fe1d588be99b303dc611c03d01bd244e52a89128b7713ac2dd477b911e25d212fc15304bd156e3bd855a952b03d4611478b8c5a1e2c54a4ccb92de010c200838305a605124d7c719135d30160af8602935f13ac44089ae95c32b846024cc5999625b25f1c9710f063312331cbb11042330a183c1cd087d0bce18382f30cc5088e4b581bd0462088a207c26717c5102e205840f130533564408af48d1f21842e745178d1e145a1bac4f906ea0eea4bfc97f0ecd334e44f824d07d5333e3f7823a87c31e3443883e10df5285e3128a16948f291c4ba495b92b6331c66a4b9790c2157c30285cf172d1d862448760999b1adc4b7473b92e213ac38c88810f0626bc14745bb910a16ea268c96f09e6134439d4ccb8c522442662c971180a23fc18b8b6c827b04f40a3834099872ee446b433b827a0cea4d0c97304062682598cb3112d5153e3c5854e918b25bc4b3804307221b8c281436b85a223121b4c36b06d2095a62dc0750416316a4fbc70f13ed27064b782d913812c0e4b9860b10ba2c0a461c06b1185280e22f8976819309345db80c88d6b280c35a446b930611ac1e989768ccb01dc3324cc182be030455682e912d5198613b84110c1e198213dc27b050e260a622c5e5162d30861c883968ce7121423b463b8ede18ea0ddc1bb0ce625a2605c2b707952f560df83b08d6319843588662930b23fc5f048b99816308245ac8b51172))))) (q (q (q (ReplayFast.packedGroup 6 0x25b405b8a6f159109f62688978801324fc004426584ca09f2268c7e5071905b6001896d02da05ac4b4897912ea223c474873912e112c615789750bde24ac63943d995162eaa096c977025a0f6428944af8e32314a251c97304062a84196442f885e1222240c5890d8511c62a98b1c88c30aa41dd445d88da22c222aca8b10451146607843c86ab184c4c2435386a60d544c14003800625d2217ca3519850f166c883c4882f331c4b8895d18c61c1a0d0c96f196206821c9c3931b6d103648b8db687ff128c6d443f7968626021e2cb431b510ece6918d368017002c4a9439d929a254a180cde912910bd66f484ae854b0a94233842d17721d842308bf10f8610fc3ff8b8d1a4234d42558b431b4e301c0628cbb19a22e246868d1f1a66155c6c88da51b7617642f0800b12a60e7438385fd12be12544c3840d0902105c70a42ed93fa25ca171c6eb12523392149c00f173109d637f896c80e7003460d405f80be024c039427188ba0a4a129c6830c75092e416896c80f7003403d42478dfa25b2121c3010c95087610e896a83832da44b6406d838201b2117c47112d906ae11781aa84670ffc138422f89121d8a113c2f50e5104061348a70800f0404003421b80ca0ec20efc5fd12c506de63d8970834332ec3e08d0c832b15a438883c880bb2184268400380061b62020c96f06fa3002001c97913f21bf44b4804104d619f400189790d12227c0b584fd05da2edc0d0867d000625dc4bc8689113e13f44b986fd12d2010404f856900ba06dc001867d12ea077c4bc868905da1fbc3f8889f125613dc2b48195046625c4440876f0de208ec37785ff0b0e23e43da41b792d6018c5cd803712e2171c32241a192de1004100838883330e4463441958006227c33e897712f225d402e868905da1fbc3f884fd12e61bf44b4804104d60ecc1da883d0702188c2b08033008a0efc25840bb806e03fa02ec67d000625e434482ed0fde1fc42b486f7047501064b386f70cfa15a400189790d120bb43f887ef0475000e4bc89f9000625d433e86fd02d625a42b4897708221be44bc86890176223c200897107ee1e0c16882d918760664340896704d630bc5be8043013e01044608b21145e04cc0ca805d0f4906664bb896b050604dc52b8c9b043502ee4bc897112ea18dc4b7400392f227e437e80bb0496091c001897718a2326c4b840038dfa000c4b782430cfa01042b480bb13fe092c123871112ee08bc09b8971056a220427589e50c9a089a05dc96b12ea02ec4ba896b034225ac4ba8199049a293a0d0cbad12e506664b587110cfa000c4b7896908021bf42b4824312ee1044129816b034206dc001896f0cfa1bf40b5827503322df213ac96b0cfa1bf44bc848512ce19a43188970836f050c4b881b71692010c1c8856f0dc601c406f85c5023106de242897112f2259c31886688343000c4b7867d0dfa25e44bb89690802090c208848504a605ac4b880510c3e18cc318866880a3014453d40038cfa1bf44bc848512ea000c11782b9036e25c43b789770496091c2b484eb0a7e33540d08793193627b42b08b6518a1000e4ba896b000602ee37a89790d1211544fb400392ea25ac001824d149d000e33e86fd090a25e44b8876f160a1fbc344897512d215a4171888115fe335421785c70a7e167c4b5871112ee1044129824304ea000c1fc80f309d60ae4606851880071bf433e89750486094c4bc8977082225ac4b484850d1215a417189710ede22042cf853f085e171c66a8aff160a1fbc13a872d0dfa19f44ba824304a625e44bb841112d625a424286890ad20b8c4b8876f1102167c29f842f0b8e335457f8b050fde09d438881390be202ec1e286d5000617a40f284e71446300c54d89f509f102ee4bb813312d61c4433e86fd090a2204129824b12ea185422880ba8e5b050c39b81e509ce1cb460147378c461d72396c9f50e5917a649585e90eb91b56465891888a30efc27386d5076102ee4b58881017509d64bb845104ea22a41dd86230ac203cc3c985a68e5b246c1dd442f92d619f437e848512f21a244b386f712e21dbc21745cf908a173c3f789ec885f1c3c5cb4293852610ba2f4c94f0bd1068e4b4804302ae08044db81a28dff27b43db45c790c60e0429f41a383460dd2220c8b70fc611042e3461f91522a640a1451989e6068220fc96f12ea14644b9873f126e215c473861f083e0afa229cc7908a51bf631489ca8de321dc42988468d67345c49886b31a411b9e68b896512be34843008d030a751ace562894a8cfb25c44ba8629130911163e48510831306245f24335997a334419a40d198c603421f5c2f7074213021c4c97312d2010c4ac430d982a1b446094023804600840d942e392f225cc28c87d9133e2c9205dc97912561a241f58941127615a438880bb111e18c448587830066111433e82e30d660e2418684df11e91b664bc868915711b1e4b98d050c0226920efc85f03bd171e6d78db1116e2afc45d85c68be31b1c2f846c38d86259a119c4eb12e1001e11980068b5b16b401446bf8d7e343236bc4850dcd19c60c3826082c7157c0b1464b859e26aa31dc92b0ff114ee65d853a8c572dac2d6453b8eca256a286c5df07422d7a261c2d306fa264a20fc975126e1f6c20f861f1865129625f83f687d725e442486e1075f1fc44a743ad90c6) (q (ReplayFast.packedGroup 6 0x23fc447878317c62b840e1873b19d62aa41de831111921c341fc83030dd60dd2075ccc719a225c43e08bce819325b4133813e8147028c4b6897512e2259c023824b01d601244b9826701de25ac0de828509b603244bb41e3931a0ec209fc1bd050a06fc05c84da81df25c44b388ff01de1fbc3f884250e7503be4b38975008e092c05180eb12e225b402484850f0622045af401b9a1a331c61a80ef00e2006c00f8b6081df345c6868d1f0bf6331c61a897117d22c544b380711b2236bc6d88a690cf2369445e8ad90bae0e4c15240eb92e209fc4b5813f02a503264b5808b050a27c434340a392e6092c023897512e2259c1468049035625dc4b6826702be26d40e381c5080227c462a80b914f602f40fe8b0d04b2039c07580ef09f2078c0f488d101460324303428d84fe0a344b5416d8aa625b44b8815302da12144c2415d8aa625c413f896b12da23fc447815302da261465f82d702be057209fc96d090a04fa146c96d037a233c0a9427f8fca250c576888f02a6049c4b688ab10d5092e4ba8971035625a20ecc17115d2030c03641ab91fe223c3c188e90a8d066e3d9828c82fb25c42758719150623fc43783c7062e138433a837682db18bc312848d051209fa096c12d033616b455181aa82bb25c447f84eb12da099c1be8aed110a25ac301848d0aaa0a2413f829707de189417d80c30d720aac36d413f91fe2924447896d04ce25cc1be81bd010a125c317815d02b22d9c39c82d70cce12d4155881b05ca10ec0be8956824f223c4a181270c4a18b42a2880510d6103c34c87810fd6228424f4127911e23fc46987390f0e1e04207857f0a8a0a7429c40d191d2184c46d40c192e223fc39085aa8123331c4b880d10121017650a8970808f25d44b8896f008e23fc5fd404792de25b44ba897112ce07640de859f008e049c0d2404792ce25bc4b880c10ede21844ba896911de13540b6831f00ba29dc2f58046824f23fc4738367024d03064b681d9037a25c44b7876f12ce21844ba82850182099c17484db0aaa1a3c30282bc818307644b681bd12e225bc4b3897512d204fc4b38969099225bc26a88ef12da0a143b78861090a030412584db194e18bc5b18643053d0af6473888f18990a7e28d8559057907664b8896f12ce25ac0e1c8810ede23fc1b38bcd196d05b64b384eb0aa622040b641a592da099c219419b805204b20b6c967053e2ea2093c26d024d054e3f287ba827f13243b7868f0fa901c665d8d170dce1acc3008d1f092a12ac038412d97fa301c4b580c515a22de2041c90f0cc501e64bc87ef11b1001e00389790fb207644b8407193d617ec0d2400792e604fc4b8841507ee0d2c096808312f207643f78bb700e205b4001896d04d60a0c003801f003225d4447892b02a625dc62b855711a20adc03c897112f207643f787f10f0625d444788e7189901e64b78043072228742b082af00f2066c054856d0cda242c1f781d309020e220cdc60301be066c23983e308f6040c1f483d3140d066e30180df0336070c07a8103090e0e941d3848a882b000c4b6812d02da054c61f413f92e610544b7839102da010c4bc897103b21fbc3f8878312ea223c001896d025a054c4bb813708be110c2008411027e26545be88e91899110e4b8897907ee25d44478b28882b25e44b881d90fde1fc43c18975111e239c62641d992f225d4447800312da05b4135815303b226ea1fbc97912ea223c495800312da05b413581530fca14e40eccae503b106966dc8d911b4a068a0b2c3b104ba0592003c1a5000d0e264408c7d1516012a129caa504b9068e1fb8654825b25d44b58bad12d625c44bc86830f0625d444789bb0fe21fbc221897912ea223c4b5868313762edc4b98389025a05b41c8841504a62c640d1425392f225ac4ba8253009225c2221c96f11ce313220ac97912ea223c4b5868313761fbc3f889710f06239c62643d786ce18721c4c97512f225c43c188e9111e2eea096c97912d61a0c4ba8ab9025a0fc4024897084fb31143b04201988a243a096c78d12e225e44b5868309a2335413e8201025a227c1f68b28825b25ac26889790f1a25c466a8683025a25bc4ba888f1376239c3f78c4c840325e427e87d9088504b64b5800302da13444bc878d12e2335413e868312da09ac0a9812d12ea24ac447844507ae1004100838887af25c40248978825b25e4001816d09a225c4625804312e625ac3c68cd504fa22044bb868312da09ac0a984b112ea17bc495888f11d226ec1eb833118ea229422284150fde1004096856108da114444084710f32242c612856d07de12cc2524451915e1d1439187490c6a115c3dc84e70cb628f213ec97908a209f2268c4d1000605b44b680b702a60b7c16e8bc689a313444b7878d12f232d44ba44d1800613422b0c97300e20d2c196416d92d225d4474816d113e25c43c18bba87af235431089791256235430c8c7c82db25e44ba892b12d217bc63a888f11d205b418987f108da17d44b8416d92ee25e44ba892b12d217bc63a82af111e23a4452816d000625b41c689bb12fa09340e2868d0d1625ac141813712c230745d18415079e0f5c30986fb0a8e013c1f883df0ca61eac32084cd1519155e0e2868318a1110e44d889d0d5909f64bc894304f9019605b8a550762110c032451992e2151440a89e689a3) (ReplayFast.packedGroup 6 0x25ac22f81bd166101f64ba823b007625cc4bb89f1017e25ac03e80c912d102fe03e823b007625cc4bc868300f225a40af840112ee27c44b88967111e1e0c33f820316e20efc31684d712d21d6413381e280fb25c40d58978807725c44b3803b0aa225dc4bc80bf00761c544b389790d262fe401d897112ea33a411d897712ce25e401d8551172225c4061801b0a3a25d44db807d02d502fe0ce82bb12ea006c05f81a30476259c4bc8551057600d44db896b12d2117c38a897306fa32140e641a3911e068a05fc0bf036507364b5862917f21b940e282730d4e04ac1dd419d92d625c44b38c9b033a1a2456e419d92d6006c0de8ba48187259c3498adc817f1c542a88c6b0b0a046201dc97512ce030c2a9803b017e25ac4bc888f12da25dc4b88ae117c623fc2f2878316e6242c4408cd519d61fbc42a8425189a115c02e88e10ea61d5c14483a90a6a07d43e582f1044e2742061c979018601244b840c3847625e44b980bf12d625c40d5896912ee27c44b681bd037e030c13841338aa61c6447f8881179a15ac08c890b0eba160c3c540bf807625e405f867f12f21a0c4958719111e00ec4b389bb0aa6080c62180790fe213945418aa8807725d401d8979009225c201dc975026608ec01d897712d604dc22f8969082225b44db8267037a284c0e683e9028500ee099803b12da08ec28e89b712e205ae38c8979111e259c2a9823b0f062dcc48581190ad62edc3f788550b82160c1978c4d0ffa1e2c3758742826725d44bc81ab12e100ee4b6823b12e625dc4f882d3090a00ec4ba813312e100ee4b48401176625a44b6816b04b2099c5e3819d00761b2a099c1ab12f101464f887590172014208bc9b7077502e61da80b880fb08ec4b48401136e104428e897304660b4c242837d05ee27641248bb306f20e6c1dd8375073e0d5c0d48419166e00ec0f5807d173502e609981c7022d014605c8051076101b6036896a854b345c3008a38853f223c5bd429d9a2e1b1a13fc97904fe21aa14ac979111e21aa112c96b037e021411284b505650a3647b8b7484ff294c370427592e624a43fd423b92ea259c4b7897112f2239c11d417d91ce25e44478cb50eee05f2138c96d090a0692125c2b5115219ac355423b91fe09b41eb420392f21a0c495867f18f907f63008740829f047c0a741f78da2298a0f4c87d144904ae00c896b00421c4c4e1812a8347336c31481a30f6d079620982708063186c2a88031071d07364b582830e15070e4ef8b86836718a428541af8d261eba0d6c4cf0779068e34e85728337024c1dd417d8df61df4207416382c60eea0b6c1e503c215743f4413f976204fa0b1c96b050a06f400f80210b42271c112401b803625e209fc969173a2084510412d8abe200a083c8e9177503ae3ec8a1881a3223c068401b803625c43aa8966819f25f44b540bf803625c43aa89668147364c096401b92f2006c4ba8971014623fc3148be0814725dc00d89670abe25c40518715110223fc314878300b9028e4b8878300361c544b3897112ea006c09f80a3019e02fc07587ef0fe227b42af8bf90dca166427487c50b221502077cdb9034503ae4b8878312ce25c44ba801b027e028c0678b05017f25ac22f8c9b12e627c4169837d052a021417b83a1006a25a420081bf046626e43cd83b1017e00ec0c580ef02c60b9415780eb0efe1faa075c3bf0b3203aa077c3eb067a06bc0d68202819f006c07789710f06033a077c9710f0623fc3148824819f028c4b58285037a04fc00d897312e2259c067813f0036259c2af897312e2057422640cf93e21d6464d845f03a623dc1d880bd0e0a13e415a834706722edc28640a3814608bc4b340a392ce006c5c989690d261c3c09f855f12ea25c405189710f06259c4b88975003605f442a816c814704642b584eb014616fc2e185c101de066c3c2877f020e253c11d89ed0bf21c0c3f380ce833722042af8847160a161466740cf819e161c3a1416d8d261c3c2af8629127a1bcc0b6887f11f505f64b9813f12ce25d400d815d12e21a4c387855f0b9e211c376887f10ea1bcc0b6c8ff111e237c3fe8abb09bd057617b8485098504fe00d897512e218dc4b7412d9b3a261c6d28dbb0602124c57382f481d712142a8871504ea1b5c29587ed0af616ea051c941111101c6097821c808f364c1ff401b92f225d44b9897112ce011c12580a300e2006c4bb4071809209fc0ae896a803736744b389731a0a25d4023824b01462ec458a8b2b158e10845f4808317e230ac096890f015a073421f8307082e17f43008071027e2e7c5ff896b0a6e25c44f881bf02da17946598cbb01d634f40ae8d89003505b64b681bd090a030c0cd415d82da057209fc1ab12e101c66ce8cc7162a2fa40418bf11856092c4b380a3158e2cac5d88421025a25c44ba896d008e322c294855311021c640fb80ef0bca32cc65d8cd11a7a26bc55f84eb14221714576890f015a073421f8c351a0a0c1c20b85fd12e604fc5fe8c2714ba06cc5c48d0d00e104fe5f4896712e225d4023824b0146154c44081ab173e2b1c5958b150ece1c640fb8aed01062fc46158bb1084204b44b986011a0a243c0568307039a10fc20b85fd198e1e0c0be8be303862f0c5a684231966362419a801a80e3362403840ef8e3225c44d7840112e60df41698c8505ee))) (q (ReplayFast.packedGroup 6 0x76e4b4897912e206ac4ba41b994aa046a07bc97901ee06e43448975018d06e64b88783000e03dc31488ff104a076c4bc897712e625d467481ab0ad211340dc41fb9642140a0edc97901ee27e44b441738b9613d207bc97912ea076c07b804912e103de0fd82b312f225d444780f70fb22f9c27e8c1713a6096c42d897102be07ec200804304d625e411e81ab164211f43658b4903a503de159897712ea076c4b980f7054e06e44b840f78566057c0fd8401008609ac4bc89751256223c0ed800712e22f8c57088ff0f0622042758cd516da03dc0b9896b0406159c14841d387e2140a0dcc1fb04d6057c5a480430d960e440548b41080225e4495888f000e23fc0e9868304061cf461d84450c5a13a445481b90d61074e0fd839104d6010c0548b41080225e44b581d3050a089428141b983720eea0b9c40112ea06ac61c812104d6057c5a480430d960ae447f8973111e018c15d87ef08ae10943a9849d0e8a1ec4179871f02e60fb41f3891d097d0aee3c1815f04d62b945af860307e22312159c96912ea25e40d58970854f25e40d589708543226c44e88cd07b1076e4bc89710f06303c570874f1822076c4ba42938aee14ca0edc7e5089a01e44dd8899151507360ed81cc83a725ac14280630116074c25f419592e222043c7853e81ef06543cb8791148d01ae16c8391168212fc03580df01ee097463442918e3229142fb853d09b2197a136c76f02d509660448482849725a41358b1f118a2d1a124c969173a2fca121cae30ee508fe2a981190b12242a11ec783035908ee55f8525054216e44418440846b3674532422f897e140a0fdc1fb12e625e43ec897512de25cc42b877917a2107c11a85dc844f15b45a9422390fa1152019c88100662f04582843683f725bc0fd8979053e25d20fdc1fb12ee25e44b8822302be09ac031896f0ef2335444081f511fe25d4473888f125609b45058c4d0c5a000403c8bc1151a07144fd812107d20f7c57c84fb0761089647f88e7111e24ac31b826d14162adc31681c518f9088e4bc897112d206ac4ba41fb92ea25bc4b8896b11fe25e444785bd0c5a080a0fac5930ef233543ea41e397622ebc4bf81fb139d073657482568383220462741b39a2e180448441af92de25cc3ec8521005e09e20d6c56d1939068e3a087f7076506762b684a6832b2bd43ca8c250fde096a0c3c0751342111c251416b8fb22dba0b2c4f902c903264b6826702be26d2061cae90c0502fe05f89870192124c17a80c31b121032005c467001500a63158029142e11ba0b1c79d0d7d056614487150d81055631288bf0849053e29687dc824f0c7439887b1062a12e206dc1af12d9035e00b81590525020e487842f010503266dd8300818736ec2ec40bf9b26369205ec2c912cd025e0ca896c80e7003c0394009910e002203dc02100f5025645783e11335021660c8b7480ff224c2fc851680772f0c5e281b50e49006e4bc803b00361f944b387bb12e101464bc89251272201200dc96712f200ec4ba801b00fe25cc3e98b8300a2262c34d869d125225cc40b8813103a283c2b285cc80ff25e44ba801b12e600ec02887d3111e262c34d869d010a25dc4bc803b003625cc3e98975131607144948051174225ac447846511ee1a7434d862904760b5c5c1896712e218dc47f87d107560e8c4828a3309d201fc41880bd0e46283c157823c810b25a447480c312e101fe4b5807f045a088435a401b803625c201ac12f1611006e028801b0c5226144ba401b84760df404a897500a200ec4bb897912ce0b4c4b8801b017e25ac09b803512d226dc20080c9037e036c148808502aa2e6c25a83b1111e18a431b82ab04860a9c326855f012e1a940a78273047e0f0c583409792d606fc04283b1096a2e6c4bc822501ae071429c86eb1252025a06dc095007601444ba801b006a25a4064897112f2259c2a88715110a036c2c5852b024e18a402841278f6e124434d858110cd00d64b3897900a202fc4bb819d006903264bc80c90fca32ba064c157030e12144ed40c387562eea05fc97500a200ec4bc87e5159902f6405880f091d025601d80510db225d2028c03b12ce014421880bd003625c4028897912ea24a401d87d312ce255444787d112d611940e0896911d202fc4b581c112d223a44b6828312ee04dc11189290fa62a1c447897112ce12143a682c109d62b042aa88ff110a025439781ac817f1ce430c80be817b02f44ba40bf90b621e43c18b71109d02f6028896710b600ec2a9869512f2223c597405192e200ec4bc805102a6259a03ec9e9143501464ba897900a2223c03e896911d2184c39c897080fb02f403e81c1003502f64b5803b12f201444b8812680fb25e401d805115721a2c346888f12e223fc1d587dd09d614b2028c051047625cc0ae896c80a325c4028803b12f2259c576896b00fa06ac4ba407d92d2070400d405192f2259c01d85a912ea23fc4bc8ab9111e1a2c1d585190c4e20641c6403b92ce00ec4bc875512e100ee01d897712f2259c03e801b08a608bc4ba897112f2012403e801b007625dc4ba897112e625e411d8051035625a203ec97912ce2f6403e897912ea01244b8407d807625cc4bb80bd00fa1a044b340bd92f2259c11d80bf13e225ac045828503a6117c4b887830496030c11d80bd02c5030e3ac83b0817f) (q (ReplayFast.packedGroup 6 0x6d45e28bc303760db40d8896902be24cc111897300ea05044b4815f04ce010c555817317020dac1a9847b13dd088e111896e86030e44431863f12dd0bc60e281bd05e209fa17dc7e512f105e64b98447041605e419542f5817a1e8a179c979038a06f438082f1806625aa177c38117690bb63f28978850709a442c828303de210a16ec97904fe14e4493853085b315b42b4851e859b25e434981db0bce1742164c5e7154d0b0e4bc88050a22071412680330255044e336825d02250a5e4b585f70aea1aea136c1610c1e095a084c38b14be0424069426b8ada15a412b42478c1e0ef453b84e3048e112a129c32b14ce194456d42458d26248a11ec269016e33bc460423192e223fc02e421b800e01d41c0826913c62dfc02c819a83ef08c40fb896a825b25bc3bc812c83eb25e401989a683b7076c4bc41f192f21fc434e886a83df15b42b484da83cf25ac0f38969037e25da0f3c1ab12f1076e0198868839b1f6460b418f92f21a4c01987d904fd05ce4b4840106b503e607c833282df14bc2d885c902e5053659381ef0879046e4a787f104fd043e37586e1075e25d2001c0030035035e07c810e806700cc4b840bb8152073205cc861098901e60548a9480df25b4387829680b725cc1c08324806725d40198943009100ce0198969035625d201ec3b915162c02019c97500de00cc17b801b070201d43c180bb146e016c0228c97008600f40b784f917020cac1578beb106a26fa02dc9770036250c135815f00b601e4019824d146e046c44088d700ea09a41c08b7f0b8a26742a98b1280df2eb44b940338036016c03c806f017609ac0af8269175a25cc03a80b9175a25cc00d805b00f21e0c135815f0bca035c0f881e700021fbc0198a9f1539035e3c1888115ea239c4478c4c817325bc0218aaf0722037c05c897312de0e44021806b163212f205cc99d047d027e5af83ad118101e6037826b003602dc33680010f062b942b6888115ea08f4486884712e6218c4ba889511ce3132037c05b04d6057c00d8977146e0ed405c80d7027225d447f811d038e0fbc134888f03aa04ec03c809f12c231f4144806e80f31e0c4fd88de80df079c0ed405b80b625cc5d6897480b7016c135896f003628dc05d806f00f103b600381c719c101e624283df02be001c0fa807907de071c4c78ce112ea0114375888f0f1631f203cc4850f06220457a826d0bca23fc03a826901da1fbc212807912e9044e52a821a81db2fac61e825305d901be00d878315ca1fbc3f8890d12ea239c626405b84d60f7c0af801b12ee044c4b9897513e2016c33681ab06b5016e00d811312e60e44135824d01760fc41f183df07d2010c02d80ed00de09a43718b4101be1714440855309d62842089cbad12e9016e135814d0036010c1ef83f1090a057c4bb807513e20e4402d89e302261794557414d92e62eb44ba411387be006c572866d0fde1fc41f7835b09d6117202dc26900b601645a581118cda037a076c01b12ee0eec15a83d1029a05244ba82ef175a312205dc975035602ea066c3dd07b6144a05dc01b04d6001c08f815f04d2093407680bb041a0b0a05dc01b023e057c13489770176311c06683dd07b606440798037022502ee00d81c9023e057c13489770222057c00d826907ba0f6c52c83cf01762952088c4fb031e2e6c52a81111815044e15b8a5481db0914076811307ba0f6c1e742c392e62eb44ba410f821e0812096c97310ae04b2160c76f02d505464bb82b502a20f4215fc3910b8e25ba0eec47303b90af65958be90052031421082bb861a290a159c30d1242251c27984d30cde1402153c2dd16a104b64ba896f0e7e0afa08dc2f7070201d424280b704d21d641d089e113120b7c16e83b502e2071c5bb811b04c213041448cd914ce04b44b4416f92de239c4c587f3171d013616f816f00990a162448a270d9e2fa4142876085471af4590881e852f11dc4b6410b807a042a148c5d30baa219445a88b311210a3e03780f501b108be4b4826f12de010c200835b163e08bc0c5428580062ec2135ca371989092e134896f12d22df45a48b3300860474200822e8007001c001896c84932ec412442478cc228b2101c007048d076e0f089cc820302dc08040f7951612ba003c97101ee076c0038979090a01244ba41db81ee001c242897512e225e44478ab90d161a340aa857282b312f42c740c192de1c6c0218aaa80f3223c505400782b2001c4bc8975111e01e4316820280f325d4473897112f2223c3b888ff11bd001e003897302b22eb44ba400792e209ac4bc8007009225d2003c1db12de010c07b897902b21a0c05b800702be100438d82d302ba12c45398975049601e4060426b92ea05644bc86831571089642b87e5166a2ad20acc96b037a25c400384eb044a25d44b588ff03b603dc05b89fb02b2197409c826b083a1672135c0b712e225e44b589fb11fe1e0c024882516a908960ed8971000e25e44b580f712ea1b64447892b044a17b4142422592ea08940e28ab8844b25c400381db12f225ac07b80b712ea1b646028bc90c5e223c395896f04d6233c0ac822515710a164ba80b7180a2f24317872b12de0e0c47f84eb059a0bcc0ac88a50f6229d4157888c844b25c444284eb11fe1a2c3468297075620c42a68627051e1af418b82a3086a149c16185cb0a95) (ReplayFast.packedGroup 6 0x2f7c281406187e20146410896902be25e4030805112e2002404789330d361a745858821001225c4028808f016e25a41338363178625bc200804305a60e0c07581fa811f25a40af8267110209ac3c180e080c30024030898b12e901864bc87d90011014600489790fb200b44ba403b8ba2051c140402d85e225e2004c82112d225cc4bb801b00ea00b44bc8051007625d400487c905ee0bc4447877900c20974552886104b501864bc81bf03aa033a004c01b00a200ec410896912e6057c1b6836309f200b4003826714c22f145e1806103621a14047882112d225cc4bb801b001200b4028836d06c613e403a806103620cb41548005007625d44bc85d102be001c1338bc51786298402280370302295410681f7111e1e2c04a824d08be1d0c4b540958ef2239c44782b5068e2a5c04689710bea18dc31286470c9224cc5e08543042613fa047c973003601d4196814912ee0ad4157897912ea174444788e70cae145421583dd019a0f6c09c8c3702a225ac12682c90e3214940e286bb046e0832044c94f0e850186410896900422f8c1f9403b904225a400d897300a207740af800900ea0db41b184f9005a001c4bb8267178625bc4ba80430ea205cc62e889502fe037c0448a1d18d20d5c0f581f302262d040308105020629ec468803b09da2c442a981cf15a616ca044c96902be25bc0b98043080225e403a82670f920bf412e82f1045e02244e04051801225e44ba804912e100b64ba8973003602544b9801b072225bc1b68363001213e40038977104225a4133815f12f202743e487f10fde01444b98977001225e4410896902be006c1c08863072225bc1c5839506da0d8c27c8267036a2f145e181bb14c200b40d8800503ee023c23d8aa10452061c0bb896b067604f4019808d0bbe148c34b8c2480a301444b98979072225bc1c5839506da0d8c27c8075104225a413381b5178a2f0c0dd847b1542061c223844f055e11ac10288e7049d01460608051056a25c41f9876f0f7a22042d340c192e625e41c8896f104225a41c5839506da0d8c27c807504ce06d45e28bc303762a840c38447089e0abc235820511ce093a04ec97300360e444b78779153d02560ce8978811f0ad44b9897902be0e2c1ca826700a22a841148187088e05dc4b5833b055203b4019808d0cda2ab4291405188b20d040e882d9057e25c2016c39112de08e40478aa111a211ec0e8897105b2171a004c973003625e40048381072225bc431854912e100264ba8973001225e417d801b00ea001c410896904ce0d8c1b68bc305e202540af802d12de1004021817318ba22540bf8051013a006c4b78043080201d4003826701120b942a982da813b140c4b8878d143501464b4896f0086057c06080890e3500b64b982fb001225e404a882112d2057c178801b00ea099c5e28bc30cee19ec447805101e2223c4108969003607740af82f100ea001c4bb8267178a2f0c33b867b06da1a7c0df827b07fa0b743bc802d034a0fa41f18227013a0604120820d12ae0934298814310be084438484fe81e325ac0198acd12fa30241208933124e1a6434b8181044e13bc017809e813b21f404f402d82be01d41338485016e24cc18284b504c21b7c4c48037005a08f443e80f0812b25cc410896904ce006c03a82fb12f202544b982f7001102564108969053e25bc02189710f0621e4572809e81130c6c0988b2d01260442004c97912ea0bec4b9801b00ea001c410896904ce2f145e1867703760bc404e869f001225d417d8973003601d4019827f0d321a5c0be81b1011205f44ba82fb006609fc34b8699159a006c1788007104225a41338973013a0db443e8095104225a40af893312e6077444f8897129e0c04111409592fa316c3758215195207bc23f8863158502263b4888f12de25f41c882ad195500260448021041208b41db83f30dd61124090811d030205ec0f48109033a223c00480df01a62dfc02883310aaa0dfc26f408980360bec4ba82f1000e20844b4826712e6027434f81b5178a2f0c0dd8685012a057c086808907222a844b7847b03490226410896912e6006c4ba809d012a25dc0df815f00ea02245e28bc3037620844b4897300360bec4ba82f1013a001c133869f0d0a02540868977037e07740af81b100ea06d40d2847b06a60cb4154801b0cda01d4003826718de29f427f8aa502fe0ec41068213120d022612588950112241a084c075104225a4133836304f60e2c08480df16fe29f444a427b904225a41338bc5178606ec01d827b08f619c423f41e9803625dc081806104f612ea0d2c26b16a504360ee815f00ea099c24280b712660ba44de8569051209ec0f4887d0a4e04342ed409592e6223c0ce8b7b012906761c8829f12dd02560d88973104225a41b18bc312de010c1568b8114a202520bec97505f600cc04e82f10036001c410896904ce25cc116888f18b5027617d897512d60274375888f12f902764b5897505f600cc13f86970d322b34178801b12e60c0c4b9801b00ea20844b48267000e082c4ba82fb159a06d45e28bc303760274328823912de0cac0be838110da2a8423d802f033a0692181c1b1060620844b48bc304ce006c003897300ea081c0bd836d06c624cc27c801b06520cac4b7886d0a9225c2181c769111e25bc4be8391055a0a02111c82112d2)))) (q (q (ReplayFast.packedGroup 6 0x25c41d8803701562a2401280a10e360efc22f89790fb2022c1d0859900ee1ccc066802112ea021400f40cd81560eec5268a9506a20e1c4ba401f819e007c28340a189da25dc22f89790fb202ac15780cd056a01c40e286930d1201dc05083bb064629341a88b02819b0abc4bb845f12f21f6404583a1015603341ac82f7152a2c0c06d897910262044370869b0d3a23fc0db40db8a0e0ce41dd882b10520fe40978b0900ee144444f83cb048e03fa066c2af01160dbc6438321104e2c0a038c45f12f21f6404583a101561b8401980a701ba16941dd80e700e1029e3ec858d10b626cc409834c80ef071434988f68063006c13780ab12f201ec05380310fb2036c34980cd00ee01d4072801b17aa25d2072c659125e218c49a885b12de332c02182a312ee28fc47b40db8616005c008899101160e8405589790a221b844bb889f049a00cc57982b71346321c47b8813055e051c190880102b2182a018c0a70616006c4c882e904de022c1d080ab12f225cc1c0807519b2036c4b9801100021f943f8883f087227b432680311406088427840db81b6326427c8a4d08c20cb206dc08b074225e44ff86e112ee00cc15b828c819b1f64000801b04de02ac03d869b0d3a32642cc8b3513da0334137808b074202ac1c08cd909f229341dd87a90562334c5d340cd819a336457d83830ab625ba066c7d9003609bc1d080ab019a1f64185801b199625d41588857005e137413a88c70996203446e40cd877625d45268bd506a2033a053c30b003609bc04583a1015625e403d89d5014e071418580170022264413789790fb231fc370889f12ee093457982b713460d0c40982af0642283c2be87171999029e4b98381046601d40408cd913fe029c3f28c8112ed029e0e2808b074225e428886e112ee227c01982b7010a2e9c09780f306920d140eb840a812f006c4bc8097014e25d205ac01b12f225d4053c6eb015624ac065892912e609bc1c082f717ee2b5c01d8c22812f0e8400d80ab12f201ec4b5870f0d2600cc4ba827f031e02563f787f1107e25cc4f6867314e5023e38a88ff0c52098a03dc97912e20b4c4b7863712e9000e001897880cf037c2e288c080330e044d48103193d000e00c896b0006006c4c88872809b1c544968a048063083c350811d09f2069c1d8812517010066349803312ea09fc0268031003600644b9838101d610046428066809b25bc026897080cf25d44b980750d2600cc4478c8d059a1d2c4cb8066809b1fc43f7804d0852036a033c26f02ae1a9457e404d907a20ec41a80310e2215a400c8693006603ac00d804d0ef63232026c0b7090a1d1c4b9838100ea1a4c019826f02ae1d2c02d832b055e051c4cb86a30806019c2d1807b0f7a02f45f78c610612093a018c569003600644b9838100ea1a4c019826f012e02dc4b8897504fe1fbc3f8883504aa185c35b80bd167225bc31c861b0b46023c157805a803325d43ec80948007006c053856905be26a454884ed12e202d401b826f02ae033400d80b5009a0efc075811f12ea000c0c780330d2625cc08d8c8d00ea0bba001c01b12d621646188975023e006c4b880b5009a03ac00c800306ba0d94018896b0cca2c2c4b981a7028203c2018cccb01e1000e4b581e50006006c42c8975023e0b7c5488971016a013401b80eb04de055c3bd837b01e2332c3328b0b0ede25cc1c082330d3e2d6427c803b0352319401880e503160abc5e940cd819a15a44d48a9109da25c41df80330d261c445088a230a52041421e8700820b04144b940cd92d621640668b0b12e601d41c08b5901be040c01887730b6e06444ff808d032e0872082c381020702d401b826f00ea319c5ac40f192d60eec4ff812a81d7006c001826f0f920dc417b897912e61dec0fa896b10b203ac02689710ad228c46658c31019a047c51483bb0dd60b0a075c7c912f21dec0fa896b061e21ca03dc38104de02ac03a8cd9137e168c5a08a71132a2bdc1dd4019803225ac4ba8c908033006400d88591861007e4bc83190ede21e446382250be615c434d8b4e803325d400c89710036007c4b8863712f1007e00f81ab12f1007e137815712de007c08f8b32803f25bc6658116803325dc00d807b05be26a427680a70ad204dc0018019004209bc00f8a290dd608b44b889790fca1dec23184650512087c51140cf82523254581407b90e6000c00d826f12f21f9400c8021003e28a4375877b1742119403d40cd92de010c665820304de100442c8157032626546188ab0818306ac4bc409d92f2223c0fa4095925200cc1224061835631344b4840902be0d6c1df866d07621d64461808d0ace139c0308a22811f043c64640678f4e0bd202cc19912e5015602a805901bd01861448711157901464b884eb04d2057c48a8c05133a07144b58a8100661c9a004c01b12ea00243c18970801300240288979111e0bcc410896904ce018405b8979196a25bc1c1888f0df6325c4108969081224a41b1836d12e223fc47988d30c5e18b431289fb06b610ac3f08955170625ac126812707e605141b48acf06c20f040aa806680c301444bc888f0df623940048bc5178619dc33d87d9170601844288531009225c2030c00912f21f6412d405192e21e0c0308051090a00244b881ad18be25e4410896906c62f0c160884b04b625bc42e84010086) (q (ReplayFast.packedGroup 6 0x25dc03689f100de25e41df8a55111e018203fc1910bea228c03f406d99d225d2035c96904de0474476405b80ea25a4137805b168a047c0828b1f15be2f7403689b8803f25cc0a0896904de25bc021808b013a25ac00f80a505a20fd40b98b4500d5029603a896904de25bc0218b19141212f41558a5d01be016c052815a81d703ac4ba40d394821624069419992e21e0c47f882482b725a40ad822e803f01d400f897880a3014419340bb84d202ea0cbc0af002a244a034c06912cd0366139859701b1020e04182bc811300cc0448978807b27a401e419383c604fa0c8c0330eb5063e4eb896680f309a403c418798b225b201dc0cb007625e20c0c0b7044e25e2098c03302610346068897882ff0a3c4b3410b8216259a0bec25912d505ae0b5897882f709a45a441778bce25e20bac1bd186105c61348b7e82cf00cc3a1414d8f9205320acc30b054d05560038c2680e3278c03882ea824701d4134838116fe048c0a982d7159e184c317835a82a709a403a800701f20e045bf89e3028a059c0b4821b088e11d20a8c09918d1053615787f5170103a60748b2a828f25b40038be9015a119c12f8bb0828725b45748932800f001c00d41418406006a09ec7d912f104e60e689788263070c4bc412f8f8e25e2019c03312f104b6150897882570a7c4bc407d80fa25e2094c15312f1049e0d58978824b0c644bc411b85c625e208bc24f12f1044e1cb8978822330844bc410f99aa25e2086c76912f104262cd8978820b32644bc41038faa25e2080cc7512f103fe5948978809301244bc40fb8eaa25e2079caad12f1032e065897881d718dc4bc40e7981e25e2072cc2f12f10376287897881b718344bc40cf975625e2066c57f12f1030e3f78978816b225c4bc40ab889a25e2053c7f112f1028634b8978812f1a644bc40958fbe25e2047c7d912f1022e4478978810322644bc407b90fa14ac36e85af0512240203bc97512de239c096406984d201a405788c080e30abc354405d8d22010c02dcb45167d014658d8252804f25d44bc8003035625a200cc97112f2000c4b480190536016c013896b0d2625b4134869712ea20e42b6805d00e20064013896b0d0601d434981c5126625b44f9826900660a6c41f856700a2253c0448bbd18b609043758ad701f631a2038c96f14e223bc2d1873515150176013896b003225d414d883f12e6159c5de405b87060e040d7402780320a6c0e2856d000625a42b485670aa625b443d8269090a24cc26d897904da28340138289050e04d44c889f306f601740008c4107720b2c16282c712ea25c42258b8b12ee19bc13b8b9b08be0a9c47483d1055e229c17f84b707a6032c1c2404d8b3225e200cc019009a25aa00cc019006625e2026c83f0ada26442b1807700e201d417b897912ea016c2b1804d108220e4001896916762c9202dc05b0d8a253c4bb8571054e0172038c563009a01c203bc563009a20fc4208839000625a4157856912da25e413c896f020214243cf405d92da121402e4071907e2104001896904f225e202ec96d04d2030a028c56d0ad2154c4b6826915dd013641f85630ace01342b4896d0ada00644bc803312d609a4242860302e2009c0de80070aa60e0c41f8075096a2bc45f58ca9018e25d2026c9730f9e25d201bc56d0ad2154c56a896c806b0e845394031970a25e200cc83f04fe25d2001c01b000625b40af8933003220fc0168974803325dc001801b12f200c43e4883b107a1f643f787f112da057c49981c70392262424280b712e62a3c1cf838113c20dec03a897916aa25ac0198aad14f20a243e380510656099400c834917360fec3044031800625b400d815f12f22d544b58033090a02dc556829512e9007e137811f19321b145fb4003803e1c542b48971006200d400f800312e21c542b481c1023207fc04740358f0625c4275888116da123c18b8a44806323fc4b8401f92f200c44ba818f12d624a400f403192e60bdc02680310d2600cc4d3801b12e60e0403d89e1090a0532018c3a112d625d4018801b015609bc4b9838100ea33640268071016a207403b86e0806325cc03d801b01562a3c23c826f070201d466c896b07ca0ba40268071011a05d405a864d006201dc04089b90a2227fc1dd8897113225dc19e8b35025e320c01a8349068a075c01b83c914d9013600d87c900ba02ac02689790fb21a4c4b9896b070201d41d0826f19b201da026c979003601743e4807b0fb225cc1c089e1090a013202ec071053220f441f883b00061c544bc87ef13da25c447f805c810b0c8c5e5407180e232244b8407192f201ec00d80ab0742025c038896b0e1e1a4c01986e10fb20252038c0970742006c055897904de0ba400f897307020bdc03a8cd900ee013400d897901560ba44c88097006226e400f897307020bdc038808b074214443708977037e25c44a2897507621dbc47e8899077e2d6459a83b90b1a1262038c26f12e601d466c896f00862abc5a08c69045e3264038403588be00d203bc97300ea09bc0458979193213e452683bb0282321c4bb40718c1e1b4a00fc01b003e2f544ba401f92f21f6403b86e10036000c03d826f05d2264401889b912ee06fc4b883b1006e02ac544802501421c6c22f808b074201c4053897511ae007a03bc01b000601ec13782e9132200c44dc8977037e) (ReplayFast.packedGroup 6 0x25ac1868921128e0acc27984d301fa02e40464021804200746c48b61078a024a01fc01b003e30ac04d8009173a2ff414280c514d62d5c68f85fb000e2fa421680ad09121b2421f87ff171a28e4255813f13621f343eb84a9008d0056008801505c225d400d8973000625ac019811103f100564ba801b013609a44b9839100ea02a45a0803f0f7e004400a801b055a000c4b5803302221b844be805f016a0332009c01b0026005c0e38142802b026c006815d12e5004604d896f001a25cc0ae801b12de25cc1c8809b00ea02a4001826912d600cc008803f055a25d408881f88023006c4b7809b12e60e4403c80430072011413480a902fe03d403a8011003625cc4b7839100b21d42008ca5512ea006c4b48003013609a44b5803303f2022c474861300220174090863d002a03644224059869625ca001c971011e026c3e48003014601644b78975014e030c03540a38136000c4b5871900c225d405380c312e201ae045842511fe16f2030c01b011e25cc006896900ea09a44b7839100d6010c44a88c100ce154c08c897080070184001896b00d225d2001c96f000625c2030c01b12d6030c053809b011e25cc03a826900c20e444ba80db014a2802030c96b12de01a44ba40038036000c4b5809b011e25d406d8a0100c225cc1c880a90e3202bc059856d0186029c5158075001a09a43c28a3311020464022884712ee034c4f880728017006c00f8c2b000e2fa400580d500121c1c4b889031966179405140a589ca29fc2a780bc80b3006c0548973072201d4006826912d2057c0218cd902f62d0402c40a3962e020a034c59300d1000e001813d0019000e4b8800312d2049c4ba409d834206ca023c0470145010600d89b10576010204dc01f12d902660458106812b177c1d0884c812708d4077408d8f4225ba03fc973001a27c44bb407380362e6c3368ae90371007e2b4801e80e30a7405f406f94ca03ba036c17712e901a606d8a0080cb2c6c0cd40618036023c62487c9011e0cda02fc16d12f101765258978809b21c464b82e680532fa4513804d0052304c60a836d14c208da02dc1a303fa25ca02bcbfd12d62ec436488b9177e330a027c53b03bd012e03a839101bd01062ca846912d500ee68289730c02077a006c00d12e900463c48011026100562bc8292801b00344b4835512e100364ba812b001900460f681e1032100364b98971001a1f244ba808b05ee003e4b7801b009e03fc4b6812915ca2aba006c97112ea022c01d801b028209bc4b9896f072201d4007817900b600344ba808b12e201840218011009e25ca008c96d15d62f5c0b88115050e23fc068801500820f54036801080771e0c087802b92e21e0c47f80ff09d6053a00ac96f00360f840c58063024500460a9818a801f00344b981bd009e25b2006c00d038a25ac0198975011625c43c182950186029c3ee400d92d600cc0a0801b12de25d4045806100b609bc4b980750722010c0bc8015001a003c008806f00762b3c0588073008200ac1ea8a5b07760264049809b041a316c375812f029a04840ed851501e601c4080896d10e211d40b485e2807725bc4b9801b0722050403a806f0022003c1df826f02f2016c4ba808b12e20184021804f0f06059c4b689ef0dd600ec3368ad500be01741ea8a5b077613fc02580570396043c4408553197201b442180650316030c236406598e225e2025c13312f100564b5801b04de25cc03a896f0722010c025806512d6012c00a897100c2016c4b9801b12de0e44021804f12da01a40578197157a023414480e3066e29042a985b480cb037c5ae80af00c901be00d826f0086037c5ae80b300cb155400f896c8097006c137897312de0e4403a805b006625d4045897100c2046c0ed897d111625b404b80a1009601bc557825709fe01fc4b883ab00b6006c045897312de1f74189826900ea0e04086806511d20422032c96900ca010c5bf805703110196134800700ea0bdc1c0896900862dfc0c4811501f201940c1820f02a21f644bc406584d201d400380f912d2010c17b835b02a60b3c16a82d700ca109404a805880ff25d409480488097076c4b6801b04de010c06f8b5d02e202a42aa890b1102059c2c4804a80df076c4b68973072202a444081670ada139c5088337148101b6202840680c3050408f805b003609bc4b9807512de25c4030896b006601b44ba801b04de25c408f805b011604ec309873880db1ba44ba80f901ae022c0e286eb09ed018608f801b04de05544ba896d011604ec314873880b718bc4ba898512e1013e4b78c93003d01064b78973055a052c020404d818a1dac6148009100d007e4b8878312ea022c00f88f3024e25a40018c2c803f25d400f812712d1007e03680eb003625cc03a89770f0625bc072804304de000c030896b08be007c2088b0f08a604dc02687c9115a22042738c6b02ea01ba026c97700c225ac22f806d01d605040df800312de100400d897313e201d43c180e502ae10445878137014e030c3e488ad085201340ba899919be03c40be804f1359007e4bb806112d601b407581bf12de100400d804312e627c44ba878301ca049c03f801f00b61f2419b407f8c520662037c34f01a60cfa030c975011600cc04e81db03e2030c214807f12ea022c01981f1013a030c075896f003614143c1897302ee))) (q (ReplayFast.packedGroup 6 0xa2409380030036007c4b689710012079c03189690016063c4b783b1000201aa00bc98500560124572862f0ac601ea009c01b000625b400381bd04d201d410586eb041a048405b8271126607644b4875f02b1002600d8011003e25b400b856d016e0024421888112e100264b8800312ee117c001801b003e25b400b80b7002215b44ba8009105e220442387190232162427580cf13ca0afc053808f01861f2405780b300ea09a41a3801d12d201a4515896f00fe01cc06980db0025007600d800300ea09a40aa81bf0216059200bc0030036007c4ba8009105e25b40038075002206f413484db0512085410c821704161bac00b87c905da029c044856709ca25c444082bf0232019c0228977084e0d1c0b08611126625a4030884702aa290405c40178036000c00f896d000e06f413489750012136c10a882f0066316c13f8081016a1abc07b8970802b079c4ba40118f0625c2005c00300360e4400f896d00ea20bc1348043155e019c2a98118800b013400d4003800a005c0018b7312e1001600d800512ea002c00b856712d6000c00f856d013609a4008818d006609fc066801d12de25dc208856301122e544b980070aa6032c00a825b098a1bac50f809f00a6019454f81130292323c4e282b903de0fa40cf83cc803b006c00b856d013609a400885670ac625ac4ba80890196154c001801504b6131400386eb172a25cc50f809f00a6339c032401592ea25ac001803304fe158c05089e912e100462b38563000625ac01981c50061002e4b58009975a0032002c971003625d400b896b175a25cc00280110e32000c04d812715ca08fc6714005800625ac0198025003625bc00b8011027225cc6588d05003e30ac04d800717d22cac20d80ad12f61b2421f800917fa289c5d880030ef2096c4308b17010614ec0108005054a002c01d8d3d095612b403a8015153e0c941578d9d11d6164c309885f10a625ac019871d04d2071404b80cd040e28ec000812111c61b34011866d01da25d46c4811707322e7412489eb0522007404881b300e1008e00d896b002e25bc00880030ef2096c42980330e3a217c01086130b26025c51d88e30d9a040c664809b04d2001c09c897300ea00540e282071962341400f8c2b17d22cac20d80ad12f61b2421f800917fa289c5d88861162e020c29d8005054a002c01d8d3d095612b454f86011a2e02e44608a6700ca0614011803e804b0a544ba4005803623ac30980170022000c3bc825b10be214c430813912e6005454f809b000e01d4006896b00661c7438c8269030214bc43e812d12a202e44608a6710d623c447181c5052e081c0328121030a0014320864f02dd008600d809b002e2ec45fe800717d20044595897b144e007c615841b015a1b2421f800b12de04e46588d050012000c3bc825b10c22c5c041853b007625cc00a8a9f00ea34f4134896b006625a45cf897501da2a940c9801d052a00b402d8d890956126c01280170022000c3bc825b10be04e44b9896b0e3234f4073862d0ace139426381b31b3a08ec0104025819a0004336825d00a100865ed806e803b006c0088b2b0136001c0048bfd010601040b1401792d6005c0068bad12e9005e01389708027011401e401180360044001809b000e09a4009897300ea005458d802d12e90056001896b00661bac0fc8974802725ac5d68974802300444b58bad12e900464ba801b001a25cc04d80a9002a007400b801304d201d425e80110172000c242896b0142025c0178845004200943cf873500d625c2012c01111ce25d2010c01b008a15dc48f401d800625ac019827f12e9005e00d809b001a25cc00f801705f202ec0e2896b006601b200bc00d000625ac0198017004209fc4ba40178036026c054897304d201d400984bd002202e4001801712e21dbc04a4017802e006c4b9809b0152003400a826900ea004c25e8011017225d4000801f0136000c4b58033005a09fc06480a1012e03344b4802f099a23bc3cf82af16a225da00bc01b12e6026c0548759002e0074006801f04d201d400984bd002202e45748187004a0eec4bb897101ba0d7a010c01b003e026c0548269038a0fd412b401d803600344b989890069005e00d800d12e6007c00b81c70175004e4ba801b001a25cc04d80a9003e001400e8015002234140018269005a136c0098d3d004212ac4b8801b01360a2c5d8896b000600cc13f80a1012e00bc00f80a9005a051c6158cb1000e01d45f4800917fa080402b8cc3087e289c02e8047173e09f4014853b054a02ac0928a8a8043006c006809b0152007c001802d028e09a426d828b002225ac019827f0142025c0178013009e34f422d80210022005404d8003005a004c0068d0512e625c400d8003013600b400380a9003e34f413484db05162ec44b5803304fe025c615800917fa08046618059173e09f4014806b024a027202ec01b01360a2c00f8c2b1526000c0038be917fa031429d82a500b621e403e8163075a2c5c5ad89b101d225fa027c01b12e6026c00f8c2b002a32c40038be9073a2a145d88601000a007400880751a0a00245fe896b12e2080402b8cc3087e289c383804f0052031413e8047173d01664b58003006609fc0508097005e0262009c01b001a25cc054801f00ea0e0424282f70742004c0438378808f006c04d80a904d2) (q (ReplayFast.packedGroup 4 0x4400f8975172a022c03b89d312da06f413480070506136c14480090aa600640b5800b024e25c2005c003003625b40de896902be010c48a840102f62df45ef81d28013000c00d882f12da06f4070893302c208c2003c01b0022007c4b6856d016e210a000c001014e030c4b8800b0036001c2b6801f0002023c0068971057e23fc275896d016e00240088195002a25d444a809912d1002e4b7806b12e9001e4ba80010186029c0038977001601ac4b8400b8006006c00f808f001a20bc4b68269037a136c14480a70186018c03a896f00c20e444f883b107de029450040078006006c000808f001a007c4b681bd04d2136c03a80070002029c4ba80c300d625c2003c96f072200dc25080390096019c121400192ea000c00d801f12da002c11581bd000202dc1c08135000e09c44b880c112d1001e00d80030116007c4b6800700ea00440de8269001a04ac37d8871192e0014446814500aa0212000c08b0022003c001801b0116007c4b68063001200444b8809903ce00044b4400f82561bec474896912e2003a000c01b00222a7c00f896d00ea09a44408ae5021e2d7c04f818f192e0ec40008c4c801725dc045801b0006007c4b681bd00122c8c4b884eb002e006c001801f12da06f44b8888104d2004454f80131086043c5af856d03de) (ReplayFast.packedGroup 2 0x2200044b98007000625c44ba80c7009226143e882510155000e4ba80030036007c4b680b7000e00044b98011037a09a4045800912de0e0c00586fb0c2627ec3178871192e25a41b98b1f000a051415180fb12e1002e003898512e100260958007800e22044b840078036000c0008973011e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084008000000000080008000000000040010008040000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084008000000000080008000000000040010008040000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084008000000000080008000000000040010008040000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 78, 87, 100, 114, 159, 175, 219, 230, 235, 250] 0x400084008000000000080008000000000040010008040000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
