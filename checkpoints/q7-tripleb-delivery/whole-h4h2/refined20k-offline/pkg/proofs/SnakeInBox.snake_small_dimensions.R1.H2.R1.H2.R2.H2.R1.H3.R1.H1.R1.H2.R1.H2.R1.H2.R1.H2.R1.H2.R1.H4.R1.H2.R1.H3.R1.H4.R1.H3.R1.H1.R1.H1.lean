import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822fc5d89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2744a893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c437869) (leaf 0x11562326a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de33c4784f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4e891) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x120890)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1ca19431845) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762744d88b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc39867) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac2682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xda19426845)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x114a27)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141852))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd85a9248)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19631461883)) (.fork (leaf 0xce19431823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1161f7)) (.fork (leaf 0x114197) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d439835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61b435863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x15a29416825)) (.fork (leaf 0x16629c51883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x18622c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd159b244)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be344678cb)) (.fork (leaf 0xee1bc34867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e23a472869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11e88c)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1ac3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023c440871)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e634c59873)) (.fork (leaf 0x19e27c4780f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdf5b724c)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x10aa13) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235464859)) (.fork (leaf 0x1e61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1be35c678c7)) (.fork (leaf 0x1da2c45682d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d21a433865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1422744c821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3785f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcd593242)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x5b036)) (.fork (leaf 0x1422744a88d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11d80a)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1da1b42682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d22a453889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdc5b124a)) (leaf 0x17a2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619c31823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1b22844c889) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d432835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb5563234)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1141d3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x720dc1a833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23bc758af)) (.fork (leaf 0x19226444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd4da2246)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x19e32c6384f)) (.fork (leaf 0xde19c31827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x18620c21803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63b4758ab)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x11f88e)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62ec568ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12781e)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe16c2781f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021c434831) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622b45282d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21a433865) (leaf 0x130830))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x102a03) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcb58f240)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d432845) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7)) (.fork (leaf 0x1422744d895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1dc39867) (leaf 0x125643274))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbc5712e0)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1b43284d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd214424809) (leaf 0xee19c2b847)) (.fork (leaf 0x1161a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2023c4748b1)) (.fork (leaf 0x15a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12589a)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xe619431843) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1b22644b889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc32835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e635469893)) (.fork (leaf 0x1d61bc35863) (leaf 0x106605262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3945686d)) (.fork (leaf 0x13224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c6388f)) (.fork (leaf 0xee1a433827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x10813f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239464869)) (.fork (leaf 0x1021e43a859) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc3d802fe)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ae34c63857)) (.fork (leaf 0xde1ac2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15e2b45582b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16224446889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe05b924c)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x118a2f)) (.fork (leaf 0x1021842c851) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1da2b45282d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c234467851)) (.fork (leaf 0x1d21a433849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1422741081d)) (.fork (leaf 0x14e29451883) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x20220438861) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xcf597242)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d236464889)) (.fork (leaf 0xde1a433863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x6d05a)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc33837) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc05792f0)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3646b857)) (.fork (leaf 0xe21bc3384f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd219c32863)) (.fork (leaf 0x1722c454889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e23c4580f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xdd5b324a)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1131c5)) (.fork (leaf 0xe61ac31843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x110a1f)) (.fork (leaf 0x13e2744d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11b806)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1aa34c62895)) (.fork (leaf 0xda1ac3284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2b452825) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1de3ac678af)) (.fork (leaf 0x19623445883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd65a5348)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1bc33827) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x19222424809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba15422815) (leaf 0xc758730c)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x10716f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a626c49883) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe35bf24e)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822fc5789f)) (.fork (leaf 0xbe16c2b81f) (leaf 0x128820))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744c895) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0x1021c437831) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2b45582d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844f89d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xca58d240)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1181c7)) (.fork (leaf 0x1ca1b432845) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x5)) (.fork (leaf 0x17627c4d88b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d2394628a5)) (.fork (leaf 0xf21dc33857) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xba56d236)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba35462855)) (.fork (leaf 0xe21b43282d) (leaf 0x133836))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbe15c27847)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023c4768b1)) (.fork (leaf 0x15a2744688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd95ab248)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19631c61883)) (.fork (leaf 0xd619431843) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13225c4a889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61b43584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7e0dc17827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x18624c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xd1d9c336)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c6584f)) (.fork (leaf 0xde1a433827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x106a0b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc357f23c)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be35c69857)) (.fork (leaf 0xfe1bc3584f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2b45588b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdfdb824c)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1021842f851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1da2b45288d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21c434867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844e821) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f84e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xce595242)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b234464889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x6704e)) (.fork (leaf 0x17a2844e88d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13b846))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbf57723a)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722a452889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdcdb224a)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca35462845)) (.fork (leaf 0xe619c31823) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x139842))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb6565234)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba354698c5)) (.fork (leaf 0xe21b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd5da4246)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de33c6584f)) (.fork (leaf 0xce18c23827) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc6d8623e)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1bc2782f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762bc558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16625c49883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe2dbe24e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17a2c45682d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xd219c32849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca12422843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d632c5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5602c)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1da39462865)) (.fork (leaf 0xfe1dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbd5732e4)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1da1b43284d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb215c2a853)) (.fork (leaf 0x1622a453889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1f63d4798b3)) (.fork (leaf 0x19e2444788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdbdb024a)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22644a889) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x116a2b)) (.fork (leaf 0xea1cc2a835) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61bc3584b) (leaf 0x107607262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x10f1ed)) (.fork (leaf 0x19224444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x123896)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de3446788f)) (.fork (leaf 0xee1bc33863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x10b13f) (leaf 0x12620c09803)) (.fork (leaf 0x17e2844f897) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021e434839) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc4d82302)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a228448889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045e8b1)) (.fork (leaf 0xe619c32863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e27c4b817) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc758e3)) (.fork (leaf 0x1da2f45682d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a432829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7a0d416825)) (.fork (leaf 0x16629451883) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x12622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x122894)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1d633c6588b)) (.fork (leaf 0xd219c31847) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e23a4728c9)) (.fork (leaf 0xee19c2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc157b2f4)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1bc35867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xde1ac33863)) (.fork (leaf 0x1d22e454889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e638c698b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x12681c)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1b432863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2744d81b) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb8569236)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20230440841)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19623c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x124898)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c6384f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda1341680d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63bc758cb)) (.fork (leaf 0xf61cc3583b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc8589310)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x10c16f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144858))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe3dc024e)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfe17c2d857) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021c437851) (leaf 0x115623444))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62ec5588b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x398370680ce18823026) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xea1541a815)) (.fork (leaf 0x1822844f89d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d638c6586b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc9d8c240)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1151c7)) (.fork (leaf 0x1ca1a432845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17627c4d893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf21dc39837) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b43584d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc53827) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x2023c4778e9)) (.fork (leaf 0x13a2444688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd8daa248)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac32863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x117197) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d439855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ec3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0x103145) (leaf 0xea1941a825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14624c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd1d9c244)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c6588f)) (.fork (leaf 0xde1a433847) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc2d7e23c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c4b857)) (.fork (leaf 0x1de1bc35867) (leaf 0x110619430))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc568ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xdf5b736c)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1021842f85d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x118629450))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17a2b45282d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21a433829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227448821) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3783f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xcdd94242)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x6604c)) (.fork (leaf 0x17a2844e895) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11d88a)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc35867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622a452889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63dc79873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdc5b1360)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619c31843) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21d42a835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb5d64234)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235469855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23bc678af)) (.fork (leaf 0x1922a444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd55a3246)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be33c6584f)) (.fork (leaf 0xee19c31827) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12222408809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63b47586b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc658523e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62b45588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16625449883) (leaf 0x145683504))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe25bd24e)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1be17c2d84f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646a899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1da2f4588ad) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a433865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xee15c1b817)) (.fork (leaf 0x1c22844f899) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x104a07) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcbd9031e)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x87)) (.fork (leaf 0x17a2744d895) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da394628a5)) (.fork (leaf 0xfe1dc39857) (leaf 0x125643484))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xda1942682d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1a233c2884f)) (.fork (leaf 0x15229c52889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744680d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdb5af24a)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431823) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722644a889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ea1d439865) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x15224444809) (leaf 0x140850))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x123816)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a233c6384f)) (.fork (leaf 0xd219c23827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4d897) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239454869)) (.fork (leaf 0x1021e434859) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc4581300)) (leaf 0x3603c0600b11582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762b4558a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16228448889) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe05b9370)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 5 6 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023045f8b9)) (.fork (leaf 0xd619c32863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x17a2b44682d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234467851)) (.fork (leaf 0x1d21a433829) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x14227c1081f)) (.fork (leaf 0x15629451883) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x20220430841) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x122814)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d633c658c3)) (.fork (leaf 0xee1a433863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x72064)) (.fork (leaf 0x17a2744a88d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc2b837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc0d7a2f2)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c63897)) (.fork (leaf 0xe21bc3382f) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xea1cc32863)) (.fork (leaf 0x1d22c454889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63cc59873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x102159) (leaf 0xdd5b3364)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x19e324638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023f4768bd)) (.fork (leaf 0x17627c4e89b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1942a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb7d68236)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa34c62855)) (.fork (leaf 0xda1ac3282d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3ac5786f)) (.fork (leaf 0x15623c45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x124818)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de33c6388f)) (.fork (leaf 0xde19c23827) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac718cb)) (.fork (leaf 0xf61cc3585b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xc7d8830e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x108a0f) (leaf 0x114621440))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a62cc49883) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe35bf37c)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c436831) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227c4e821) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcad8e240)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19231c62889)) (.fork (leaf 0xea19422825) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x85)) (.fork (leaf 0x17627c4d81b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xf21dc2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21b42682d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde19c27847)) (.fork (leaf 0x1131a7) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023c4748d1)) (.fork (leaf 0x13a2344580d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd9dac248)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a631c61883)) (.fork (leaf 0xd619431823) (leaf 0x12a824))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1422644b889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc32855) (leaf 0x138840))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce12423843) (leaf 0xde19c17827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x18628c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de344678c7)) (.fork (leaf 0xee1a433847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10613f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23a472869)) (.fork (leaf 0x1021e43a869) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc357f2fc)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1bc3582f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14224446889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021842e859) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x15a2944682d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c234467891)) (.fork (leaf 0x1d21e434867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf616c1d81b)) (.fork (leaf 0x1c22844e821) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043c841) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xced96242)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d234464889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x6a054)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc33857) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbfd782ee)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21bc3582f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb613425843) (leaf 0x20238440861)) (.fork (leaf 0x1d22a452889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f63cc698b3)) (.fork (leaf 0x19e27c4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdcdb2362)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1c61cc33863) (leaf 0x12b826))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x13e2744d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d432835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb6d66234)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba35469855)) (.fork (leaf 0xe21b43582d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13623445883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd5da4346)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1bc33847) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc758723e)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a625c49883) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe2dbe37a)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e2644b893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61cc31853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622b44682d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xd219c32829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x121892)) (leaf 0x17e2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x5702e)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xee1cc33857) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbdd742e6)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b42682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722a453889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63d479873)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdbdb035e)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1722844c889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ea1d439835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb4d62234)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15226444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd45a1246)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x19e32c6388f)) (.fork (leaf 0xde19c31847) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x14620c11803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1021e42c839) (leaf 0x12de54278))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x11f80e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde19c2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762b45588b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a22c448889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe0dba372)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xce19431843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb0d5a2b2)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x131832))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda19416825)) (.fork (leaf 0x15629c51883) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14622c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd0d9a244)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1a233c658c7)) (.fork (leaf 0xd219c31827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11e80c)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3646b897)) (.fork (leaf 0xde1ac3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xee1cc33863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e638c69873)) (.fork (leaf 0x15e27c4780f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xdedb624c)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1762744d893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb8d6a236)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1b43582d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba15426845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1de33c5786f)) (.fork (leaf 0x19626c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd7da8248)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e31c4784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4e899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63bc7586b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x120810)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c43786d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe3dc037e)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x293c07384e102cd0b8617084ac89b3294450c87a289af0ae43bd86ab0d451356073847c89a729743bd8a0313c912fe15c86ab0dda1a8a25dc3c1077a0a120b4c169149d12de20e851e89631544289436991f612c21b3c36706d20a02258c8ff053112b616c82808957019c0fd44a995721e32253c89f11460a0a252c51309470d941b18280893b29441028aa9040111ee1aa8351050111e6194832f050911de7868f1c86e30dc46a0444986e234fa223c3711a7910fe1b88d3a884f0dc469c42cb85963142212c2cb189d108e1658c4c88330b2c62544178596312217fc2ff1885105617f8c4088270bfc61f441185fe30f21ffc2ff18750c6618c8c2487df0c6461143df863230821edc319183d0f6618c8c1c8797002c60a43c786722f121e2c33917850ee619c8bc0875f0ce45df43a785e62e8a189c31317250dfe1898b90862f0c5c5c2433d862e2e0a177cb75067a0bbc5b3437d867a2d8a036ca4900d90dee1fa8a58853f0a7c41a8a5a86f3280c305878c86bf0d7c1404377856a0c721bac68d0d1e29a21b8cd35000234da0b3c167149d0dbe49e893f05050dae526872915d21c9a1accb9b173a016e306805b14ad01ae30e806b14a10c6660c82b918350bfe61b8c3901d303a452742f9984e2a8461442f198a63154169c11d149d0b2e62282bd188d0b1e6038c0515322f72053c0a717e1002e0058c0117e20b240058337067230041638bb5178a2f54005833905e630041638c0317d22fac5ee8bd117860d645d942c9952a2f22163cbf117562a245d6400b86d60b2c19c8bc7066e2ee418c8ba906262e6417f82c905a60bc417c82c700163c6c78c8b288017002c59b42c7858e2d1217cc2f9169d0bc61788b5c85a70b4c5b642c985922df217fc2ff17150b2e19c833705e60c4c18b8bd917b62f245e28bb5176e2eb45d28b93170a0dbc17782cb16ca2d9c5b08b5502be2d4a1b7cb750cde2dc21b5c339066e0bcc5f68bef17ba0d045ea8bc5176e0d665d18b9b15022e721a0cbdd151e2f2219ec33d16a20a845a9433d85962d5219ccbbb05762ef219bc2f306322e9a179c33706720bcc17782cb16ee2de45b88b6516ce2d845aa815b16a50ce618b8b86866f0c4c5ca431986320c5c17f8b8886330c4c5cb431796fe000c5c04313971a0a8c5c742ff85920bcc5bd42c985a60b245b542d385e20b4c5ad42f185f20bc45a642f985f20bfc78c8f17164d0bfe0058b3485f30b1c5a142f385920bbc5b442c985a60b245ac42d385e20b4c5a542f185e20bcc78b8f1516490bce0058b3285e30b1c5a042ef85920b2c5ab42c985a60b245a442d385a60bbc78a8f1316450bbe0058b3085a70b1c59f42cb85922d1c16582d31e223c3c58f42d380162cb2165c2c716750b2616482cb1e263c4459042cb80162cba164cb3d058f292459c400b948a2caa004c00915ce002a162c00915ca002a161c00915c6002a160c00915c2002a15fc00915ae002a003c009157a002a002c00514f2001a15ec00514ee001a15dc00514ea001a001c00514e6001a000c00114e2000a15cc00114de000a151c00114da000a150c00114d6000a14cca4b148e2992142ca49148a298a141ca4714962982140ca451492297a13fca41001509f6515800a84f7289c0054279944a002a13aca23001509ce4e1800a84e32164003426b90ae001a134c855000d09664298006849f213400342439052000a116c827000507de411800283eb206c00541f18dba001a0f7c6db000d07ae36b800683d31b5400341e78da6001a0f2c6d1000d078e367800683a71b3400341cd8d96001a0e0c69f000506de34d8002836b1a6400141a98c5e001a0cac627000d064e2fc8002832317dc001418f8bd6001a0c6c5e9000d062e2f380068313178c00341878b7e000a0b2c5bd0005058e2dd800282c316e4001415f8b6e000a0adc5b50005055e00385b30009055600385b10009054e00385af0009053600385ad0009052e00385ab000904ee00385a9000904e600185a7000104be00185a5000104b600185a3000104ae00185a1000104a6001859f0001049e001859d000104960048599001504462c9800881fb164400440fb8ade002207cc56d001103de2b5800881eb15a400440f38ace0022078c509001103be283800881db141400440eb8a02002206bc4ff0011033e20c80088187105c00440c18596001205dc2c9000902e61638004816f0b1400240b585860012059c2c1000902c615f8004815f0aec00240ad8572001204dc2850001025e1418000812b09f4000409384f20002048c273001102361388008810f03f4002408581f60012041c0f90009020607a800480ff03cc002407d81e2001203dc0ef000901e6076800480ef02ec0004075816e0002039c0b5000101be059800080bf021c002405d810a001202ac0830009014e040800480a301fc002404f80fa0012026c07b0009012e03c8004809301d4002404780aa0002022c0510001010e02680048083012c002403f808e001201ec045000900ee021800480530104002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a7615f89308d37222c52a444d889a296a34cc2b901790e061c08a56870b0e1452b4387870e295a1c5c38b14ad0e261c48a56860b0c14529416b82d6293a22ac45514b5112e2258a5a88a3114452d444f889e296a229c45314b5142e160850a828f051c52646978282293209ec13d14991a560a18a4c828b0514526469385721a8a0ffc1ff14a107f60fe8a5084ef001c13b420384062942186c30d14a50c2e1858a528d23255452d468f92ae296a346c729149919f63918a4c8cdf256452d466d858a28f2192c32514a90c7618e8a548cd7279c52e465f93d62972326c9e314b917f64a78a5a8b2b27b452e451593d229721efc9e514b90ee628a8a5c862f0a8c2fe42c980121652047c3df011e303c6028687180d023e32683b917e20b241dc8bf10c9a023c18b8be317960ebc2fa835906fe0cf4310837d16be29ec5b042c997ba2f841648316811f023c5e4459f9bfa167c6ff413f827e293232ec55d01ce0bca32dca4f01b605cc0b74651868e12ec1c646218c422dca1dcc3b917f1148e2918ee08c9f148c76f464d87722fea1acc359173d17d62fa8bae8c9705ec527464994a201a413081fa8c8326744d08500866336ac1988dac8c67336c3db8cdc860f37f44808dfe8167294c18280b3060d18c668d825b1a3118be6748ceb19b633746678abb198d18b64868a688c571e8c528462994b22a341f343098612294a313c2b5090d189607384848c470d9c28f45c194a2157403281fa8b77268c2f2451d94ae12ec258ca57068e0fb41c5416d82da293a205ca5b053614ec2264409914222941eac4b114b90a5e52d8297091a11421e5c55d03f50f16528820904050e9e52c83e907fa0f9a1a0ca510c36136219cc6ed0de60a0a12dc25b102a294219bc40908160cd630d86708643147452e431987aa240452b42ff8642295217cc7010e060a0a179c4ef0b75035615085c081a7034c06a8a4c85970efc1dd8a66814f36ac19a8dac80170be431182cb05fe0c4c61a8319078a0e9c00582f3066e0ce460a8c05182e0d040538bc9180e19245ce40a797462edc0538bc9180e19ac5d640a7978a2ecc5e18bd717d2029c5fe43a7874e2f441e582c717c90f161e582c7078a2fa45ff800b182d188e1788c5e85f331cc638862318c20be46314623862630c420a842507df0bc462e431387de188c1dc8bff06260f145f5462398260ee45fc8bf11822301c54d8c0487730c4c5f38be506820c5e1778bcc86270bbc1d38bd285df0ee4311862506260c5c31082ee8c4b0d645d046238bea2ec2310c62116de17845b8462194aa293c5b8803916dd187e69380071a5118766b180051ac9183e5298d711ae60b7c52c460d9c72103c71d452b94a618342958a5b1d6226a4759460d949a3ac42688eb28a573ac42668eb28a47148c76e852f1db5148e52d85231dba14ac76d45238a462972304cefd058a3bfa1e3cf0500123c1a1e2c3a717ae0f1c2fa833717690e9e1e2860906b20e9a304c5f5176517ee6ab82b71aa907ee0fd8a508bf303740b9816c8bef336c10e8cdc8beb2eac0358bac8be7301460386930d220a622f8cda51b7236ec6d58dad1b3e2b2c6ca45ef94ae0d24147838a8bdb0a6415d82848bd729744ff877513d50b9615782e5050d179e00082d70bcd17a651789a51321179e14882868bcb265c58989908b3318143c643f587ea0fb42cc86648bc718e42e285c08bbf22a430085fc849f296c52a883312b2093c13588848bbb18dc31c828286870d0c52945db9d1e125474845d594b6255458789568ba7232452b45cf868a0cec14245cd94a2157406f807b94a201ec2e3c0650509037e52880df0401170e6fe8dff0ae6245452b45bf94ba278c58a89ea86bf0d6c1af4205840a29420edc05f00a6076a295c52b0b7b14bc52d45198a3229722ddc2b508f916e649a8937050516de3928a4c8a5f28042978a5c832b19d40ca85b58d020a622d9c09f14b1066e0cc819b050116c625a84bd14cd16be54181de8b5b29340658173028916ae10580cb03c110ee07281fa8873216c42e8282859b1234247828481f710ec21c828081f3001407d80f90599065633a81950ce116a64658a568b4f254452d42018416080a03dc1fb040201ec2d2c20d0509168e4888917053113362668a528b43296c24780cd08a112062438aa70901148e76d8edd0a46281452b459f920e241414c459d8a760e0a2cdc4e713c516663038a56863f0c7c52a4597991e32922c9ccdb042233722c8c92914d1159e329864b0ace163e576867a8b17234c52b4501942614022c4ca4f02de2a9c0b445858dd615f635686a28aef3b141608ec68ae737f41e18dfe8adf373c6f2456d9c8e0afc72445699dce15a22b5cacf0a3514262848ef08ad31424777440f9256103c52a451d8a3a2acc28941e7949a1fbc0f345678c96194c33b41e78de2293439281e70e4515563788a35132d15362008a548a8f18dc2fe4543833a14622a0ce8f09223a42291cedb0a7a3b72284ceeb05863bb2283c78b0f120a0a273c8ad09cd14165188a428a0719c457b86728a03285c53444ff8f0e1e1414144fb8fde18ec33044f983260a0a273c8ab050505be0b78a4e89cb29443d58b0b0f4906a60d481e90531138e3308af70cbd13765088a1514d10c8e1918a5481ab035435c8a5a85ab0b541678280895b) (ReplayFast.packedGroup 6 0x16f2324ca510aba039c32447b99136226453443f594b6130452686b713521a3a14fc3f30cfe0fd214ec29f053a295a3d5c9af133a26623d4c54f0abe19323d3c2b711e60eb213ac27514d11e965268697153e051a3d1ca4d01661d0c34b479f94a2082c06d87528f3b042c140479780d601a433846ef905e20ec35d46eb8dde1bac14147958842107c14047718502066c3b14437928210dc52e476d9266153c190476b818a1d9607186988ec7031408086988ec32944106806503fd1d7e303867f0cc9096634782590b4d1d7637887e68eb7154c2b1864c8eb327fc1ef4757949a05dc01681408eab2a0c1c4475394a2080c54582048a5f14b429783de8817296c06884cb0536102c56c844a8ea30a3c34f474f85661a7a066c0cd028901be039806f0a251d36149869e8e9705cc0bb84ba8e93038434c4747886a10cc1404745949a132c068813d827a2aac09f474382e605dc142453d8a4e147a297c52f0a7a296a34aca4d005a05dc34a45bb8de216ea3a0ca5d13fa24cc1ef42ed8c860c5a175c2eb05da0a0239fc93912760a0a39ec9390e7720fc35d429f853e294a39cce0b1c1a15cc6f887379ba6377239ac55d01ca11f2399ce6b1cfd10fe72d8e2f087d1cc67018e188bf717ec6f946e59bb237ca36ecdd91bd91b6e6d88dc68db336146cd461f9b0a3682307c61f0c1d1b5e6708cf48dab338467d46d38aca332a368ccb519951b3e65a8cd0882f105c65242f185e23202366cc6719011b2e1788c7a8c63319c63d461d8c121b7470246098bf61b6c6f745fb8bf61b646ed45fb884e1b5c6e44427882218c46d9441186fe18746ce437f8bf60dfc20884271a9517ee2fd8d8686ff17b41bf86d51a1917b62c286d319ed16162bb86d119c515de2b286cf199915962b286cd196d159620b86cb194d105e1ff841719210ffe17883ff18f90bc61ec82f118d10cee1a28895113a0cec2f64547915a17fc151877d0c2e151a295c2b912761e242c2426f938220e2136c26f04d901c62b2807085df0bbc372435985de2fd41ac860918190f6617783d90aee2fda291c52b0a45188631085228dc314ac370472f8c421b82396ce8d1d411cae7458ea08e533a3474f47279d163a7a392ce631cf11c8e7318e768e43389422447199bf6384238bcdf91c211c4e6fd8e0e8e2337e4707470f9b9e379a386cdd11bc91c2e6d38dbc8e1336a46de47079b4e36fa37fcda91b7d1bf62118d9086e334041b846fb9a060dc237cccd919d91bde66c8cee8deb32b466046e9995e330a005c00b19391b9e0058c9a8dcb2fd41ec42ef8dca0bbc5e746e597962f8a1e3cef5078d109677983c6882b3bd477c43ef9de63be2047c08f19090df60478c828017023c0058c8686270df4635408f8dca0fbc2128415011e0c4c61946e586fa31ba371c37d18d90f1e77b83c68a133ba428445239db2148a370ced70a45193e76a864e8dbf3b4c327452b9d5e14aa310cead0a55183675486208beb3a942fa44499c6e1122223ce35088d15b6719856d0c1a39022b6c56d1c9d1b766f586db9bae1b666e286d79b5e18c66cc861d8bf6360a211cd51084510666a7841888273534209460f9a9210422fdc4270c1e18746a385fb1ab1187630e8d668c1f183c6ba43719a2a0dc21edcd1107b50ebe68783ae8c3f342c1bf44278daa109c30f8d090c62347230fc61f1a551b5667986d399be1b4666486cf99661b3665186cb991a105e63c83ff85e231921eccc0b06b10bc630482f1082e0ffc6158c0907b10bc61788c568c132fcc2bbcbcb17bd0cf65b0833c88ef2d7c19e43c788ee0f1c3048f02878f0f1c785447788ee15dc3048f008aef0f1c784452b8aee3b0c2958eb88aef15dc76646218c423b042958eb68c4315dc76545f58bea3afc2958eb48beb15dc76444498892183472244498ada394a223c4470c1a390a223c56d1ca110fe21f860d1c7d10fe2b68e4c8847108c21f85fb1ac110fe30e8d6e8847183c6be44198832108c2fd8d5e884718746b644198c1e35ea209c413083217ec6ae44198c3a35aa209c60f1af1104620884130bf6356a209c61d1ad110463078d7686e30dc420886311a49104630f8d3287b711241ed86311a450f6e30f8d30875f111c1d786311a410ebe30f8d2e86ff10fc1bf86311a3d0dfe30f8d2c86fb0df4211808f185e104a1bec2f118b50d661ac841908220f6c616435985e2316219ec3af0bea0d641bf833d06fa18822f1c33908720a0c2eb85e2894b29742a784a48c5b37f46ff85c30c59189e2a7862689e317944cb84f114a90b9600082e4817b0ae421080c701790afe15f8dd31baa22cc48c89308bbf0a8c2ef45af854618dc2ef45ab8416032c2d785aa8d930a842f1457d857215f2100ca5101b60802143c0010522107c14345058572045407180bc8013002428246c78546151a362ca1914361354528426584b609922c6c3b315920ed22bac05300920ec228dc3b7150e0ec2247c66315e219a20a1c3f1058a12f42ba858c81ff0af424780dd02e6033407f4141949a050454e81428a2f297428d8ad50a2d022615d80888d87146c52e45138a262972360c7a714a11afe3958a4c87070e0c52b46bb800220aa35cc2c113951ac64a98a5a8d4f220c52a46a3858a16321f3c3e714b118d615d86348d43233452b406d80d601b234fc001050d))) (q (ReplayFast.packedGroup 6 0x1adc4d185a685bf0b7c52949a581720a12028c1d900a2077a4cfca51198a18cc4cdcccf19c9258e27084831592258a466c0a105d5201e48588068be317c446645f98bf2293a2d2c20b0b4926361a989878a5a147a4c2c47d016212124c1ca5d0aa2067428b42cf851e0b3c435462f99d618bc6628cce85ff295417f8ac5063d260622d845d075925f6217874e909f213c414829892f7125c533443b94a2157421d47c599b61f1466e49798972294a4bbce0b1d363884743844712e3242c739496f852a0a124b6cabf070d2596270847c92c713842424765822e1d922fec0d30bf9257e3c18a1913dd0a7614e8a5292b32024315495392a6296a4abc7ef018a29324aac89100060a124a9c6b115f619ba4a8c003079a0a124a7c0e308f9253602c838689f3061c12184f8929336546db8d810db11d562a885630cbd17be1a4828f0eaa17ba2dac67f0b69250e14d8a5a928304fc03f8696927319d457986789263294c14a830c925f0d241598750925b030414245e1949a1adc4d1867c807300e42f08a54925718f43324927949a034445ec02b021a04fa452c52910b10e0652b8381159a0e0a3fcc2bd05311a8614e8a528b17295c2c586a088ef11dc744872d11b21fe2430c477114a22f46dd8dcd1b6a2182189c7ff18ee293c5268c6310820c4c63f8c92901711dc45288bd1015207623b881c923b11dc3fc462188ee1882390c8a50e4110fe45e88a5087d17d623b85f48adb22942b646e38ffe1b8a307c8110c1d0dfe3ff8811067a0dfc6d044139022104a2c2c7ff067a161467d44199022106237ec8110df90df63ff837c92271ffc18942f1867a1ffc178408f8ffe023a208c7ff10220cf420846d38ffe0cf436945778ffe0cf42bb4609867a20443ff8608884f0cf43ff8811084e371a365c33d0ffe1b2a2f6c7ff067a17b2487c33d0ffe161467a44178ffe0cf420b43ff8ffe0cf41ff43d98ffe0cf41ec42c78ffe0cf416345658ffe0cf42b28cd08deb002c37a46e980161ba22fdc7ff10220cf42fd472f88ee1cba291c4770a451b8623b86e08c1b11dc3064725917a1c92391c8bd0e45111e4528446889322947138448921b22f472f490b917a3982484c0e50d31241e140835f120b0acc1d64901827e00fc0a24119822a046414048fd81ce080a47cca970471048e0908123050123d63bc877514a2095454b823891e7164c67447c9933a268453447c58f921f1414c48f1914e22a414146bf949a1afc57d85b68493293401782490e890cee6d5833b1b5923be66d821b19b923b616b82dd050123ae52e8783143219323d4c7a90aba150e3c18a50872b29742a9854287270e4c1ca81fa8d0f301c3438c0491cf18f45e448e594ae37542b9835891c729442ae80e703f9238639f82831062256a46fc73f112e0a0a46dc11b04aa08e246cce9d1cf63a0a46bce8f11223a4246ac33d0ffe105c63b432b86560cb453348d388f20aac19248d1949e0954467c0e702d923366cb8a551b7236ec1988d9f1afe3622465cdb51b6e0cc46bf86d89193142436f85691135231e06281e0912f296c4fe86e79062169a005c7ff0dce231c63a88c5112e002a463c37d001523164208c60917b395421b8e568fff309c0698c2888ef1ffc527433d917a0cf42e58476917b2934529847700620cf2408c81114a5229671583f91c51226e77d83c6912f0c4c0474893821e137c2594193856a137c23e419183260644338489192d625a414c488f823604744c840cd82e60332446c06b0c360ec2279c4f309c22662445c2ad077a146a0afc2b508020eda0adc15f02b619c20c4c677031219c2444ca5d1432206a443c6830d0a29a22c5caf10b15221614c85d10329220e33f86110ced220627084b290eb18543634009942e0022439ca4f006a293c27780e70232059a435c2b10d3d0fe643583f914a521ae48e8a568d17186c28146898d161a245344629880218a2432c47d090a0ab4042828490c3372c405cde31bea202a3d6c61b0f590cce199828490b3154428f4857942a002242ac06b03f5214e16e82d70359214664481831915213e66d87bb19b914d663b86308993132429a86a286b33774177cdf11c0d0b1e17782c706b1213616e82d7103d212e30a85ae909336d46c48d9e908f32243b38c8a908b1fdc1bc48439d1e25ac7484841991205ec645483b9bfa0f4c6ff48399cde3a0a41ac3ef084920be2af854f103520b66588cb8905703440ec46a586721a92414ccdb0f7a33722d1cdfd0b4637fa413c6c103c618aa004c9b500112096159847c904713cc527482185d20b8c14041ad835606b4140481f833e0684140481d9cf615043938e871d361fe2244c48b09111a9635286928683286430d834103c61b0240dc515163a19aa405c7190e721c847108723088e202a3dac06b07591ebe3d787b490331a4c1414817856612021b4c29906d220f447b47b58f6a29a240acdf51c1520466a1829d1a8903ae0758a66831b19f40c6868c901b0ce44c8480b8e4e39843fc88079ce620167438e9a86330c6414247ff9d7613cc75e47f98e5e183428486df07de15a421244898912299a3f1c7b305311f8612f8a668fa3180c18b41eb8b4e07ac33747cd8cf62bd433a47cb8cfe184c33b47c78a5a0ee230bc617062d06a634081a88f83182c3fb86608b7b14c4229453f8a7e) (q (ReplayFast.packedGroup 6 0xa1256cc107149d2b5e063874895ab327c0d28ca091e729446638cd311e52a8e04c8a5888ab1154551845095433a0c7038aa095a725c4743479d80620c12089c1130f3916ae2d58ace8b971b641fbc6d70c1d00c62e580311499091612283f6810f01f4043875295a31b743984acf8b4a0a1402c81e0959b0ed454583b68427336c1098cdc933732c42c98cb913352b2e4738bf10d0e0ffa102c5a504090f6647383d8918732ec66788c284af01a412b4ac9921a368a563c05b03b12b161408ac380ce0eb21ecc68707b12afe52c8a9707cd253e3a382b5129d2af63a3850495771c043494a1f8cce19944dd8031049a04fa488c3eb143d1e6e1e689110f352ae66d585cf1b592ade1d78ce519f12ad66d5885790ae36b2559c34905012abe04182849557068c2bf880c955301d40fd4aa1937e39ba548ca910c992a7e0158280953b23944df488b8976222c1d9806305092a6e0cb88f895330e0c029838a9527295c3058a9281cb039405e43af94ca0eba307ca650c1d0f6e53283da8df7299437d437194ca0dc2208ca650821109e5328426952b296c29d80d108962b642264a9394ae280c2d44a91961216524f8c9f1110d0e2652b828509760a541c447f9887606ac528479b8ff20a12266c4cd14a50a96152869e8f331e643cd8676951f28bc518888694f70ad4313807d08f9110e14e84430cde14fc53d4a8d84b207c414c4047808a011c1d6404d876e01341d64a898a9e157c32f480794ba280c450866a8e1b36246d285f10dfe37343868de10e2237d43908e0b0e4e278c403891c8be336942f84a8781a208fc40f805703b12a1631d87ed0fcd20b6674862f0c6620b2540c5290a9e0d7453dc1a30a3d29e629f89ff03b1255624c849b05091da66448769191522766d5889d1b59230e2c98ce491833994737468d893625520f7c18d03de1a32351c5250d45130e46188c10b4d0cce2618a52814f36ac6d680a7066529de002829892ab12644aa448780fa121a511ca5711f6288a12bc25703f524ee49d857c94eb039c4b24209841e08245334a73802e00442514a718ef61df4141449f9046127c4cb4a6f89de2952536c4ef0c8929ae512864c899b13342688a5b13462932507ca4f04aa046c256475f941e2ba43af4a659a0e0934682408f811e31dc63f4a639b8628946e048198e7e2062286c53f0a1a197a530c03b028f00a40a34a5f8a5e14ec525c93314b529262eb8282948f0a9c34f46458aa21352321c6430c8a0a0a18bc17902ea299a044c601062d013e14285a500b2013c02a81dd011129164cc8b03131d290e17984ef056a290656c847e947f29641a38401143928f663186cd149a324c64a884118ea18c21bdc37b14a5287652c82d1143928ee404863b0ced28e612d82550d811d7651a88090c761d7251bca3505f22024519c63b0fcd28b67038e09060e37a436e4a2b8d661a32500ca0101a928a648f8938944f200c341867a944b0d8452c4a239066162a364c12b0d9128862da89388bb317642eb831c943f0fc45334a1d87da0f9a50dc8f10d75283e303867f0ccd282e21784310ff92826492868a8d930ce43644a0799b6086466e4a0594ae0e24541838a940300c4529480d952208e237cc9fd13a51bde4d1880c84ff1be437b8cdb19ba334c6638abb198909d613f827493f714fc4fe898293f3004400b835f055e10041d649d394ba0f7c585859492170324282472597e2239c163472394b611440a2813f007e0b32224c4490e49104e2248722875f0ebc209437d86fa325a047c08f19311c9648587248adb242c73a44238ada380c70f4419883220442118d92939710646c7490d883236322b6c56d1219111e71184468ffb02844e5424d849a1ff452648e193fa23824d9c01513a51aee09789b28d4304e449e84390d421aea46fc8df14b51db621b876c93eb29442ae8065093a017c1d8497b880229623d3c35d14b1158650c8a510ac223f2066c0cd14990d061a08a508eef18ec40086830ce91cf62af87a687eb12e41fa460391561cf2176c7770c060bb23b5c1010ed5248e20f82b30e9918962a8862485b30b64217892e90af22542e7889d0ff11d967478e910bb625ea2f3c4310ec91326491885687ef0fdc26440bb883e0d6c15985e6815f02bc05d847e906f0a7452388368d9b1b8c36649f3868e100415a83b493db0d1c0af49eb94b627f412c49e9943214524f3c42f08620a024f2c77907bd278e710844689a7297449f84d293bb133c35149d5848208ec53349d38e8e21aa4e7c9cf14b9274649989fd0b29273e4508a03139b1dd444449cb81460a024e4c5cb0609271e52c84070af20f9a4e2ca4d0b8a1782363c6010d8d206e40d8a5c885706bc42c4429885210ac14049a7934e296a390c7210e450d0e6c08d88867f0cfc1a18a6693870ffc20b8597108231d201cc039149d0776024804b03b9270670389bf921a38742b6496192c23a424dec3a31bd10156029805f03b9013e027805503b926ee3328ae90ccd26e640487e683df07bc14c489b9cca39bc744872d0e5e142444d85690dbe236646c860c936f282433643439b560d0c6d649b38b7220c435d433f9b5a36ac19f8a52936336ac5658dac8e631cc421f41db8172076c14249ad94ba0ee456986c28b03160452c49ab949a051c53e8144935304240868280934f) (ReplayFast.packedGroup 6 0x2b0a562c35f15892aae3ca8e64909315745b0886a84af29440cb8e1514a629541988d8119e2318c489808f0c5e2c145ee83d9147a2c0c65f827f06e21bf46cb870b11e633f41ed890d1b4636e4580870f14a215746638a4d08e2116412b88489367099c52a897b056a294c52682d514b60344265892706ca118422a85a108ca26cc084830914b126ce52d8a4d14a6132c4938a55056a08fc391804d0df22962184ca5305a20d7c184892c8df302ec1af881f1385118621b845913a614fc225436588da118422a42d594ba24cc37c42678a9e29544bd82b5149a099c084810d14a6011c16a89b284cf068c2a78a5512f60ad45268a5304ce29441b28a5905a2028c3a38b61136521267478bf116621a1c21f884884cf2954277897b09d6294c0368a5883e7168c4e040719676183a036c1a30a9e0ad4526823f06ba15fc16888f915560eb402681f3008e028c03689b300e20314133826496c30314484489b93c6381c4b889bf113521ae15a835f10d62b121b2c3651585081e03282069367128c4d9828096bf2cc45aecdb516112d6e31885968c5329641ae862914b10b7e16f8a5896b337746f847818f021802583c995160e26625abc70f1612202a0fecab103f91b56526884118c61b545998c7696ab2c2459d860f1291215e6d186ff0ade36046f48d890c3a367c6fe8dff10c2245c42b8daa96a736ac4304b2b9c161c844f18b2a90af368c37f856f1b02294c6f48d890c3a367c41d885710c113f66f4833b0b4636e43888b010e4237843938df509f92d4652687fd018a2cfa5a7c59719752d365f886870ac92d2e2cb86d08b8f0d1c25d85c6969337f46ff883b0f352bd63088af48c9f17d42b4c64f0ad1172e2e586da968f1f244cb4b459b16367a3cdc9170f352d0e1a38abe968336d45848ddc81db035c0768144910b22145844b3f949a08fc08189aa90932c244618848967b2b54002884e967733145288bdd17e22ccc343890f0dae18cc6584265901a08e44d5808d04c92bae6f48cd3105a33f41ed890d199e33943848da319f236e41d78b011b121c3c6cf886090932cd4424497799762baa27ec977123909b613684fc924f293411f8926917b22f45264aeb998a267c6678aea966337a46f18b30967337c44e045c7876e0ecc15485c6966f27f44f74b3599f20eba496c3b7009a24b2184ca53005a0cbc1844b3397ba2fc434386d2966337d438c87390e422cbe4f186e18e4e25c47438e9b0c1a1b8253eca7d14a51a7e157869e8d47013423c424b84961a8a596c849161129f61868a7d061517b62f6860e96571c9c4b88805900a2472555c23f15551c8e5268a5b01a21c8a516ce8f15e63a423ffcddf1be228b43ff8e069653190c14185d701a90b961728280964f1b6436d430594a60fcc1824b258dd2296a4f2ca5d1406279210accdb042a3372591c4e1149d1826492861b0ced0cf619e86091bd20c1c3984b218f3e01ea58fcdab0f7236b2589c5c90d02123a588cb0f05051d763c1875c961f0a842f1445588aa296a586c251047608e230cc7810c31062e0c586649093365c52a8a531b020cc442446198c3202224a8c40f080a21d239dc8310e7509d6490827491b7065c46d470d8a46193c38648cb90760a141e6cdfd079a37fa442cd9714aa362c6cf88ca90eb220c442414d829a22122d1cdfd1bfe20ec4a885a28c03180443a4b0b9062180a2b1c5630aa2165257ac15502a616d433d8aed11052b5666d821919b9299657a867a94c7294c488879c9387031434c48e786ba0c823e3ca5d06a61f1a460c2bb05311ba606886e8906b01ac2d7481d8c2a10e211ec23d04a208e23b9c77310e9204644a82988fff15cc6e9470d8a1215a441a42e589460b9236fc6df0ad11ba629f89fd0899187653186e90e1911de374856d08ee2074460443f95aa239c4e1433d94c6239c56a8a65087e204419e87ff0c3a386244dc6e91135218653186e910c1235656a88e711a9202e374880a923b1ba448e46db94c61b6a1bfcad511ce29941bf458591ce2b542c2470f94c61c3a2b7ca630add0bc647382f08da7239c56a86d28aef239c56a85768c13298c56a88e714ca1822365c8e70d9517b64738ad50bd9243e4738ad5121d105e4738ad5082d0ffe47383fe858f239c163459795aa165a2b2cad511ce159237acad50de9002e56a800b195a330a2fdca6315aa239c53285fa8a131ba428445698dd215a2584ca631b952c1656a8caa96072b546544b0194c6373257fca591222299c1fd83e695f7114457d872295fb14fc29483de95f711943b0471f80621c7c09f4247848e05d40a246bb88721aea13bc31704ed23262c786768fc7295449285d70d4d1ec63d887e2818f031c34c44278c7624943e5888481d71144075844d01e61142208cad514c6239c20886db0f6e109a370c6e90dc2232257bc59319892bce4aa82bb11212bc604c8a5895df034c3588b190bf92bae6738cb10da12b9e4d186f113212b964aa847e94eb157453a4ae395aa239c3658597118a105a10bc21714cd2b8636a83ae95b713344c8405d94ba27fc4f2404180ba01044d2440d881a0b2206cca5101ce1d4a05fc0d9017e1a622a1c54f0aba150c52e47b79b2a26c46cb46e99dc6157c772462f95aa32ac374421b99aa18ba031c06b00c619ea10ac7b7042a294210cc21b0432)))) (q (q (ReplayFast.packedGroup 6 0x2d7211ac9770b263392113c743062e0fec02641ff9bfa37fc1e483d114cd06e652e854f11cd044621a84330ff903b649e84ff0c020dba046ca4d099622f2036c08d00da28d452e8a590a9e16041ae8321086610d43fe8a5881d7294412983c480db29340368103149d035e67e83da80db023452c85870372296452980eb033e0434529808d01d6296408881a1032e161c0368ecf01fa035c678845901da3a3c73d8e651b022f741ec8a3d1606318c489808f160a32fc6628cd3105a33f41ed890d0d0e18bc13f83710dfa29642c38e15149a37a47518bf1087e25dc67c83af1b1217c46d28b010dfe1c3c527880b09de21045848d951b3e25243078b3b18ed06e652881b88223027c52c40ed924e1e52075ca5314b229340758d8119e2318c489808f160a294c0468a590b0e03f45ee83d9147a2c0c65f8a4d0d0e08fc4068bf1087e32ec10d8cfd07b6243405180a1047201b4767862f04fe0dc437e8e151bd23a8c22c87951d1e39ec7328a4f09de210412a8d9512ee31dc6d18cf916761bfc1d7860f1b12187c2f8894916022d5a075c10d0ed6293a036ca4d047e068c075823901da044403640d7949a023452c858703fe293406b8103149d07fe52881b90206293a0dcca4d032e08fc11c8255149d035e5298a5901ae06e40cf810c8373294c52c8a4d021a03142828a4e821b028c1af884881fb026452c40d79cf61164747808d01fa29642c38e151d9e293452984cb1cca33c46c08de918c6244c0478b050c5e3a8c3438a4f09de2104276809f14aa36543928a3d160632fc13f83710dfa035c0cb8cc519a620b467e83db121a368c37f8c770c62165c4bb8cf9075e36242f88d9f16021c3c5518b551015035e6c08cf118c6244c047862f160a296404f8725147a2c0c65f827f06e21bf45f88e15149a294c2658e65099e035c11f8239013208f412a815117ba331459f8b51087e334c065835b05ae25dc65d882d15fe33fc67c85f707b60ebc575890d10ae36ac6d68dd305fa173c1a2853300b2194207eca4d14a6133c06b80fd149a294c0dc810d0212128c52c8227109106e60d1808d0b02293411f8a53047204440dc8a5881fb29440ff810d0212128c52c80fd109107fe0758a5881fb043452881a30a9e11bc23884330e8e1db403380fd03fd089e1328a58837303ac076806d94aa13bc200806c811b294c52c879b14b602ec11a8309060a29740468823044e293411a879b152a374c5298a5914b602ec06885411cf60d9473383051d9e02346c08c631226023c582862f1d462b643818a4f18ee0c4c34a84ef154e21042768249048e2c0c6ca8bdd197e0f6413f8e150c62165c65d821b0df61bf42b88a51198e164c4618cff07b624346d186ff0ade06e40d286490ec21b5416683af0896362429b85310be2367c19f8296844f263c4c98437127e24f41138a4d047e1154232846306ca1e042268103149d113652d8927149a034438f87230df22ca42a6804c844f1154232836514b6293411f846114a22934493881f1352089c255429796022d7a0dcca4d14b603441b2858f052e10dc2d0844d08c20a140dc87608ae329743c185708f370c24182808d10461d043ef826c8dd33a3c4aa8e908613293411a8a59060a29740468a530dd2296c05d83090f3613bc527479b94aa216c42e85070b1e08fc21b836f054626a4230ca51149a296c0688365027e2bec015819a8613294c52d80bb01a20d9452e878308c215c42d0845505422174231846514aa207c20083090212270a374c08d060a29743a086e88edb04340848ac48dd31e243c5843914aa13bc527458f94b6034452e83df15fa1ba422c844a852f296c14b848d086e2bf422545718e82296c52e878108c20dbc37483de860b29645278aa7149a0c1452943d38b160f4c3cd445190ea16d42c7424b8ae20fc4125430583460d7405080a30e8e1d8c424402f94a600bc1824235811a294c5268823099a132c52d876d10462934529845115b2023412b84cd132e10dc11a476d94ba1d04499878b0f12266421c8a6f149d08d60d18235021a0424252445194b20d745268a530996296c266808d10461db40d18823011a13345268a530996296c228885b10ba21ac15182df14b20d74480885b099a208c21b899705f20a8c051874692031d3c4808a5116c2028c140476d960e15fc3b641ff83fe0fec1044901899a132c52d878110d70be42dc899689ef153c14084a31209114652a84ef149d010e02189a48637324c581408d811a026452c426d93262c644c74257899a132c5258996811b02345268103149d0236526823f011a29640cb88f904aa293a075c35d032e0284051874716c22122046c257149a294c5288a59011a29341ae80ed02120994424408d85aa296c06884cb08c202340818a4e811b293452d84cb01a211442328463089a14dc2d089270176207c1b2823f11f224044d586f9022224b404683fb01d5099621987fc81db15fc1ae81a314a2293411f882311f2044405080a30e8e03b40d18a4d047e23e408884ef063601b2076c849018a1414076826504da13da424c0a10ffa099e476874e84af3a8c52a897b1cf6099c76789b314b2295452982d114a2157415a8a4d10920434084886b06be0eb40338aab04ad212652a8a5305a229440cb855d056a2934051884904ae3994072879506be) (q (ReplayFast.packedGroup 6 0x186c528418d831a2bca4dbc1ef0d1d19ce33c8af90ce526ce3f78a3284c3098452849ad94ba1e0c4f449618236160c259494f82fa0a12473c0b711cd0c7e019831e923b296c2d3c9a31266169a47ec497092a299a473c0ad08fd1c366c485f11b4a16f437f8df50e1e1c64386489d93a22972415c28508f200cc193411f81d2201a08bc11f022d1f5e0748166834f069c3b545358a6a1ece462831a8d7f153c53d418f8b92123c0c786be8f332584747454b8b8a13ea206c54b081900de01c80370ce11cb6528855101ce07ea383ca510aa223f229ac6cd0a6a122a19ac80906691b6e2a7882a8c3301ec17fc033065e0bfa08bc1170501022e499895e805f022c11b802e89fb365452a870b0e0e36ac6d6889d1b462254486884f08ef33941ed42198f7629dc10c426784ce0a02212c7b30b310f2635e86a910310afe3eb87d5131d05460a586b5084903f64548a3680db22a445382f9136500be2b488230116293452e80fd146a01b445488a705f200bc12b8a52805f293c5288823011603f452e806d162a13bc6ca8a551cf6229c45482f914b228d475187831d9e2934662802f149e296452980bb0df61ff2017ca5b1cca24cc1368a531b02265c32f82df005e0f446318913011e002c526884117ba0f64366831b197e09fc669882d0dfa1e0c45388a905f22284323823f142e284c4d0899d0872217470a843f101228dc443862f02062bd43f483db0b5a1f2448683c91242368c38586750f3236e443185d110321c3c15f88d70d5213f2036c08b14ba28d45288783149a01b416a888911d6296c21b894f0996294a07ec4e1149d022e0458a9714b1022e2b48a53149a293c0818a59013e297411f84ef14aa29440a88a5b13fa022c45088e71112069427f82390bae2472045ccf1149a293c4208c6301161b3418d8a51198a244c0478cbf19a620b406b84e114b2054452d84ef14aa3604486800b04fe10646ca8da30dfe027c07e843f0c5e2cd46c485f10e1e367c6f48e651c2a3b3c75184770db226b463b415182a2293a23bce7b0b021cec6fa87190e721c844f1847712e226fc74387ff0e5a186436d49b393be27644c749b190fe21e451046e19b721c3a1a2ce650e221c8452d8d890be2367c39285bd16ba37d46d58dad113a382c1a289e3145a1b824d6cbdd17e22ccc343899e82a32934068823f020602ec59f808d02a2207c47c49a58c7a2bd24cfc3f70c6618fa48ec25b141118666d58dad113a186448e499982e626aa4acca4d047e25624c9c58314b1260e171869e92b303440a247259cca16f46fa87170e421c924aac8870cf5091e52a8d970662091a4a7c9fd16492526747861c882b213c0018ad4878f10541e349378c2a19c222acae108aa0eba36bc2550dad1dbe3f486648913272c6d142e581f60b92085c10b138503d629f89fd1359033e06780f488af122422b44258ede1ec43c643b98a7e27f41dc43ef87de1092491c99f1669243e56f83b88e3f24d438f490b858e18c2482cdb90b7915a60d18a590ad210cc21a87fc8ad329345278a590ad2294a44fc35d113d24061b383d48ad31dac08645239ce23a0c74e860d0a460fbc2b4842491eb0fdc30f48e790b62c2a3bfc9370efe1aa435e8aba91871dbc542489f8a9e144a44dcb5d0b02227436c87c507ed17d608186d48ad315a42fa8e971d3215047328732846b32c465c86cf046922666fb8e0a9093107429489828c7f32c42bb83f715ee1db230cce9b068a28b22fbc63f0c31085e66d8cdd0bee085a084c10903311a36747868d1d211c966ee87249057004c007894e836706cc0098abc801b00540068a86902304ac09c8a1a8ebb1fbc3ae480d8132296237dc421033e242a20cc6fb08310dc61b884188dfb1bec37e450986e21bf220ac50908290fbe28483ee8e1f2c04387473b9602378a2decb011bc10df61be8b04811f023c58243db99fe0f6a245cc9516050b0e26682c314d2267452d80d1091616f22d0c5a114b906660cc8b608e3f227c39d44d189a21c7a124c41d04911b2609386c88d4304bc35045ef8bde295a267c1a511e9092e267824a8ee717fc3b9480b95de296a24fc4cd093d0d261a489228a9b15344bb47ff8ffe2392317c8c312ed183e317860e900f294430d8958900b14a41dc479b9012109a3c0c91b136d1db6487860e8e4b382c6f8889a8e47368c6dc470d8e42382c59746f983f6012c101458599ca2b822a6c54d11850ebe2c283ae8daf08fc54d416382c60a0a36ac23f034608e235dc6130c6906562da8a6503291a8e294882a8d2b1c9c40246518b2e1b3a317c6d30b261b5a2d0ca71100d163e74b860d0bea1c32223c1e50b690bbe17784468b0336dc58445718e061aec17c446194ba0dbc230454d88aa339207ac0f514cd14de52e80ed13a514c615a86a281171c941ec808b17b9146e23c8a7c8957146c1db888d081e140a232c5d714a9118e0808ad685db1854176446194ba28d44f244558c66331a1b2c3650c1d10fe5ee8c63149a2fc4343843e889b0c4c430435986b226fa225c56d1d0d0f4604f8a58879336ac44c8dac86cb2d2c36b433f9b02294c52a8d9706622c9a189cdab1b5a227440843098ba224e20c5c18b0cc10c161688a54852f293c63b88410aed09966318a4d149e31dc4208b5a84a72c244d88948849315fc54042479b3e) (ReplayFast.packedGroup 6 0x233e52784e1119d25e6334803114a5253620182c89287297447889e4915f041444045cd94a2008400c81970b9920164028a5c9053164c4148a5086fb0df4644808f1226318c6308aad19150d3e52b834f115d186630c8a54828f051c52640fd8f0603f222ac455075d063e0c78a4c84cf0d7c133493b8f0628da452c19d1149159617c8ade86930d245294417882e159239fc4170e7d05460ab8150836b1fbc0da49319612295a474cb0114b5236e5618a4c91870a3c52948a393d2295217fc2ff14a9227e44f8a5c9093202446147e38ffa296212bc4c104ad06c621a81b1121115ae52e856b0a251ef652e865f162e0f7a10cc7bd043117de4248a5c8367228c2fb400f801e06ca0cdc19b1bf90e1602c83848faf007400c88508edf008c00f88508e9b293c08188d08d7b295c14a83bd14091a96341876e89ab208c2ae84d48d2712ec566468b864a00f418e46139266017209ec13d1499050e1208142843b087452b407780ee2aa22f0ca8114b9111e03583ca8883296c49d86ad0d1e0964223443d888210f44e445338a6629522dbc9f713e114ce29882b5064911ae23c8318864705b45858aae863329541918a7f0649070614482a48307060c52941b5849a236a0b1c1c102c503fe10580fe8307060c5278ea30982296416d821e833737fc41d83188307060c5288a4f04aa060c52888ab1142289445685330336293452c8a5707da281414182a1149e3a8c16d85e3032e295427481b48733214431f41b58f3e10041cc83bd078220aa0cdc46b149a268c45588ad067214cc14182a1149e296475182db1142295c1f6818314a2289414a828f0bc6171452a84e90bc2060c52888a114ae0a3c45588ad0a660a0c150846b149a0ce42e281b70336293c75185e314aa13a414a89a314b209543f781b50b6e034c3fe811b04460384585816d02fa2b3a2f0c5830ffa046c12a89c7074e236c0708b0b02da09342db817d030a0a141eb89d48a67228452b8a591d46289415c87fd051e0b6c1f68abf072e281226cc5b50532184c33c446b944a296475182db1142295c52d83ed157e14ec52b8a5b05360fb41cb838a87bb1de44ff865e8693295c14a89310172281210fc11b0b06282c440421d851e0e0a0b4c03302d1060e4748182836f29343fb85e0836b293433e89a31286294a0c1ca4f0fc6139c15c8a591d4623344508a57144a29643f184e7115a22ac58b89791d46296450584e112c20dbc27f81830d7a1a9452684c114a5060e2078a571d46296450582b90ffa13844b0809f0c36029408d846b14b20f747518a0b05721ff40db800514b20f742078ea309c2282c4b084cd013e186c08d825b04be087c11282511472136434580e9038206d401c816b129a0d2452b8533043a0f5c0ef807f03050d261fd85b114a506de75184e112c2046c34981b7036a1d341a48a568e9b296c2be8a4d1d4613045294693800a3a8c27083fb0d26133407481c102da05fc201874d07ae1d0c0c1817d06d51d3675185b114a51a4e3498339149a1304529446b8b6a19dc33c825b0072059c3eb846b1d461304529446b949a0ce449d869314b6034c29d829308d61d324bccabf07da294a235c46b089d0a2e1458a46828f1d0c142814702d105fe0ba817f06d525364a68a4d12f22c124a6c4c114a5060e142874303060daa1ebca570a660f5c4a647e394b23a8c3f182db14a51f8e52c88a114ae289459788ab14b222b43f1882308022c92597cabf07da294a592ca591d46160c150812914aa178c5278a53149a046c2608a0b09651f8e3f1840114b11f8e52a885d0fc5136612d825509b12c6652b852d06a60e0a075ca51033a03aa585c16d0076059a584c05907820e1a055c807015202ac0748166935b26b452e428785660a1a54cc93315cd010e54c804307152c1652d86b713fe0962102c20514a126b64d68b1b11d52c0e4ff866a96031adc4ff868e95fb293c52884ef01ce059c01980370b4a01ac24e4afb855629b257ccdf70e321c84393872f078e1b7c3068e9b1d0e25c44f185731c152bde29f852d0cbd198e24786690cc6016c1fc838295e7027c52c4115832e04540648748890f121c23e4aef8abe28642894aeb895a05b401d886492db0a24523454d8a9a08d239fc56516690e3670489be80ab27fc39f89ee80a7016402a838c8093014c02483b28303293c0818180870b295c4b683848a6b1b8c5278c7718fe14d2416ccb911e63354416417d82fa293a56fc43916510f2609483c895b3100415a804c95af0b445294a4b925a0b345258a88958705dc01481408acb0f643718c7f063632ec2b2854d075d16464908590957b0acc2178a74955713045294a9b949e05b44c28742952b3a3c74888430936168a543c8871475253e13e888688ab15dc22a476d998e1db2428cc891916293c428894e95031e0c3264a7b8f2a12022cbc35314d50ebe1ec86e318fe0c6c3188597046a32c42bb83af15ee2b82089c113098212ca537ca5d13fa29ba30cc79f13d218621e5ca5101ce0f2a537c73f07bd1f5e12d87d6831b296c0c685d494cb29741ef8595034a15820a1c539028528f640487831365260e1ad89829467019c39649e9865227a2392c2470ade1c92510c2ab08fd060618b816c82e306040b84a1b908e1da414c47e184a21f824f4c2a90649056e035815a93a3))) (q (q (ReplayFast.packedGroup 6 0xc40f3415b94a60a541f685b502b6294c1f68479052a29f41858a4d00621fbc331415b94aa109c3ed87cf0fba179433184cd0f39033e3ed87dd132e22d4529404194b2028c050874714b2027c03987fd012a0004050802714ae028c23d8a4f0d7610dc03f8a5b046e08cc11782290c8e088c52e8a35141601043e987ef0f7a293429f80cb007a1fbc5268a5d146a1ef429f8a5914ae09dc52a404194ba29640698a5714b6010452e8a350b762934065803d124a297451a853f03961f9453287bd137222b43ec87890a0e12740ad8564808329541d384ef14a60fb450e89c7019e297451a80d30a7e072c3f28a650f7a26e4456850714a206140658040819f014c0678a4d13461bc43ae867d14a200c4073830b062a059a13bca5307da014c067ca530196146a01eca5714a60fb450285bb149a29f405c8a5700a6010c142803d0b1101065028a5714a629f423c804106520cb402f83d70a7209dc0674185949a268c2e289d482ff05fc18b8a67030a0daa475c079050922d626689a30ead225604c8a5890330084567432f9d1e28b422c845d065e1004192480d947e2952053ca551b2e029c385472394aa365c0538722900b1a1448f86768d771aec3bc8a5d086a10cc3fe8a588f5f00e441181668f4b1b4c2c98ae08e2b365c52a83310dc6023c0058535197e09fc37e870b0ade1bc45268c6304ca293c63b88410c5e1b4c1ed890d1b4636e42de8af91bba091c6c4859315c11aee03f8a590d7602840518a5b0e8e107a35dca590142028c51a874714b9107e51c8a5c875f1d1c022872c86530ca4197804e874321041d7407788020f9c1af89bd074201da03fc07f083e10843fe8a588d3301dc3fe45c795aa2b82286c4010b8d11ae52a82d108d503362af850c81930c8c3a940278136009c14040c7949a132c0668a4c80ff1a64529807f046608bc52c80a111da031c526875d01922942063c0c701c6293a066c0cd0e9612ec01687a48d33296403f8237045e0f94402411f8d321d2408f46178eba2942093c8ad0c2d021629f85270f7901fe527812714b2295c529829b0142028c37d826680f301fc03c8a7e80fb021403e8a7e827f00c438a813e8d3f00c427d463986c629aa0b4ca4f02ee05a2258c29b096117a633f88ff0d75049e093824914b115f62af8a190d850a96200895114a909f650f8a52824f08bc52c8a5d054a29343ae8a4f14a208a409381150ffa00042838647011209f4529408991e20a0c223808884fb0ae405d87fc824f293c52c8a5d054a29343ae8a51014604a4093812b0bc62954529811504f90a962be8a5281db297451a88a101da23aa146c28d054915f60688a59045e293c28280bb0ff914f62e28031027d09f6051835f04fa1ff227cc60b125503260648908896f31dc5278bdd0d0e2b8a251ca3314a110a617c8990842b367c5ae88951b59084e10a8212822f293c07384e1157a019408b8aea87e71574483437b94ae37542b9870c85bb249419a429189be10b4313428788520a04251827d85221a7a139c54f096d07d652782b309a9078e03383ca830f0d4c29e416194b2026445388a914b2294c0b082dd05a20b5c52a85e305721ff20b0ca59014a29644538639115224cc0b086f70b0e28941e889d70d6e21145188339134626542f489ff03c60dec45a891907ce256c207827304fa1ebc5348a8f14a207d433b8a4f032e01ac0c341e3914e18e4454893302c21bdc4eb86b7108a182c5188339134626542f489ff0f8226ec2e2881903c616d4419895b04e6253a0c3c2550795058645388a90c720ce44d1893314b2289416f828713ae29c42f2818702c22954529840110190a1e5518a5907e6161c35b89ff14a613e451282df115229641bd88b507ce24742008a5508720ae414387fc89f318f43fb83f30c162c4c35b8845114e22a419c89a3126627fc3e089bb0ebe058440c81e3053220cc4ad827d12ba2a3a1f9c63d0c7224cc16f8a2514b2268c45388a90672179452a8401157e13e44c98a510d6e27fc1f988450f2216fc1fc87c10b921ec4124825887e7289452c8401157e0fcc52944f994b20fe445388a9067224cc35b857d103213e40b08a5307e61f024c9ca5905be289445086391346229c4548339126617944cb882301d2293c52a8401134624cc4ff855d056a2b64521847f0d16292c24d88e8901b2afc1f983f90f811f16180821e8c731adc52989ff132629644538a2511521f144068a5905b604a415086390b8a1f041bd83e70802178c52a47c591e20ae4505810d0ffa0a74148891c842718cc3e28a510006084c1424a7f949e05b453f816e9183211c460885093731e0c4dc4a39926628e22cfc59f0006066a557c2ad077a0ec2556c32301ba0a124dbca4d14b61adc4d18259067226da554c55f143215aa540c34b07bd29be52e88a714dd291e52e88a114dd28e64ff87bc82270b6c089496185b62582170c4c105c222ba12cca5b0d6e268c12c47e58fca1f7c3de48598a7e27f442c835314ad234e469828493a31dbc19d493184b609544e886709137295c1a3893083fb07f40fd489596ba226c44a8daa946f208c35349f1937e15cc70345eb94ba24cc2f5490f943227a238fc85b0e3d146652e890f0a3127a64508933166d18ae07480e70c55275652686eb0cf927262ae8ac483732974216857b0371) (ReplayFast.packedGroup 6 0x3bc46d8171093d073623d821c812b293c2af8561012a07ea099c93313d218e452b828b15ee013a021c933146a293c2dd88cf008604cc070418b8c8e08bc11b8041014e296405182bd00fe296c11982290446034c35a81cd0d661aa40f4890900ee1ff40938a190f0620243d64127800229644848077146a293c0c587df0e060be404484e7024e295c52f8ac68317000452c890900ee24cc51a8a4f02f6066c41184e1093e263c5298757087221740c5878b0112295a0cdc90900ee24cc51a8a4f01ce2c2c0c58a57081227ec2b1819b03f6080c153804b0645066e51a86c50c8a22720c5c47b05162b3a0bdc2d714a505c651a87df0e021c0c2cd40ef8aa22632070ca4d13461bc43f78a2a819729742a8856a814f2954020865d149d02560258a9a80ef240452e405394a60b441f6847b051e1d4450e831114f901460708762808705ec3b38a4c8083010404f8a588083032c52e8a3500fe296c52c80530082282c54c404180a6010c52c80cb14ba28d4527843700fe296c11b82330452191c52980410fb21f7c3c1878914a2282c0738991131e26844ce87af0f9a1a0c342865709ba035428384e7113a165452b89470c062032020c6bb149e294c00f8a590196297451a843700fe296c11782230f7a14fc4fe8a57008209dc0288285052a1472029ca530c8e08a4117823300fe296c21b86bb149e032c03b80a70082295c16f8a5900860fe40518a5d146a22547328237044605c415c87010f121ff423d87bd012a14fc029838b03be062c4d1875d0b7614ac2788a5114aa03a4191820b01dd062e526801f04ee062a0b8cd81086e029c6ea8a5705be29641fc8e1519622f741ec85351d9e297473d819b0fb21e0c3c58a51198e10e42c980e7133629540b88a5506621bd45ee83d90dc6023c65e827f17e214d441686fd1b2e1c2c2b783db121a368c6dc85bd1d4628d421b89a30aaa1ebc3e68681065e2be46ee82471b122b8436884b682e3007c13b881902e1066e52e8a350f7a29e402d8127087228fc52a418b83b629f20b8ca4d003e09dc23c832c82b72fc425b40ef800a079c0ad407794162962021ca591416032c52e8437146a010c29f87bd0f121e2c0c5843914aa0b7c529878314a2296452786bb00fe296c119822f0452191c11180e709de029c52b8041150614e41f681e1041a082c03b83e1080e0ff41048171069203bc46841718b4a00cc0b8418b8196297421b8a35008614fc3de878314a2294c3c487d90fca293c03f8a5b046608a432382230316066c5058a58833726444c789a1133a039c3d787cd0d061a1426e85951142139c020853d01a9010e0218a590196297451a8a4f086e01fc52d8233045e08a43238a0b0336010445089fd135a1d0444e87e514a21f642af8a11142a263c4c880e703f626844ce87af00d625520cdc6bb149e294c03f8a5b008610dc0658a5d146a29645058ae7003e29347518d811c2a32c444a8bdd07b21b8c0478cbd17e21a1c29a882d1d9e3994119822f0c8e088c02881d904ee016c37482850d4a00140cd87db0fbe1f5438087030fca138c33284e713fa27dc26886850b6a39ec4d6864d14ae37545838341198e13744d7871483371aec5278a5300fe296c02184370196297451a8a5914162b9c00f8223045e014413b8285000a225432381d900b61a9452682330316264413e89a1133a134434285b50cc213743e787d30f7a16fc32683410b6e0e9c2648304831710dc2508ada808729640658a4f086e01fc52d8233045e08a43238a0b0086029e16f8a5d146a22844fe89ad0e8222743f28a6514a21f643c4878b0abe284450a820d01ce082c21c81fb14a601ac4028077081e140c33b87af0d062d1a03bca5508f213bc18f404385be29640658a5d146a293c35d807f14b608dc117822314ae010402881df0086103c4928a5509de294c50e8357135a29441058329063d010e16f8219045e088c35d804103b2016c0ef80511baa295c73d8a5914163a8c16f80a31c2a32c444a8bdd07b21b8c0478cbd0a6a20b40658a5d146a3b3c37a827f00fe399452d82370452191c4d68a51198e082c4cd83db0832010c3ec87d30f121e2c3e584e3031610e446b8d8114aa029c529890d0ade0fb419480310e4601dc18585bd1bea0dcc38c8dfd1655010e0658a5d146a01fc52d89ad05be10dc326855f045208bc5278a5101ce07ec35d8cb10dea22545ee83d90dc6023c65e827f0a6a20b4663899b07b61064111804103be082c2c981d900b6014452b8e7b14b2282c7518e150196297451a8ecf086e01fc52d823314a636041f6890d0086268c37884fb09e200c419180af11ce0c2a021cd8114a6375452b8e65149a10fc13b8b3f0da2066c374828515c21c3414a89bd00850c7e18f88d28433032c52e8b17045e1aec111804103be293c3238a53074e2944404861b0eba1e0c360818904ee08621d3ca5714b2294c1f680cb14ba289411782230d7601040ec805b03be01445058a35112a10dc03f8a5b046608a410583a7007a29541948a7d06161a7c52643a794b2032c52e8895149e025414a87fd050a0ae413b854b09cd010e0218a7c865b25bc53e40cb865a296200fc023003e29340658743167d0cb605180a10e8d0c5626689a30b590c3630385e884ef2cfc0bb8a4c83cf294c1f6829506520c3453e830b099a)) (q (ReplayFast.packedGroup 6 0x1fc52d8a59146a2b5c52784ef126600f452880e7008208dc119822f0452088c5858043081e013c2078a5509de008c01088d314a5013e01f80770ef216942b0804f081228940938a56809f165444e853f14ae022c0274043845208cc01e8a51149e039c0188a5500a613bc585807f14b6296451a8ad7014e24cc0218041046e08bc323822301961f6403b82ab0d8a27a40678a57144a0a2c04a87fc819700e401b819500d60014102407789de29440738b0b007e107c3de853f040a16940ee88eb03bd00fe52880e716161c1c396804b155900c60538a35149e00f4528804300fe296c119822f0452191c49280310fb21f7c3c58789084e10e4002883d007e01ac24e8a51041a039c0558afd146e0c8a01fc0ab0a0500c6053892514b201fc52d8933146a00f45288a4f01ce010411b8233045e08a41118031000a032c0188005014e296405080a300fe296c4998a35007a294452780e7008208dc119822f0452191c1118409115a22ac5128b1714ae0be401f8077101e03b400c8b0b1046138424f898f0b76294c16f8a4d07da00b43d140ed81da01ac0028925126629440738109104626bc3d788d10cf21d0c2db804b0e0e1ef2084ca591266294c1f6825702120b6c4404109931e0b7c1d483e681db29344d185e30b762c1415c86ad05d6233c3fe836b02fa04ca03bc0a7124a191c114822f046601fc52d803d149e00c4002803f00d622ac45682f9162e296451a8a5101ce010411187e713662a142818077149a00e43d785d701561ff4529865b095a21ac16f88b50265032e065806b019e1584025832309c216ec52680830e861f6c2c480390a05020e526849f0106294c14280e1805a05dc34b40838102020c0a240cf8c9a21644f7403f915622b417c8933146a2944073849d041a169406789b3149a1d0c1918589093e236a018ca590132029c03f8a5b126628d401e8a51149e039c0218041046e08cc11782290c8e088c21385b50fb61f3c0708925126628d4073806b0ce600e42e880ab02ce1624256829905be127c2dd8a5305760a7c3d18a4d007e00c44bc865b091e016c1d1838881c3127439681fb0196107c2af8409144a295c105820d012a1ff40bd828b0266033e191882309c2033a065ca5101ce1cb40fd855f0c9902ae07380390f5e12b413640a7813e296204ac8ab115a0ae43a4895700a2139c0698184811701e40ef403d807a296203bc957023d00f6323822f046608dc03f8a5b0082010c065803d0146027c05581091012295c11480a7021200e452b808b007214fc4fe857d0d8601dc029408b9112022c0708039012903861b38aef0a2601dc02940a794aa029c07085d70572288c0768367077104264048a57032a03d451140ab807a295c11b8041045e228444f407781d207e4403405380ee293a01ec041046e08bc52c889f14b2191c117823700fe296c02080cb1552014c0948a55013e03841148233124a02ac16e80390b12293c404861b0c56059c270810906ae175c40380a1044628d44878933115a22ac2738a5302c621ac15c88ed150a0c543fe8af7118600f2084c8090c121a0c30d8805124a20f447b889f120609a413880090eba04243e486b90c962932094c12d019608bc11b80411552202409482330452191c52c859714a60b3c50e87fd066e00e404a412d845e08dc0208a350f8e2962094c22f046e010403f8a5b126629742a7856a8157201c074864710461ebc0558334824f287452941098b6e022a070c043013e1e6a029c0e1045e08dc0208aa9024e038411b804114b20284051875d149a04240298280824f295452c80cb008201fc52d8237046608bc11486470446028c050809f05ba00e42eb8a4f146a1d7452685890cb605dc5298127115a22ac273893b05721fb414088ed0265049e4998a350c9a2164045ca35011503be3f6893a81c308bc11b804114ba154c2b540cb94b208bc11b80410f06227a053c61b14ae0b7422885d7106623ec25380f50b15010e11782370082010c528861b1012296405388270f06227a053c22f046e01040218a5914a2286444f4095949e038c03bc4ef02cd010e52780a7008201fc52d8237046608bc1148a59014601dc053804100fe296c119822f0452025448480430332293204ac07f14b624cc51a818b0c8e08bc11b8041014e296404f80a30142293c15e82330452088c3fe8001012a24cc51a87ed0ef2151c4ff841f12761d5438381d10c45025604a8129025a1c043c483c9157605ec0e981e501c2032c52d893310b21a3c35889a3053a15a2065c7bd148e14fc52b847b0516013c0bb88cf0b1216ec0778a60812b00044998a3514b2293c15e8095126628d416e8a190f06175c4f4863909ce295c52f842b0bc102560658043149a025452788cf05d604c4457409582f603bc3ef878b0a0e179421c85d7140213344c78a530eae1a5c411817902ea294c4d08001146a249452780e702ce00e43bb809502661f643c584c90f9a19c421c8b290d0a01ac16181fb040a15641448a62819724cc51a8a59149e049c2dd817b09c2066a03bca5d00ee032c2a8890914ae145c38f82b90212072c52687070366178a077ca4d146a293c07380ef0abe2c5c2b08095078a083c0e481cb09da136c3118a530e8224440e68a5681df29344998a35149e039c15e813313d205dc5858a570b12) (ReplayFast.packedGroup 6 0x23cc663864917e212dc31783db08321a1c03280e70aba036463b843700fe399452d823714b2028c1d78ecf018229542dd8a4d18c621043d28d811c2a36547518de902c6294a0b2c2df146a3a8c1ec86e3011e002c29a8cbf04fe23cc1ed8419149e19243438bf10796294403280e701b2331c63b8437029a16ec5268c6310821e946c08163949e0f2c528806501ce157406c8e7b121a36246d285f10dfe1c3c6cf80af08b23a3c4308dab1b5a037c2e740af9cf60c8c58580af0dd22d4a060ca4f056a13bc0af847f01820c8a0a6ca4f14aa100427788a3064504c64f38025095902260188af117ba0f64371808f0a6a32fc52c809f17e212dc65d821b026600f4505875d18c631dc5278a4d10822d342a683db1b022434005827f083201fc52d80ab146a028c05087471d9e3a8c40486871cf610dc6f48e65046e08cc11486471c2a294c044813100d618540a28d891b4a17c437f870f02de10042778169147e26042fc88cb1ba62522098c75d149a28d4767880911062fc43438a4f031219c446b803902ca16240b981771196053452a8d9509fa218c6d18dad1b721c3c38888610e421a544b88d9f13c6362470581291bea212402e85bd0e02058a044c229046608dc03f8a5b006200f40998a59013e282c05180a10e8e1d745278a4d1c2a294c0558a350f0610dc04482b5080213bc51f82d10bf2295c4fe82d50b7e20440768a13142e03f429983ad0fe21eac09840898c8e08a4119823700fe296c7328031007a39ec5788bdd0266296404f8a0b014602843a383d90a6a2fc425b8cbb0eba318c63b8a4f149a21045a6854d0dc6023c0058cbf04fe086c1ed84191b0224345298a351d4620244418783086e37a452a8d9509fa002409687ab11ae02246d1875d146a3b3c34387830c2a05146c4837b0be2367c2df88110e1e2184509893b1b5636b43f487f10f71022651d86710d061a142db803901da197c2c485010c8205e40ba82c50fe219b4279878107f2059c4a68a5700ea0b2c044417190121e0c3bb86750d0a16dc280865e806f293c27781690bf212ec4f689f308e601ac01b416f910629546ca812d0872367c46b877f0899058e4788dd4829b00e416f82b5080213bc43b831c828b293c526884118c631dc09486330bd62b843d08cc50da504ce01e8a5d086a10cc3fe8a58826301ac5434109806208a4084412d82960532094cc77149e293463183a0824f1f6c136411f93461552084c9f90d3100f601e8a4e81db150c54440cf8a9e261a029c0d30bfa2c6c348403d94b200f45294037806e014a055c34706ba0d8452b80ed14b900f60558a4d014601fc52d822f019e00f41ae835f06c229740768050807b00f4117823700620b440558a4d080208cc11183e707d60fc4084807f14b600f411782370062033c1688401113e24cc51a80f50f060ad42778a89090e0edc02680db0901042652880510ffa022c4c182af06020c0c56686970e860f3c026855b062d03b651a82d480a3014452840db818220aa067c03d046e100452b83471439032e06d817314fd02ae01e8237045e010a044c5ef0ff9010e32e8617113d00f603f8a5b046e08bc1148a5514b2028444f8a351266010c2dd875d007a08bc11b807f14b6295452c889f00861d745288933146a16ec55e87fc808701fc52d8647045e08dc52a8a59013e227c4998a35046608a452680430112208c4d789b50f5e270c3fe81f5104a29442a180ab151102260218a4d045e08dc52a8a59113e08cc04480cb1386029a065ca59011208bc11b807f14b6227c3c18043149a24cc51a823304521a9c01c816709c2263c52989c30ffa02540008a5710960be2055c5b71271029e529885b10ba027c40480090c8e220c3c1807f14b624cc51a80a1014600c411b8233045e08a411187fd06be022c170810d012a0acc14e8a5713fa2a2440b80ab007217440b788910e8619bc405857512ea212405340ab94ae27f44048a350eee24e433884ab0d0a185449d886b0cb2194c3e489150ba5029e0f0805f00960ec204ac0a1014601043fe40898086293403f8a5b045e08dc52a8a59113e28d4119822914a202041e5806b14a6013c35380ab00721f7c380816f0e86020c2d780888117028405187fd11da0d7c0e0408994aa10e435388111491020e52b834707da1af2040c753041a294203bc75314a2293451a874313560204142802d0d2e095c3ed816f007206443cb875b03f5013e42d885d0a0e0b7c114822f0ea6293403f8a5b126628d4119864704461704027835b125e25b452b832301121c04041404f94a2028405187708087296411b822f113e01fc52d8933146a296404c8bdd07b21b8c047809f0a6a32fc21f8cbb04362934005827f0142028c6ca8a55006208dc119822f0452191c1118e7b01ce03740718aa714a233144bb87fd06be1e0c4048ccf07b60acc20c8a5311da099c170804112da0a747518a571ba627f4544894d102e360427e856f009e202c4b58042809f2f741ec86e3011e14d465f843f1976086c4bb83db121a38546628a35149a21046318de9135605e40bb817518ee232c4968b3307f6171c1a28ecf0a3e03cc2928a66808725a443a4041851e099a01eca510aba10ec08b4031807a29440208237046608bc1148a4f006229741ea85510e0e1b0c0e5890914e61f8a018c03114aa))))) (q (q (q (ReplayFast.packedGroup 6 0x21045a6854d07b6106405c8af5088e19ea060ca55056a11ac52940b9949e16ec526884118c631dc7518de90fb6200440485e50f92294466380d90b86234407387a5064636040bb89cb0e1a0ab403b8dd2816f19fc57a88550cf502be52a82b5149e0c6427780b90d16022414240a79d1e28b422f8b0a8113293c01185f901ba29343ae80c880a7014c52d40838ed2230203bc3470d25014651a8a98809f1004235404594ae31dc1be800b149e29344208c63122631fc18d8cbf04fe0b1c1328cbb043608d41ed8419006237a403f8e65046e296470a8a3f013235fc5ee890d06f61a1c094403d9962164c2f64037827604b2004c237045e002401e803714b100f652e842d008900de01e82b7149e00245058237006e013c01e82b7149e00245058037046608bc46680e31385013e45784c114a500de5058a7514a21d74526400998ee0df4005803115e22f741ec8535197e09fc73d8a4f007a0adc03f8e6514b608dc119822f0452191c1118ea3006e01144998a3514b2028c050809f17e21a1c25b8cbb043600241168a25009e20243ae8883149a318c4208b4d0a9a0f6c20c8051045e08dc01b804514b2013c3ae8a4d149e1dac04a8a5280a3295c6e980f501fa03b470a87d50fda1204094807d0ed6272c52a8d95050204b42f2817b11ae224418a874f10ae294c14e80b71d9e22d4125880b0a3e24b44d580f30806089a027c647045e08dc0188037008a0024512803d045a296404f8a3500fe296c4998a4f056e08cc114822314a227d432e80e714a629542dd84d5009e09b43ef87010e060be4478808300ed002652c8647045e08dc01b8045146a01fc52d8933149e00f415b82330452014401b803d056e293c323822f046e00c40228a3500fe296c49987a90902296404f80a1014608cc1148783015620243ae8883149a01f452a8009025a029c323822f046e01143ae8a4d0f0628d403f8a5b10462a9c529808904da02bc119822f0002270c3fe40af85f218542ef8a570ed60252053c47d014e038c76782810a3e000429f89ef142602bc30a85df019e295a057c2f9127617940bd87f1099a26743a7852f14a61d5c543829d14ae0f4c44640a780fe296c323803115e2296404f8809110608a4119803d056e00dc5278481015608bc11b80450eba293403e8a55025a235c63b837d00162f741ec8535197e09fc5f884b71976086c6318841169a15341ed84190f0602840518a3512663a8c11185f908fa03a407180e7050233140008b33014e006400e8177028e1624069803900522aec33886970c2a133421c8428814f028405182811b2a295403f8e7b0062399411b892d07c638543a780b70b8e272c529809514ae374c42b405194a20f2c32e80e700ca294c52a85bb09aa2934027826d0fb61e5c01c85890e8601440454089954e208c323822f046e011404f875d149a202401e886f014e19c415c881c80fb293c20084ef00fa05a44964045913e296201bc14d086e31dc1be800b00622bc45ee83d90a6a32fc13f8a4f007a37a403f8e6514b608dc119822f0452191c51a8a531b02011452c87831b02294c51a8ea318ee0df4005803115e22f741ec8535197e09fc73d8a4f007a0adc6f4807f1cca296c11b82330452191c05180a1013e02ac3a38bf102b63b3c343875d101232ec5268c630436210437e8b4d0a9a0f6c486808905be00dc438885f10de38546ca84fd1b5a19c46d18db90c2a05143878d8902dd00de21b8a4f14aa10042778037063217e452b80c10a6102266c08c7706fa00c45788bdd07b214d465f86470f0628d404f815b1976086c3ae8c63149e29344208b4d0a9a0f6c486800b04fe1bf434380a101461d1c7678bf114a610dc7518e7b007a37a403f8e6514b608dc1198229015e0f6c4868c7706fa002c1ec8535197e09fc37e875d149a20243c18a35086e191c01b8a551b2a13f400487ab1b46022451a87ab101200244338869160e26840b840899b5a36e43878127011221ec49c81710b6e1fc41ef822d1275049e6d686471012220c3ae8a4d006e295409688d7086e28d43d580091b2a1a1c7678bf11d4637a458389a11c2a21846cf8d89028a04a45438a130bd502be52b8dd305aa16fc45488a71c2a03f450b82f90fd21fb43f882bf132204a44ce8d890c5a05c46d285f110f61bfc392404594a2331c32488f301b20f2c073806517e21bf403580450d0e12dc31783db121a296405187471d9e04cc2dd8a4d18c621043d28d891b4a17c437f870f024e36546cf80af1c2a0592057ca4f01ce01940998ecf00d63a8c73d8167146a293c0738ecf0aba3a8c3ed826d1046385405741678f2e062433b88690cfe36b446b8e1510c1053652e843508661ff452c412790fe21c443e81270ce104ce52a82d1029903062af85be811318542ef867114ae21ec01b8a54807b2bc45ee83d90a6a1b8c0478cbf011223cc663822f149e19245f884b70c5e0f6c528807f14b600f421b8133045208cc1e58045026228d4060850f144a01742c98cb10da22b844e5855d01be0e3c6fe8ecf073e0e74005827f0832019473d8a5902c736045298ea3086e00c46f4807f1cca296c11b80a306be0d1c2358e1500e6374c2dd861d04ee1ba2060c133045208cc01e808914a2293c1178031079601140988a3515e22f741ec86e3011e002c29a8cbf04fe) (q (ReplayFast.packedGroup 6 0x960128a551152229c52688f10542178a090c577036500965298a59013218f45128a590afe068c012852904e500964548a4d114e278452c8a2513be15fc05180a105a2100455f83f90ebe2c5452d8339004a229c52688a90672277c58a8ae90b8a23c415c828714b6268c356868f13d607ba012c9a3004a1ab4220891d1172199a012ca5b144a229c45488a113b2277c5268a5908020b4405183391346178c09089971046153c01286bf0a65048652c8a550802289452982d107ce028c05081c114aa048409182e5055e0bdc2578324838329545298a2514b2100416883e70142028c07d8b2309660bf415a83248367267c3b641ad94ae0d1c35e41a98ab20b220d3ca4f04aa06bc08d814c83373a3c74889690932020c52681999082293a0cac24704a62d720c9c1a5032e2224528419185b6294a0c5cb5d0b021edc36c409b84c6026a0c4c4eb059106161fb87d70ed22cf20bec4ef025904f61808303027905ee1588a6c8027005400987fc82e31e1c300405794ae015c2ce416f85b615ec2594167881e2afa0b2c1ad01ca0a020b1c1a3019d056e4f3819282a7286427f864c82a31a0c3f984f8829b293c52884e10161051e3dd821114a1033e1a580ce828b208c270826c82670fb452c412d94aa10041bb4127927a0dbc49f8b0e821324cc2f240f5905a035a079ca8d0ba9032e52781030195038634289210cf1037e52a84010c31033652881970422080a060c4bb070a0a1205cccc50bd901e652680791331026e27a840c809b03845264043845e08dc021809b146a013204dc043045e08dc51a889f14b1013652e8011086a026a021c0430099004600b801114ba10cc252409b8ffa2962044c54f0a6501361178237004e013444f8a58809b009c527865d14a21d74526822f0ed61ff452c404394b200c415a807f14b600242078233045e088c114823705c60d6c1f380271306227c4998a4f09de1974026804314a2157c076854f0a86033452685eb01ea05a42fc8a5705160db414281dd0769013627782b5081e013404d80891056294a058ca4f0c4a1914058803e816f10d40d340b58dfe1c243db8da2815f0f6431840ad8fda182c5068150813702b405a83b6812f31fc18d40818c8624dc141407d961621940b6407394aa0084011804e80bf0edc1d884ab081e1e5c528405d883a10aa024c4ef0db5011e52d86b503e21f0c3df87c90d1d01166698ce8804b295415a854f008e0092013c027013e2962013ca59004e11bc0188009081e11b402384591d1e2b74751882315e22f741ec86e3011e002c3438bf10a6a32fc13f80b7086e39ec6f4807f1cca296c11b8233045e08a432380a30e8e2974767811f146a294c6c08a4d18c610fc65d821b0dfa293c63b884109de2d3452a8d950a9a0f6c70a890d1b461bfc0228ecf144a0d1c02e8a571ba604a442b4045875a0edc026806b156a36e438788611b3e362409487790fda01740228a35086e177c45382f901fa05944c7404594ae0fb43a583e701362d42013c03115e22f741ec86e3011e002c3438bf10a6a32fc13f84371cf637a403f8e6514b6011452c80a30142282c3a38ea314ba3b3c51a85bb087e32ec10d80270abe150c22d855d07ba16fc747897707b6106470a8129139636041bd402780622bc45ee83d90dc6023c29a8cbf086e01140048a59141601fc52d80a101461d1c52e8a350b7610fc65d821b18c629347678ea31c2a002c13f8e7b081e37a47328233045e08a41118027012e11d422e82ad0ffa3a3c15c8073149e31dc2fc8b0b028e21042e08b4d01561e0c2a6804907b629e420c83df00be0784424870311e2295c1e083b300ca331459985c7139636041bd4027845208cc0188009081e011452c80a11416028c3a38a5d086e01fc52d8a350b7629340138223149e01f4585817701ce01d42c48a510ffa0d7c48380290f06000455f806b0d2e13342f282f90b5e295c1f68a5280fb00c45788bdd07b21b8c047800b0d0e2fc429a8cbf04fe10dc022800914b2282c03f8a5b0142028c3a38a5d146a16ec21f8cbb0436318c63b8a4d149e21045a6854d07b6106411482330bf23b3c70a892912422bb473d840f045e191c465807d144a0d7c055805d00ea04a404089cb02c501f652d8a350b7629342fc8a4f0d0e2fc473d8e65075a0edc026892d00d612ec374828508fe295c05c800501d2039c33d84e514a21a0c2da81a90f0607c441386410ba9017e025805f0765009e1f2802700ea17e4585892d08fd01160228a58804b10d43a38027004a0c72022c03114aa0ad4004840f00fe296c119822f0452028c050874714ba03043c1875d0156293403e8a0b014602843a38a5d146a3b3c7518bf1086e39ec03f8a5b0abe116c1ee85bf1d1e011203ec3b7009a01f4057847f00ea2082060ca55056a0024207822f045229442ae810900ca2b5c19280df08f2294a05bc43700622bc45ee8e7b0012103c6f4807f1cca296c11b8233045e08a4323813b0576296470a80a30142027c505874717e229747678a35149e12dc06083d90a6a32ec63b8a4f146a10dc41184ef08e211b408f8a551b2a294c5268c6315da21045a6854d016e1f6c404816504d90306053808901820f64371808f02aa054c2f98bf10a6a32fc65d821b18ee293c005827f0cfe0aec20785bb15da24844948a4d18c6) (ReplayFast.packedGroup 6 0x10e40008831056e1eac5498273123624640a0806700ca23b4140802b0166133427981eb0cdd050639e840f0eee14040d783ca81672934059814083d72c2c5724133949a0a9c0408a5902662934081806500ce15740f582ad091a29ec4938a5283d729343a1895882671fb412a8a570aba039c09980fd03f904ce51a825514ae157407381eb127a04cc0fe41eb94ae09244f241338fda0bb449d408180860202056c27d150102060408a5500da01fc52d4081810224cc03f8a5a8103294c526823f05ee28d43bc8a5110122a1452c87030e0218ec0568a5702660b9c17d823114b627fc05e85eb05fa103c3bb80810cea090c0fb822d0d0a1a6c320866f03d609ac15242fd815a295c0998a59149a0d1c55f82d7004e1ff411780e30ec508c6526810304610bee04f8a5885ef02b45268a5714b20d1c17b840f00110bde52c8133157e0b5c05b87fc815b1fb452a8a510ef228d45018809150a18ec07e80f50e0614dc49d8a590ef228d450182f115120f4417d8701087202b417586ef056e0a9417b42fb8492296a17bc7b508a10bc61ae836113a50bb645482ec85d71c042b841959b16367c0ca42e780862954576800884bb0d1c202888a8463295c14d8347018e2812115ca030ef228d4115857f0462118429b8835079502c652a84ef0161055e156848d08fd051e66e814719b5052e011802104ad04ee09d814b04b905560aa815704b9006e00c801b04ad0b966c082bc85c7318409042cf8f660732164ca7710a1098e13189be816702cc3a14109946a0422163ce8f1d221e6446b89670d1109b6431886d04d905be1628cce820b04140b7417d82fa2952037c06f001d0b160e988c5169d0b0e3d882c28523333c14842c38b320a6215fc2d70ea1084e19d8212857b362415842bb94aa01362ae804c856307a410242af94ae0a6c293838280f7157c100807a854f132c52942a183b20fdc6c08a53164e2744208429f8b7e004c4f742138426172a14aca51198e164c1b24233846639ba148c593156d0a2e65881e0851337f46ff883b164e245c55a4287832a294a13ec35714b100960128cb1105909ce1fc83ed0b5109c61a68ab284d31d6452e42659d1e259c748416f898205ba131cde90ffd09761898a530662295212bcab914a507d6370825303e90816482820504a71edc6cf403b949e046c468803b141d091e52880690c922ac447141cd839a122c63b80ae846f29342658140846b0fdc4288b4a80a70a7402941e18ca22adc0f0820b8b26082a119c9bf0b3e381a114cbf10d0e1b2a113cb4b118a076210cc1030dad08460bb81730a19083e0ee88f2841733145a5420988a62b0422741b194a2331c2c98ccf08ed031606281b0818303042458c77121506660e98b4f03323182049c6f50125029600581dd04fe23cc052408b81160bc2102cdbb0b7907e66dd873a83eb36ec38741ef9b721cea05ac9cb016907a64e58da483cf243405a41e599ce0f6a0f0cce71669077e1be8cbe811f023c65e41dd811e32fa005c08f0015076e46a86ce83b3235436841d391aa32ea0e6c3d90d9907061ec86e281830b1c36640418182295a00ac015008100fe01f8a4e8367105c3d2411780ce045a0d3caad149d03f645380fc82a7054c52e41659352059203cc079149d064e20b845482e31e141e4414d834e294209fc1a3032504be069813e823f24cc08f4125825e29ba087c25d1261040620e88a4817b02f452e40898202022207dca9114b903d6454817081ab161c52c40bd946a184a058ca5505a204b2049c27f0125029606b8370812703d41b8405b90ba016a045c2c70dc501b651a89330b75016e2eb86c8808b29446638593008901360738a42804b294466286330089004e0458229009a23c415080a50116229c45485650c860be401289d914b22284527806d0026016a036c025149e040c02688f10542029404588a71152159421c864305f2276452c88a10346004c52880b1029a208c0364013901226e404f80130012103c32a88c9016e01ac27b405b8a22128c3a3404d8116009c04588a711520be4052802513be276402684cd0bca1304529404d949e022c026840f0011013604588a100b600945128a530572153c52c8103044604343fe8009009a024c40b82b302ce24b41818940814b022c0218a548117294c52c8249144a228458a802500b6293c05281030a9e29642bf823f0346092c36a80b7022208f428f825f0ffa022c08685210566089c14e8aff167e049426384db101602f424a82fb0a1502f6526810311f2050412f8316814b29640508a53016e23b2044c0e30179016e58a805b14a6296412481b280b722a445388f100b6296445080250e3a277c38289d9114e22a44788a25014a264416f85e514aa028420089971046294c150874714aa1afc044405b80b6296452982d101aa295202dc8f10de623c445488a701f629642bf82a1004a277c4ec8b15144a10043148abf0c7a2c4c05083f90b8a1d7c27187c100b622e411f81a30d46296c4a9889105221d1c31389a309e103ee52a80d58542178a052c71b0e0a29642bf82a1021e2aac05280a101f6070416f82e708ca03520e0c2a10966178c52a84e9149d00965268a59162a00941248a5314b2028415c8a5b0d5a028c3a3810d053a24720d9c0a10572296c35680a30e8e0434091c29d1239))) (q (q (ReplayFast.packedGroup 6 0xd652a84ef006a0ba409642078aba065c12a80e7041a081a14ac08305290ca61f68b42825732c463081cd1972293409583ff03c32adc4778cb103c22adc4148068822b143c08a83630ff90c7e59382628423084453f41e5996219440f2431d813e296218dc08f0015097602f826b0e6e097202bc3ed00ad0bde17b86e483ff07fc40a431988221b92120c24106550bde5ee8bf105ed08a65ee8228862f296c29d840a862b15cc1898a56846b32c441d83cd062608d2180ca4d09960c02189c147140e168a105c27d0615059605080a302c9079623b820b03c909d66f48ddd1be227041c6883b079a1b7442882ec806f3a443cc88d704ea00da188c33b0bf50c2e6f4806503d608da182c05b11e10a8e4f18de9164e1b741c6844b054608bc41d86e88547278c6f48ad105450c0e06988de8603067c0d080bb124e0a02151ce7103fa018c22482a285fb39bc0fe82eb03a60fbc46c81b882cb02ec0b242fb89fe222217bc6870821091e658819b11ae2d2c41483f6845b2704116844b1cca1504117422d9cde07f41758233045904ee0ca8b5d07ee04ec0aa884e8413082412342ed9b021042175ce7b0e5508c673d876504610a8e73d82a285cf08242c7405794ae0d5402b42cf9c2a08da164c5730181077e0ef88f284573a0c1e38e9d045509ae6f4857304d50b1e73d8a5b1cce150411841a9880e15e40d442c5891209ea064c15701910b0619c85e4857f06943ba83ca84871c4c5ae8721048502a61b0835f105e02a2121c7271bba074c44c8242855b36240318065046d0aa614e829b14b61adc4ff85a684d71c4413542a7939a2972121c3c713c6090a13cc1d304f10a962a3812685471cac29141ff83fe0b043164097812e0732150cea30c190a7e401881314d10a4652d89350dcd09fe3438226821f175c087427d8686017a13dc34303e908ce73d8e9b1d3a3a3c74888431d06126c119426b8e4209aa129c7131132104c129424783a6091a13cc22b078d03063898899046d025e462809681170304462808a845f1cac117422d83a608b2121cad3048509ae40a825284c336040f3425d83d637c439081db04a71c9c4f181d315a6091e1e382439d3608aa11bc72113c608c63938ad3045f074c74d822d87de08ae30681b88447381c21142138e663a62104c56d0e5107f62b68e8883d737d438b41db9bea3832005c00b04fd074e767872e83733b3c36f406f8abe2b9200bc06f14b9005600b8014822f2a2c08b41ab8962295a039c073149d05c604f8a58827304e40b84029805229520bdc351057d05ce0fe8a50828b082452d412b8282076a092c12b024905060e681d2817b106c27080bc8117022c18d41338ade1c4a097c43302f5041e24c89690936084a07fc847054103160d5842108c501fe3c98a3a800b001452c807f085e10c43fe407f94b201fc06280ff13fe1de435b87eb020e04bc52b8a510c1609540cb84a901b104be062875d01fd041e0028a5305b60fb41a38167001103fe0dc8004818b001452684e114a613044b08a58817f1724334407f80fe296a05ec4b912c102ce3cc826506ea0b1a054c0e305e5027601c84ac812b09841234081838231fc16786cb058a0a4200dc9bf00360272039c04914a2197412a81af086621cc251828080d3211c3b482c880cb37a439c805f1be9018e6f487170e2237d42b98dd30579017e0f7825303f1011e1ae8a5880871e641328a68805b3a3c748879910861a3446b896912ce221c1e085d1054a018c2c6400594b2001452e857f06ba153c0138320805736541508a5480530aa4039400580860012011c35d06c21d02002ca53000a2954036807f14b50016034808114aa28d452c802300d229641a38081000a01941e0858d081e0022002ca59149a01a4040855d14aa0b9c03f802902ee05cc3a1825d000900a603f8a5b1266020451a8255149a041c0348a5907da0d1c0738a5505ce05b42c480a9000a00a426684f305be2afc2078008805329340838a5900d200a40168285004e08bc05f80948053293408382230d2d008e011884904aa1732011ca4d01021574173802302ee05cc3a1825d00fe0012011c081146a0954526810307da0d1c46880230b1200a411b402394b6051416f8167001100162ae801d00460ab41de8005081e01da002ca5b126627fc31d87ed07da0d1c3bc8005055a2abc02f806b101e038433985b50d6a011c1bc86bc80530d1c526802900560b3405980bd055a03fc14240bd8aba0ec40338a7a8167293407f84ba813b2d744724069810215740738a550ef2295c034875d04aa016c04e88f10d560334422409d80b61de43ae8a5900da296c115805b013a1e9c080409d88c21b1c03582550aba039c0fe406994ae280c040855d01ce29541738779146a29340998a5b12660a7c3f680690212294c266899d134202cc45388a904aa18ec0818a8510920f44400880f03fa01ac0708a6904f60de411f86af013902ce4d0899d14ae182c3f68a350ef2280c499829f017a18ec542884904aa06bc400880f07a20f2c06c806b095203844a58a6904f2162a04ec12f0ac901a652b8a590c1628d43bc8a0314b624cc14f8a4d0102157407382e70e021c0c08388f112861e9c0628a53016601a4202809d0e7a0fcc15182ea8167095405982550ef21dcc363806b035e0f2a059c2f905d6) (ReplayFast.packedGroup 6 0x30c49981271cce2cb412e40d194aa016c068893d127e049c2ee88f101ea1f444178a5100d6039c12a817280c72934631807110821cfc6c4806303d2187c0c580651bba37c4074806514a602f4751854114ba39ec06e89331cce385412e40dd809a294420082d109de0ad42a08a5d140639ec54482f11c2a2b64521822f01ba27041e6882a81d329546ca8e15045e0524144826281a31fdc52e8a030b7e0f7c54488f10d5612fc1bc80e90f22294412a80cc818729740268a5101ea100452982d109de280c1ef8a8905e2229c521833901d2037426b83050a65008e5ee81c1149e31dc04b81dd001633c46c0850917e208a434381990436035c0f3801b1ba615bc52e8a57140639ec5298a5b1cca24cc134802302c22a2470a8a4d18c601c4420873f1b12018c0f4861f0316034452781031c2a39ec27782d10802057c56c8abf01860fc405f8ea304ba3a3c74885db0dd2125c1ba40d19b2a034416d80be81a33a8c12e8a95029102fe260821e815b0aec528401b94b2293c52e801b12660554529401b8ae6293c52e8a530036280c1ef8a591c2a0e1445d88a9114e29546ca80831d4602fc05d80ad00b60a0c15c87fc817f36046788bdd0382293c63b809703ba2fc411486870332086c06b8ac914ba280c005850903ce37a473d8a5314b639944d38a4d18c601c4420873f1b1209ec0ca8711071601947478e9110860dac24d833b063d02b637d808c8107296427082d9017a160c4d380a11416044c526401b94b215cc6f48bdd0382293c63b809703ba002c6788d810a122fc411486870332086c06b81e71baa15bc3888e7b14a602b4081811b149a318400d854101060552056ca530ae637a45ee81c1149e31dc04b81dd001633c46c0850917e208a434381990436035c0f38dd50ade1c4473d80ad0ae637a45ee81c1149e31dc04b81dd001633c46c0850917e208a434381990436035c0f38dd50ade1c4473d8a53017e318400d8541017a020c0aa40ad949a318c03888410e7e0af46c483730c3e0a1c6ee82ef089202b42a080bd1d46082470a8a9c815b36046788bdd0382293c63b809703ba2fc411486870332086c06b8dd518c62934420873f057a0dcc2b98de9001614240f3856f0e2201c46c4861f050e377417784491be20d1c73d8a5d14a6296c73289ff15a62a2417580ad149e293452982db0982087a056cea303fa074c11183c70dba06e419f860d1d363a3c74888430936126419d8b271b2a0ad427782d108022b6441540839d46297452982a90fee0fb46ea868717e233c46f48bdd13fe02b435b83bd078238541c2885114aa365439f82bd1b120dcc6cf822f153a08545ae8b33156a1094663401b98c2297452982a907da15cc6f48bdd0382293c63b809703ba002c6788d810a122fc411486870332086c06b81e71baa15bc3888e7b14b639944ff80ad04b22a241de83c101061cfc15e8d8906e638541c28d951b3e006c16d8329141604341c880e312c9006e751826b06d6006c37440bf94a6293c0aa8a4f01a229743fb8a5b13fe268c13486b704b2269c47481f7106e09bc458834f0bfe18dc3c6821903e229442da80bf058502b64ff80ad14090e3e10c8922871733c45ee81c1149e31dc04b81dd149a210463180af169e086c06b8a5317e201c4343873f1c2a12246c5819504b905266788bdd0382293c63b809703ba318c0578b4f0436035c6f48a5317e201c439f8d8b032a12240328ddd16720daa068ca53099602ec14d8a4f14ba24cc1f68269144a0584502874b047e034437d8057153e05221c4ca59070b2a5c51f437d953a0dee4f1844905fa0d3411743779be21ba441d89c080e32934527884118ee318c678821900e109766f4825c86eb1f840b443739bd215cc40a41d997ba2fc434381d886df31dc527868706890db61458841025507b62ae81ed075909e652e82790c990dae4f1822f0892150473281fc84571ba413541fd9cde07f417581d31cf608aa13ccb1b0a2908ce0b583490e42278c569872b046609e21b3c9fd0f0a2222117c9e308920826225822f01aa082203bc7d70ede01da166ca4f09de2c2c19182cd14410b3e3fb86b709510a4e52b853b01a20284051834701121e543fe8293140a0efc1dd82cf08ad090e482824286cb3a3c374845b0df10d86678873f043231821abc2b509de11fa1aac25501b10d467478e9108b6126c4964211949e039c2ae8210801f034c00742ef9bd215cc177434d8a8239921a5c6e513e10d262b9889882d715cc3894033949e05dc019816a859f131422282cf14cd008637d87fc8033006401041859962318466281d914a229340c2863e804329440108761154a2c821a2cbdd17e208a4113411594a2164c6638cb117ba2fc456581d911ea052a046ca4d047e034404680bb01420a0202ec5290afe045402e434394b6293c37d8a5314b202ec3fe42958df61ff20aaca5b01761bec3fe414b99622d74143814b02aa0a5219bca4d032e08fc13b85aa851b294412a81970f3d010652b853b050209c4146804080af295c14d80568417362c0ca820a866b1054176432f94ae06ac1cb832884ff32c45288cc70b2609fc1fb432d8bea096c4d242e98c760ba2184c68106110ba64048af4859f0b2c1f48a048483295415a897b064908ee52880e704aa154437c420d84760902096c0d5059d)) (q (ReplayFast.packedGroup 6 0x2adc05a856f1bd201c46c581e9040a07ac11e87751c2a39ec52981611bd2374c6c581e9040a07ac527810314ba385452c89ff01aa39ec529833109de0b4420080a301d23a8c0a4813d01520d7c03a8d810066187c5ae815082c336540ca8ddd1be204c47518191149e296452984c1043d04c61058843026105460328ddd055a0ddc1bd413d81aa04f41f3414984be155c0c4413d94ba29645188a2f1bd239ec52983eb07e20fe43b2815103fe04b206eca4f003602040688a5914a603741808e6481bb0c746788bdd0382293c63b809703ba002c00d8081005a034463180af149a21045a7821b01ae0dc43198dd31c2a296406a8de914a601c45a68ab7016a362c2b781e9040a07ac390813d005a374c6788bdd0382293c63b809703ba006c04080d118c602bc5268841169e086c06b800b06e218cc5a68ab7016a15bc6f48a5900e2362c0f4820503d60374529413d9b2a06540328ddd13c637c45268e1514b2007c11f81bb0342213413b88cb13820bf475184c1115e22f44f341319b160654032820b06f63a3c74889c10936168a03cca53149e29340748ea314b2028c20084ef056a0cc46788bdd038231dc04b81dd18c602bc4208b4f0436035c0058371169a2adc05a856f1bd201c46c581e9040a07ac3438bf10206385473d835f044a08840f6816900f23314465812786fe20545ae80f386b20dea074ca5905a202fa06eca59149a028c20082d1056a03546f48e7b003e08fc0dd819f034209dc1af88cb07ce02fc40a813d1d4604b41a8826681a329743ba8a59163a27fc52987f70d6e05844d1842506f219ac3c884bf01a202ec37d87fc81a3225c07985dd1625020e2ec86c8805b020400d8a5d14b203545278a53147e2954068801b14ba03545298a3f19e22f740e08a4f18ee025c0ee800b14b205c45f882290d0e066410d80d706e209844ff8b1d01063a8c6ca8081146228bc0168a5914a6297407a8775147e29544ff87f70d6e05844d1805b06f219ac3c884bf0506237c00086fb0ff900b65268c6300e2210439f8d8b091207d46c58a53147e36540ca80651bd2017c0f58e1513c61124526810314b205c452a83471cf608fc0168a4d047e29641f681bf0376213418089dd167e0ca4732817507f6100c118402d91f218f412d8af5005a031410540d194a2032410c8a4c819329442ae860b13fe1fdc35b89a300b6065c1aa84a90ef61df4538843911c2237c000881109221ff415b842109010316732808781760082040c01b14ba385452c8b1d13fe03546788bdd0382293c63b809703ba002c6f48e7b14a6295c6ea8573147e05c452a8d9517e208a434381990436035c1b882610ade1c440418ea3010e15740738255032e030c02d808114ba1dd400d89ff163a295c0418ea3010e15cc6f48dd514a633c45ee81c1149e31dc04b81dd001629641f6817117e208a434381990436035c1b882610ade1c441a38e7b0fee0aa435b8a05077a0f04428836105ca0dcc212868d025a399405d86fb0ff90206663835503f6020403382e506e60dec54e8195018a29c40008119038e23e2062c55d149e095407381fb00ce1be41aa8cc70d6e29745298a5705521fdc4ff8b1d01063a8c52c83ed02e21a1c5f8834719e231dc73d8bdd140a12a41de83930c0a214455f868d0c1e23b40968c61018a3992061ca570ae637a46ea8a53147e33c45ee81c1149e31dc04b81dd001629640b88bf104521a1c0cc821b01ae0dc4130856f0e22365470a8a4d18c601c4420873f032a362c244806506f9021e00d8a5d01aa27fc58e8a5701063a8c2b98de91baa294c51f8cf117ba07045278c77012e07740058a5907da05c45f882290d0e066410d80d706e209842b787111b2a29541a38e151cf6294466289230c660b941b9837b153a065403883f7055228141de83c110a21b4c6308103047e021c58688f90c7a096c12f8af50d1a04b473282450525021e0df81bd0701020e52c8a4f14a6138408d82d912e6262c04182db14161ff410f832901c612d425e83f507f6100c4b18497128a05fc3f0816c8037293c52e8a53003606943ba8a5106aa1574073825503f6019c0438a5b14b202ec08c81c7099d021e00d81a514ba1dd4528855d149e095407381fb01863a8c06886490d0e2f740e08c77012e07740058cf11b0214240ef80d703ce1be45f88cc70efa39ec5298e15010e006c0d28a5d0ef61df43ba80d114a21574527825501ce07ec061843914b2032410c8a4c810f29546cb833109de01341ab8ac90dc2021c23c80dd149a318c4208103006606cc3748d89165a399412e40dd949e295427780c905be0902064c9330d6e1bdc4d180c9112d034600d81a514ba1dd4528855d149e095407381fb00ce03441aa40c9949e294412a855d01ce1be4279888f019103465278a5d14a6073c0e881c714b2295c26783ed068e087408c40c380ce293c12a811b0262045a031ca4f0aba039c103807c8037296404f801a804710944db401b94b22f740e08a4f18ee025c0ee800b19e236042848bf104521a1c0cc821b01ae079c00d8dd30ade295c6f48e7b14a6008c2a080bd1d46018c5278a53004602f47518bdd038231dc04b81dd001633c46c0850917e208a434381990436035c0f3801b1ba615bc52e8a57140603442a08d811cf629740268a51124603d46c481e91c2a) (ReplayFast.packedGroup 6 0xf9c1fc80dd0ebe001c586811d023217940008a2f1462020c02188d712420c2206ec9a314ba24cc73d8a5307d60fc41fc87650ebe020c42d88a71022225c37788790d660372014c2ff19e22f740e08a4f18ee025c0ee882d01ae024c05a856f1bd2365c17281eb0e42122452980291b022cb46c480651bba0ab46f88053054500765288cc7051a039c12a8219009a164c103865d06de3184732882b07ee00746c5836503d20ac406840dd86120a62041ce6514ba03d44d189331d460ce42f182e50bca04e435681eb025a27ac40a85b51bfe130c4dd406380f2293c52e84e10236020c07a8a5104aa282c0314083949e020c52a8a53002a02f416d834314ba01e44fe89a300b6029c061c0a314161ff41af874f00020a7407285e281530b643fe40a785720c0c2f34083949e0ad40408a510686293c4d18401056a294c52e893305b6138403c89fd002a03d40418a4f14a610040a4801502362c341f582db0142028c054821f050216c4071854502b5020e55f835b05e21ff415c85e701a629645298989017a020c46f4081941629d203cce15002a33c45ee81c1149e31dc04b81dd003632c441680d7012632e45f882290d0e0db405a83431bd239ec52e8a5314ae37542b983ed147e15bc1728711035a36541b9802f1d460dec54e819504fe014c11b8e650df602ec3fe40538d0e2fc46788c77149e2f747478e91033625a4090841518c20fdc10c8cc506dd00be52b834707da046c05e82db05b2050c5868abf1416087c3fe83fb0806268c25a80e30bce0b2c4b18a0511fa014a016c2db0982087a00aca5917ba293c678801b038231dc04b8cb119722fc4114868706da00b45268841032e33141b78a5118c6267c6c581dd105a035c04980b503d207d40d0819f068637a473d8a530602399403c8d95032a017c0f58e150102030c00d81a1005a294c42680811c2a33c45ee81c1149e31dc04b81dd196220b406b8cb917e208a4343836d149a21040cb8cc506de2944631899f1b1607a403c8d95032a017c52a83011cca024c05a81f50206067c1a18e7b07da0d1c0b3863d014608943fe830905b200541478ea3005e029c01940c39ba637746f881311d460b8421780dc810329345278e7b14a6295c0618ea309c20b64505811280f300b4529801b060239945268bdd149e33c40e08c77012e32c465c8bf104521a1c1b68841032e33141b78a5118c6267c6c581dd105a035c04980b503d207d40cf83431cf60e146e98e1500f203a415888ef10523a8c34680d0805b31dc1148cf117ba0704527809703ba006c658882d01ae024c65c8a53032e331466781e1016a00b42b78dd3147e03ca016c02d01022962079cd95058902060cf8a5301761ff2019cde903d608dc1058235102900b652c8cf117ba07045278c77012e077400d8cb1105a035c1148cb9032e331466781e117e21a1c01681851b1607a46308e6514a20d0c6f48e7b14ba294c01989fd01ea38540a38e150066006c529884d19e22f740e08a4f18ee025c0ee8cb1105a035c1148cb9032e331466781e117e21a1c01681851b1607a46308e65068637a473d83850802374c0a4820503d602041ad83e70c7a0fac1f883f90ebe02a475180d10336176c346821710760dfc40a828701e5051e6ca819500be01940f5814714aa294c426834314ba3a8c02d80dd00020d6c4be8283053a03920a3c0d106f63a3c748819b04c6126409ec96906690396356891c81bb067c3fe40d19bd207ac11b830b102a0a1c41d83cd062a21441bf40a986b61f144be4081833e1ff2019c01b14a633c45ee81c1149e31dc04b81dd196220b406b82291972065c6628ccf03c22fc4343802d030a362c0f48e65033e37a452b8dd50ae6081438883730826385451f89e31b2a1ff40ca82d9153a3a8c17e402d94b2294c527801b0686399463b822917ba070404b8cb1197233c40cb8cc5199e07841b78a5103ba20b406b8de91cf600b4529884d0982087a016cea31c2a00b4019801b1c2a294c4268a4f020639940cf8cf117ba070463b809703ba32c441680d71bd239ec15a84ef070a10040518dd302920d7c1f3822507d60fc40b485f911961c441728815046e3a3c7488497125a11a40c0403394aa365424480331d1e3a44421849b093225a42d1833b082a1c441fb8195026237c46ef8d81164d00ce6ca848914aa38545298e65032e33145288de91cf6082c11a83f70e22051c5038237067620540f7813b1b3e36046c4402d9c2a006c529884d032e33145288c77045233c45ee81c1149e025c0ee8cb1105a035c1a18de91cf6295c6ea802d0ae60ca452a8d9505ca1c4420783730c7a0c241bd8237153a091c0ca402d94ae0fb40d6884d149e040c0cf82b509de1ff420085ef044a0f042fc882a8037293c529801b02aa296200dca5d149e294c52c8081005a29442ae80e704aa00cc0fd8067003602ec02681190ffa295407280c91499006e0168a51149e00cc1aa80810c16297400d8b1d13fe02a40168a51149e086452c40a9949a1fdc35b89a3112e12a453880898de6271203acb59026100ce016819714a100b6040801b14b2293c52980d1149a03740168e65017602243fe402d805a374c6788bdd0382293c63b809703ba006c04080d118c602bc5268841169e086c06b800b06e218cc52e80d50206296406e809f169a)))) (q (q (ReplayFast.packedGroup 6 0x374c15881eb0036362c1438d810c3d006e70a801a806f297400a806d015900ce16d84c1043d00b60038a4f000a0d0c52e800313fa294c526893301da2fc43438bdd0252070463b809703ba32c4416800b197208a442081e5083202d400f8c631cf61e0c07a80ab13a604942df82f9005a293c5298a4d05b602fa016c02d01fa1fc43f48a13142e18ec5298385116622dc52a8109133a190444389210d3a09b449c402d9ba615bc0168ea314ba24cc4fe89d301fa1fc43f487830b7e284c50b80f5024a0be470a88090c761a1c5f88bdd05d22c7c08480371b0226743208d89110e18b449081e9147601fc12187a119ba02e430f402d94aa0ad456c804e802b29743c18a3d01ea04943754003800e297451a8007149e001452e80030686293c529800d002a1d74016401580da1d7405640039cca29640198a57149e001c0028a5307da0d1c0d6806314ae15cc6f48dd517e2293c00380050d0e2f740198129038231dc04b81dd196220b40058cb90452293442081e5083202d42b7871114a6005417283730826365452a83ed035a0104751801f18c60d0c73d82e900b20654030800311ae3854135406394a2157412a8197066e2c841aa804b0396072410e406195aa0a142f682071989016652b8dd51bd2377417781fd1c2a2a72025ca4d02ee2d42020ca4f0082296200ec431003901065298a4d09820b6c10f403394ba293c0038005068624cc6ea8a5717ba070463b809703ba32c44168cb9001639ec52986f10eba268c5288cc70362157412a81970b26081c667836f0832161405a856f005a3a8c028806d09e20b7c06f82ff05ca384c115402d94a2293c12a80e70aba05cc0138116800f001c52c401d81c6067c0854007813e001a006ca4d0996249c0818757047e1d1400f86fb14ae031c14d853b04e2281400682f50f2a010200dcde900ca377412e836b1be2210c0f9401594ae0fb40d68a4d047e007c15a84ef05a21004051882b078201644f985ef00c2012c140881f118d001e52c8a9714b2293c52980c517ba293c678801b038231dc04b8cb119722fc4114868706da001c0388d8b03ba20b406b8093016a07a40fa8a4d0206005411f823904b618f4529802d1d4608646628a511082318c1a18de91cf600cc5ee8a4f19e2006c0e08c77012e32c465c8bf104521a1c1b6800700e2362c0ee882d01ae024c05a81e903ea294c00a8a4d005a3a8c10c8cc514a2040c11f8239161a210400f8c63068637a473d8331056a13bc0318e15147e374c10281eb01a23a3c748884312d2126400e406388020b4412f801f14ae0fb41a381ad1056226c1eb83c10a7217bc1958b51029e0c9a019ca551b2a2bd40ca805f00ca07ac70a820b06f61a3413188ef05d900762d18415024d001e6788bdd0382293c63b809703ba006c658882d01ae024c65c8bf104521a1c1b680b51bd239ec5298e1500c63a8c0038d9501e6122400e8a51198e0a342c9820706de095c1fb8d8b032a017c03281eb06f6098c6c08b26805337a46ee82751be20c4c4e0401d949e294c04380a10c7a01e452e80f500c6001c52a805b00360d0c4d189331c2a00545278e7b14a6399400e863d19e22f740e08a4f18ee025c0ee8cb1105a035c65c8bf104521a1c1b68093016a03cc6ca8a550686294c1f683f91ba61d7c172802904ca1e6446b8b1306121fd43fd8590805318f43af8e65014633c45ee81c1149e31dc04b81dd196220b406b8cb917e208a4343836d091229741a189331d4637a4529820b0066020c662885b114e1bbc10c8a1b05c500760148dd3068e037416f82d711da0f8c08c82b901c6237c478828301a61acc40886ef0a0a0adc00e8e8f06a211644c08b0b00d6096c228401d9cca00a46e98cf117ba07045278c77012e077400d8cb1105a035c65c8bf104521a1c1b680071b2a122404980b501e6018c7518e151cf6294c105801d04fa01d410c807705c501d65ee8a4f038231dc04b8cb119722fc4114868706da33141b7807481bb33c45ee81c1149e31dc04b81dd003632c441680d719722fc4114868706da024c05a800701e637a473280291ba615cc38880791b2a122452a834300c63a8c70a8e7b14a6037413e819500ea0dbc6628219040e318431f80690c0e19fc308875f15ea22fc3c7863481bb0d1c1b98167046e0c24132879911ae1d7c57a891912360a7a03aca530276367c6c08d88805333c45ee81c1149e31dc04b81dd003632c441680d719722fc4114868706da001c6ca8489012602d407980631d4601e470a83431bd239ec52982e503d600747478e910932014c0ca8074803b33c45ee81c1149e31dc04b81dd003632c441680d719722fc4114868706da024c05a800701e637a40f58d950912018c75180791c2a39ec529820b006608dc66288150432081c1e68c610731001e0318ea31c2a00546788bdd0382293c63b809703ba006c658882d01ae024c65c8bf104521a1c1b680b51cf6294c15a84ef05a2100451f8dd30ade00745278a53010e01e46788bdd0382293c63b809703ba006c658882d01ae024c65c8bf104521a1c1b680b514a628fc6e9856f05a213bc19880631d46385400a83431cf6399401480a3014218f45298a3f1ba610040a482d1134629744998de91cf6001c02d80f5134624cc512835f057210e446f82830d66204437789b0800f) (q (ReplayFast.packedGroup 6 0x35473d8e65008632c4095859306de02d41fb856f1b160ac43898721008a00745288a4f003e2962022cea31b0204546ee88990182278c0cd83190459010e52689a304aa29744fe860b00961fdc35b81970522168453884a90ac100f61c48a52807300745288a4f04322962010ca530712295a00ec34319e22f740e0803d0006273c658808f149e31dc04b882d01ae011463180af19722934420828b14b2297400680d5013e01c46c581e914a60cc416889fd1432228440d87850f0e13bc08181a5047e08e412d8051110a07bc30d863d100a024c05a81f5003a3a8c5188a2f1c2a0c1c73d8385004205f46e98e650072377451380430181014638f8a0905060ad420085d8808b18f45278a53008a1bec02840599962293c5ee81c118ee025c65c8bf104520db2028ca5901761ff2022ce65000600f452e89fd1432228440d87850f0e013c30d8687008a374c6788bdd0382273c658808f149e31dc04b882d01ae024c65c800d146228bc5298a5905a2385418380d51cf62bcc5f8822906da02d42b7817d05ca00e4513805113123a8c5968ddd018202cc514804280a327f445086c9050620c440888dd0b15013e38f8b10808b0e24529403d94a60e2452b401b94ba1dd4581400d94b2006c0278a4f1b2a003452e834313fa2f740e08cb10636023c00188a1060e33c416a8933113a04fc5288cc7008a158c2c9825501ce086406b82010df203345268c610832098412b81cd1972333c55b80f3091200f44fe88a1027e1384028403d9d4631dc0578e151b0236246cf814b00be1c4c04a8003060e39ec5ee8bf103b21a1c18683f700d22c9c6ef88990bf600f2027c09f000600341838cf100362f740e08cb1011e0d0c52e88a105aa011406b8a510b26331c5f88687005e32e46678ab7009e31840ec83f71b1607a418d8419016a07d40308dd300b23a8c52689fd1266158c09f8a53066239ec5278c7704aa039c37c80cd061a1a34034837f1c2a090c0268e6480c30e245294059801a0d0c0018a5d11420b5452889fd1266158c09f889d09be01465288a4f00760954073807b14162612027c00d0686000c52e88a105aa294410c8a4e803b0b442c184c11416224a00dc00d0006273c00e804f14aa29345288a5d1142134c00d8a5b1406294c2a382a508721ef42b181a5149e095407380bd03f6291441180e70756290426a404f801a000c4e78a510036293c0268a5a803b006c52d8a53001a000c4e7816514a1006e00680030036007452a8a5d11421d04025871f14e10076006801b0006297445087410efa294c168860b149a000c52e88a1003a29440cb86b71406134c3a089a30096237c53888e1106212441398a5d003a29444998563149a293c12a80e709de299437c82cd023a121421e81b6809729343fb80888037000c52e800d114200742698741113a006c529800314ba00344508a03003a1d04499804a8037027c3be8a550e3e0a0c21c8a11142a17742eb8a4f124a22845018a511266158c0d2825501ce040c00d84cf03f61eac126806b0cf2038434188870f921e02025c2d114ba29442b181a5149e095407384ef020629940d480cb0df21d342678323012211e40bc8137026a239c15580f912220c3a006ca59013e0032020c9a30581007652e8a190eea09e2006ca53001a29541c48a568037294c16d84c1043d003652b834714a60fb40018a4f009637546788bdd03822fc4343802f03ba006c658882d01ae024c65c8a4f18ee08a41b680b50ade294c52b83ed035a0d0c2b980031cf60034001861b14ba28644998a57068e249452983ed00b6268c01b85e50dda139c0a9883f0d4223dc1e18a04801b29346318071043221046c58cc5056238541c48d95032a3774006801d01510036751800d0081012e528819704aa0d541e5839b00ce17bc08c88f9038a070c1c340419baa295c11982530dca3a3c09e8e90806f160c003401b8082294452b8a4f006e293c00d8a52806f00dc52681030dad00de5288a4f01ce09542ae8a5d0006151c52b8a53054a016c02580bb006e02140d2877b057e036437c843900ce291408c88231616055c0d3404b94a2293c073855d14ba296c20f89a3034a1dec15f85e511d21be4273843907560b4c07d84f3161601ba01bca51149e095452b81ab072e0e6c3fc8037065101060018a4f14ba1dd4529841f02a900f64e0836a806f294412a885303c623b2019ce8f1d22210c083402f8116293a010c0bb004100b615a84011391007e15a8080801b0034732401b94b2294412a84e101520b6c50587f906520e9439a401599e20e3a003ca5914ae02a40cf802e8007296404f800714ba28d452780070686000c5298a59002a02f437d8037011900567328a4f000e00141a180030d0e31dc1148bf117ba070404b81dd196220b465c800b1bd239ec529801b149e2974529801514a209540cb801f14a2293c12a820701ce27f4270811b126603b4013807c803f1574028806d023e0b7c41180de80372934631801f025221040f28419016a00b45288cc7007a362c0f481f500663a8c00d8a53149e29340038005005a294412a80331d462f740e08c77012e0774658882d197208a442081e517e21a1c0948c63198e00f46c581e90016106405a81f5040e039c0818e7b042236540ca8e1504ba3a3c374804b16160acc22c817a8037) (ReplayFast.packedGroup 6 0x97c088851f01421ff429081d711da205c59f80f115fd000600d8a4f14aa0d0c00080310055000652c80030346007c00080cf086610d43fe400180060024124801f0686006c5278ea314aa294c52b8dd313fa03d400e89a30142028c3a380010bc60ae43568123021900ae52c80270006068c2bf80cf086a00a2007c02714b20f4400180f50e3e003c526804f057200a60d1857f019e10cc3fe402794b20f440018a5701ea1c7c0078a4d009e004e52686ad0572295c4fe800314a6092448e829d0142028c3a3810c801f004c2bf861b124a286402285f5065a08641b4825b068228242eb84fe80030004148800f0ff900961ae81a30a9e02dc2fa824b04a2097c088851f01421ff4086852111da205c57f84950885007600182491cca37a45ee81c107a22fc4343802f03ba31dc3658199043633c406b80591962007407982e503d63854390835d1b2a12240d1854f149e39ec5298a4d18c601c405b85f5049608646c5819504a2097c0888cc500ca147c050802913c61484476844b1cde2bfc74185db1d3a0b9a004ca590006007c00481a3004e033a004c01b068629540368a4d0006293c05b8a57002627f407a800900060f4402388090a9e294c20780a1004e028c3fe810d11da241c000829d02ce01ac49d856704e5007e001857f14b1006e52c80030a9e0d7400d8321086610d43fe401d81ae024c130401b800615fc52c401580b616e4020400d8a420832003c013126627f451a895e8007001c0188002800f0c7400e8a5514ba000c4928007149a00344508a590686293c11f89fd0e3e040c10c813f14a223e417d863d021d003652c8cf117ba07045f88687005e07740038c630282086c06b8dd5149a003409482e5149e32c414b800b083209842b783430432294400a8a5305b6130410f40159d4600e2006ca59001a294c0038a4d1c2a2f740e08bf10d0e00bc0ee8c630282086c0058cf101ae106400e82611baa15bc52b8d9501aa293c0388015032a0b946ee816b0692278c224801f149e294c001803d1cca29744ff8cf117ba07045f88687005e07740038c630282086c06b801d1baa2934527801505ca295c5298d9500e206546ee800b083209842b7884118ee003470a8a5501aa000c10c8a51198a0a9c36981831b02006a00fca5b00560b1a00dc34902d639ec00d40078686293c0038a590076294a003ca4f001a297470a8cf117ba2fc4343802f0382001c012820f01ae007401b8dd30006296400f8219163a010c09582e5060e31846c08d89022a377444c89e31cca0294130856f0e261c846588cc713fa164c06a8e7b18ee00cc75180c1045a066c17b403b8df602ec3fe403799e22f745f88687005e07040038025041e035c00e8d9514ba000c52a8d811592296400f800d149e08646308b1d008604ac6c481151b3e07e4052826101e632c47328e15198e27f4183859301aa31dc0198ea3006e377c07f82ec806f05ac390868717e200746ca8a55001a035467880031cf6294c5ee83490592278c7478e910336210c116849b062100ce073825513462954492898b12fe262408d84e1036a18f4505809d00761a9c0c7824f056e136424186b30319001e003834280370b241bd80330695001e5278a530006296401e8dd519e22f740e08bf10d0e00bc00d80a5003a083c06b82610ade295c00f8593198e295452c821918c205046678ab705ca05ac565800d1c2a365406a8e7b14a6399401b8cb1044e0fdc0ca8ddd0692012c0068a5d14a60354003404b9d460b241bd8e8f1d22210c1a5849b0676360459340378036295c00f8a5d14b2294c1f682a914ae065c1aa834703a2073c1c1401b94ba003406a801f14b200dc6ea8bdd03822fc4343802f03ba31dc11481990436002c67880d7083209842b78a57149e086400d805905ca32c46308a5307da081c0d688510aee00e201bca4f14a6001c751401b800629742a3801a805702f4751401f94a2007c1a180258006007452a8a5d13fa228402d871f05f5007e5ee8bf10d0e00bc0e081dd004a002c67880d7083200741308dd50ade295c00f8c610006294463b8a4f198a365400680d51cf6294c52c8e15009632c41a18059030a0b940ca816b1bba0d240158a4f14a629741a18a59006e3a8a015c37b069600ac164803d1cc900ae7478e91108625a424c84150055012e52e800314b22944529854702aa006e52e8a530fee1dd40018a59001a2c7450c86b713fe006c21288ab007a26da00fca51003a295452e80030686007c45080f506ce013a00fca5919e22f745f88687005e07040ee802501ae0074005841904c2294400f805901e637541728a5d198a32c41b783430096293c01b8a5280973a8c01c4045924a18f41844039801a385452b8a5307da05ac6ea8003003a29545278d9501aa33c473d83470d7a00e46ee834906f60d2c01e8e6505923a3c748884300a6126c19d8d81164d00f652b86fb0a76015c476832e80733654529813b1b3e36046c4401f8006273c52e80030a8e007452a8a1914a6295c18b8933003628944558a5907da016c1548a0505060ae405088ed072e2afa00ec01d003e296c528804d149d00865ee8d810821007e2d9801d14a2293c026803d1ba600e46308a4d18ee293c0018021060e33c400e8bdd03822fc4343802f041e035c052800d14ba385458e8cc714a2))) (q (q (ReplayFast.packedGroup 5 0x294452780e7000615440d782550afe080c396801b0042005401283a3004d00560108003000229440d78a4f04aa1cb40738551040629642bf80290002006c0108a5714b2000c2bf8a4f14a209542a38015000600045288a4f025e008c21a87fc802b295400a8a4d02061b52014c3a3004d009652b8a0d0c1600045288003035e039c2a88255040615fc4ed82cf149a040c36a4023814200aa010c01b14ae0c1c6e9800117ba0f443438bf1005e070467880a503ba23cc06b8a59000615fc5278a51035e08ec12a8e1501ce31dc2a88cc71cf632c402c8593019a08042fa8039001e02d41fb830d04ae29346308e6500521a340348905007604cc5a0872111321c9c4f18ad30066008c1f7802500423a5c3728aa080372964001800114a206bc2bf8551131a10d400d402b94a2293c12a81af09de04bc57d8119007d009e0d781d10a3100060008a58802700bc0b74011804a008c1e3400d805600dc01183ef004a3a5c1a682128003000c000843508661ff2000c003000215fc0b1400194b20004001824914b5000652c80110006294c000842d149e13840828a4d0eba003452b8001000613842168a53020a2934008802701ea004c027400d94aa00d400640278002295c527800314a60b6c008842d13fa03d42708105017a25840208a4d0666295402d81a3014e030a000c00114b1001e01989c1004620e41f78e97004900060018001086610d43fe400194b2293c52980030002295c0088041000e009c051800d834615fc02182d109de153c15a840100920bcc05880450c460c940ac800d11f101162a782f302ba02c2021c25f0a92101c0c4404186ba010200ac71f002901062778401056a153c31386bf007b13bc168815f15b2036a008ca590006068c2a7835d0afe144c00884350ff900ee0c981211b160dfa01cc05d0bed00de74e82a080673a6c150402b9ce23a0a014cd8b03d10096751864e80473a8c310401f8ade07aa00ec18b1bbd006e0148a58802f0d54528400f868a293a002ca5900022944001819d0aa2293c1ae857f002e00443fe4001949e295400d8001000a007c5298a5907da000c1a9857f034614b4007801d00560f442a38a190eea294c51a863b0eba0b740778a4d0bae22ac02a8316803b296c20e82af030e07540a2829508ce05ea007c003003a296c003800e803f006c0028a4f0006007c52a8031004d007e52d801d84922962002ca59000600141248a5a800b0014001857f0346033c21984350ff9001600d8001149e295c07a89ff1266000c2bf80050eea294c12480090fee268c35b80250522008a004c1a306ba15fc2a78005149a02dc2fa824b04a2) (ReplayFast.packedGroup 4 0x294c1f68003000229442bf835d035e005c013801b0012073c06482a91631001e52b80c9001100160018a590afe293c001800114a2154407380eb14b200541ae8a53000a0f440008cc718ee1a1c658800f17ba2fc45278229002629442c985850006154407380eb14b2005400d8a53000e002c0368a4d18c6210412585ed004a0042005ccf100e60fdc0084007800229440018a59002a0d740808e650042295c2a88dd317ba07041e8868717e200bc0ee88f30016293c6638c770452004c2c98477083232c40078585016a067400c80e701d6006c6f48e1514a6001c4208219049628d40368c630bda0b9400f8721004a3654006828d04ae360459340079cca070401781dd11e6002c20c80b5149e29442a8819d0032164c63b8cc71cf62934630806d19e201cc14682e504ae007c5a087211be2076c4f18ad30e56008c3eb876903362d240034005800a0e542928024802336545a2400d9ba6295c73d801d0dba37c41c681db1072278c569872b0022003474b8a950e61009652c835d01ce1544168815f0136100415a835701ee00f42498afe8047365417686dd071a00346c0833c8043000c52c857f0041004639580370021008652c800114a2000c2a8819d131a10d421987fc803b360400e401b94aa00d40978049005900560188a590002)) (q (ReplayFast.packedGroup 1 0x160018a590afe293c52c80050006296c0008a5102020d8c14a400594b2293c0008a510006294c00a835d003600140d7857f002e009c0038a4f14b2) (ReplayFast.packedGroup 0 0x2026452c4001800a000c000842d0299))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8400400100000004000a000000000000080008000000820000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8400400100000004000a000000000000080008000000820000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8400400100000004000a000000000000080008000000820000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 53, 59, 87, 103, 157, 159, 174, 204, 218, 230, 235] 0x8400400100000004000a000000000000080008000000820000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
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
    exact (j10.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
