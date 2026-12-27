import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe6dc6250)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c6b8c7)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11862926c)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1422741081d)) (.fork (leaf 0x15229c52889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1025fd260)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x136e6627e)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x5d03a)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf4de2258)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x13b8c6)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x10de14266)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdbdb035e)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x141e7c4f6)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(prev h 41 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023fc78881)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xed5d3254)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb5563234)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x139842)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xba15426845)) (.fork (leaf 0x1762b45588b) (leaf 0x153876))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1328b4)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd4da2246)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x13b66f4dc)) (leaf 0x2023c4748b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfc5f13e0)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11f88e)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x15226444809) (leaf 0x12fe5827a)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x17e2dc578a7)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1358ba)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0xe0dba372)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x10d197) (leaf 0x1448d8)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(bitC h 10 1 0 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xe95cb252)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb155b2b4)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11c63126e)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22c454889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x131832)) (leaf 0x1ea35462855))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd159b244)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x140850)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10e1a1) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf95eb25a)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11e88c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x12be50278)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2bc5388f) (leaf 0x2b7))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x110619430)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdedb624c)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x144e82502)) (leaf 0x1fa3d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 4 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023c460881)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xf0dda256)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xb956b236)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x13a8c4)) (leaf 0x1ea3b4728a5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b45282d) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10ae0e264)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd85a9248)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x13625449883) (leaf 0x13e675282)) (leaf 0x1f63cc718b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xff5f725e)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x120890)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x133e6027c)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x17e2ec5b8b3)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11562326a)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xe615c29813) (leaf 0xe3dc037e)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x149e8c516)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 40 5 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe7dc8250)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d239c728e3)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x11a62d26e)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x15a29416825)) (.fork (leaf 0x1622a452889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1035ff260)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x137e6827e)) (leaf 0x1fa3b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2102202402803004)) (.fork (leaf 0x14227448821) (leaf 0x160eba296))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf75e725a)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x129e4c276)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2fc588af) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x134838)) (leaf 0x1be3746d85b))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdcdb2362)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x142e7e4fa)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(prev h 41 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023f470881)) (.fork (leaf 0x14227c4781f) (leaf 0x149862))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xeedd63aa)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x11b806)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x12263d272)) (leaf 0x1ea3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762bc5582b) (leaf 0x154878))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x109e0c264)) (leaf 0x1ae31c4b857))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xd65a5348)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x16228448889) (leaf 0x1418d2)) (leaf 0x1ea3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12f8ae)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc758730c)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x13623445883) (leaf 0x13e84c)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x17a2ec568ab)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11462126a)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe2dbe37a)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x148e8a288)) (leaf 0x1f23dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xeb5cf252)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xb355f2bc)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e635270)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762bc568ab) (leaf 0x152874))) (.fork (.fork (leaf 0xd619431843) (leaf 0x105e04406)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x13a66d4d8)) (leaf 0x1fe3bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x14620c11803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xfb5ef25c)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc3d802fe)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x12de54278)) (leaf 0x1ee39c63867)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2bf))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11161b434)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdfdb836e)) (leaf 0x19a31461845)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x145e84506)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(prev h 39 4 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x7)) (.fork (leaf 0x14227c4e891) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12c828)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xbc5712e0)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x125e44274)) (leaf 0x1ca31452865)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x185703604))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10ce12266)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12581a)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x140e7a284)) (leaf 0x1e638c69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1005f93f0)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xcb58f240)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x134e6227c)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da394668c5)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x116e2626c)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0xea1742a853) (leaf 0x1288a0)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x14c69128a)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 3 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(inc h 44 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xe75c7250)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x13783e)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x7a0d416825)) (.fork (leaf 0x1722a453889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x102dfe260)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x13766727e)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x7506a)) (.fork (leaf 0x1822844e891) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf5de4258)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x128e4a276)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc5382f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x10e615266)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdc5b1360)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x14267d4f8)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 38 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2844f897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee5d5254)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb6565234)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x12163b272)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xee19c2b847)) (.fork (leaf 0x1762bc558a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10960b264)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xd5da4246)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x16224446889) (leaf 0x13be704de)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfcdf23e2)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc6d8623e)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x130e5a27a)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee39c5b8a7)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x113e2026a)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0xe25bd24e)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x148689288)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 4 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x10ea1b)) (.fork (leaf 0x1ba2844e89b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xea5cd252)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xb255d2b8)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1388c0)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1622bc1882f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xce19431843) (leaf 0x105603262)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x139e6c280)) (leaf 0x1e23bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x11620c05803)) (.fork (leaf 0x1c629451883) (leaf 0x14c868))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xc357f23c)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x12ce52278)) (leaf 0x1ee3bc73867)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x110e1a432)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdf5b736c)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x145683504)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 39 3 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14a864))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf1ddc256)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xba56d236)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x125643274)) (leaf 0x1ea394628a5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x133836)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xd95ab248)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x13f677282)) (leaf 0x1f63cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xffdf825e)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xca58d240)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13466127c)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f63cc5d8b3)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13683c)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0xe45c1380)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x14be9028a)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(inc h 44 4 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x129822)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3cc738e3)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11b62f26e)) (leaf 0x2023846f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x151872))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x103e00260)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x122894)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x13866927e)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc157b2f4)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x20220438841) (leaf 0x13c848)) (leaf 0x1d239c63867)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2b3))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10fe18268)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0xdd5b3364)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x144681286)) (leaf 0x1f23d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 3 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2023e470881)) (.fork (leaf 0x1be27c4d897) (leaf 0x159eac292))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12b8a6)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xb8569236)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x12363f272)) (leaf 0x1d239452865)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10a60d264)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x124898)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x13de74282)) (leaf 0x1ee3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2b452825) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfedf625e)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc8589310)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x13365f27c)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1722dc5a8b3)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x114e2226a)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe35bf37c)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x14968b514)) (leaf 0x1f23dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 4 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 37 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12a8a4)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb4561234)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x11f637270)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b45582b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x106e06262)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x123896)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x14224447889) (leaf 0x13ae6e4da)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x12222408809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfbdf025c)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc4d82302)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x15224444809) (leaf 0x13d8ca)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f636c5d89b)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x111e1c436)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0xe05b9370)) (leaf 0x1ca31461845)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x146685508)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 5 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(prev h 27 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x5602c)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf3de0258)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xbd5732e4)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x126e46274)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10d613266)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xdb5af24a)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x14167b4f4)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1308b0)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x121812)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x13f84e)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c678c7)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11762744c)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe65c5250)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1b62744d893) (leaf 0x14ce9228a)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023e4748b9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe6dc638a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1a233c668cb)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x118e2a26c)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a453889) (leaf 0x150870))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1025fd3f8)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x136e664ca)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x72064)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf55e3258)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x128649276)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15787e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x10de14426)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdc5b124a)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x14267d284)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023fc70881)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xeddd4254)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb5d64234)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1398c2)) (leaf 0x1ca38c62865)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xea1942a845)) (.fork (leaf 0x1762b45582b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x108e0a264)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xd55a3246)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x14224446889) (leaf 0x13be70280)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfcdf225c)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc658523e)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x19226444809) (leaf 0x13065927a)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de39c578a7)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11361f26a)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x12789e)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x147e88288)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 3 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1422744d895) (leaf 0x1478de))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xe9dcc252)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xb1d5c2b6)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x138840)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22e454889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1318b2)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x1408d0)) (leaf 0x1e23bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14e29451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x12e82c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x12c651278)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2fc5788f) (leaf 0x2b9))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x110e1a268)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdf5b724c)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x145683286)) (leaf 0x1fa3d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 5 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x20238460881)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xb9d6c236)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x124e42274)) (leaf 0x1da39452865)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x10ae0e41a)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd8daa248)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x16625449883) (leaf 0x13ee76282)) (leaf 0x1f63cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xff5f73ec)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc9d8c240)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x133e604be)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x115623444)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0xe45c124e)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x1458da)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 6 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(prev h 37 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe7dc838e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3cc728e3)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0xea1941a825)) (.fork (leaf 0x1722a452889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1035ff3fc)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x122814)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x137e684ce)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf7de825a)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xc0d7a2f2)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x2022043c841) (leaf 0x12a64d276)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2c45782f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1348b8)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdd5b324a)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x1438d6)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 15 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023e478881)) (.fork (leaf 0x1be2844f81f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12b826)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0xb7d68236)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x122e3e272)) (leaf 0x1d2394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x109e0c416)) (leaf 0x1ee35c4b857))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x124818)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x13d673282)) (leaf 0x1f63dc79873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfe5f525e)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc7d8830e)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x132e5e27c)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x17e2ec578ab)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x114621440)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xb615c29813) (leaf 0xe35bf24e)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x14968b288)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 3 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 3 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 6 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12a824)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x11a804)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x11ee36270)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2b45588b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106605262)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x123816)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x13ae6e280)) (leaf 0x1fe3bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x18620c21803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xfb5ef3dc)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc4581300)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x13224444809) (leaf 0x13d84a)) (leaf 0x1ce31c53867)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x63e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x111e1c268)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0xe05b924c)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x146685286)) (leaf 0x1ea3cc72875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 5 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 7 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x87)) (.fork (leaf 0x1c22844f89d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12c8a8)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x126645274)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xde1ac33863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15687c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10ce12422)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x12589a)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x14167b284)) (leaf 0x1e634c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x130830)) (leaf 0x1e635469853))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcbd9031e)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x134e624c2)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3946a8c5)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11762726c)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xe5dc4250)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x14c691520)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 4 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17627c4d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe75c738c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63cc6d8d3)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x1378be)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0xda19416825)) (.fork (leaf 0x1d22a453889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x102dfe3fa)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xced96242)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x1376674cc)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x79072)) (.fork (leaf 0x1c22844e891) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12d8aa)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xbfd782ee)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12964b276)) (leaf 0x1d239c71867)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2c45788f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x10e615428)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xdcdb224a)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x142e7e284)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(prev h 38 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023f478881)) (.fork (leaf 0x17e2844f88f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xee5d53a8)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb6d66234)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x121e3c272)) (leaf 0x1ea3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xba16c2684b)) (.fork (leaf 0x1762bc5588b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10960b414)) (leaf 0x1be35c4b857))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xd5da4346)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x141852)) (leaf 0x1f63d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12f82e)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc758723e)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13165b27a)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1622bc568ab)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x113e2043e)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0xe2dbe24e)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x148689510)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 17 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 4 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xeadce252)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb2d5e2ba)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11de34270)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xea1cc1a833)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xd259d338)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x13a66d280)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x12620c09803)) (.fork (leaf 0x15629c51883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xfadee25c)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc357f2fc)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x12d653278)) (leaf 0x1de39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2bd))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11161b268)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0xdfdb824c)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x145e84286)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 4 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x85)) (.fork (leaf 0x14227c4e899) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf25dd256)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xbbd702de)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x125643484)) (leaf 0x1ea39452865)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10c611266)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xd9dac248)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x1428d4)) (leaf 0x1f63cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf83ee)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xcad8e240)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x1346614c0)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ba354668c5)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1368bc)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x128820)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x14be9051e)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 37 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(prev h 44 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1298a2)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb0d5a2b2)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11be3026e)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722c454889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x103e003fe)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xd0d9a244)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x1386694d0)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x640a813024043084)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf8dea25a)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11e80c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x13c8c8)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x110619268)) (leaf 0x1be36c6985b))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0x12681c)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x144e82286)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(prev h 38 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 4 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023c470881)) (.fork (leaf 0x13e25c4781f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xf05d9256)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xb8d6a236)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13a844)) (leaf 0x1ea3b4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xba16c2a853)) (.fork (leaf 0x1da2c4568a5) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10a60d418)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xd7da8248)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x13de744e6)) (leaf 0x1f63cc718d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfedf63ea)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x120810)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x13365f4bc)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x114e22442)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xe615c29843) (leaf 0xe3dc024e)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x149e8c288)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(prev h 40 4 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(prev h 37 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 7 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xecdd2254)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb4d62234)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x11fe38270)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x20230440841)) (.fork (leaf 0x1762b4558a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe619431843) (leaf 0x107607262)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xd45a1246)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x16224447889) (leaf 0x13b66f280)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfbdf03de)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11f80e)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x19224444809) (leaf 0x12f65727a)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da394568a5)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13583a)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe0dba24c)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x144858)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x5702e)) (.fork (leaf 0x1822844e899) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf45e1258)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13b846)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023c440871)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10d613424)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x141e7c284)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x101dfc260)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x121892)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x13666527e)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de39c678c7)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x117e2826c)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe65c5388)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20343cc87ef103d3a1e42387cf0fd23a0a742c64f11fe194a741c8470f8a241c3e04e818e3a1c7c6e34e7f8cba195c6e54e7d81d2210273dc7f1108d39e61c1865d0c5939de14983189ceb0a8c19c830c9ce71bdc38088529cdf1ac47374e7183e607d46e24e6f8d6a372a736c1b71b8939ae23c871f08b139a604c809b1b91399e19d830c9ccb07c40f78dc49cc707840ee8dc49cc307940f18dc49cbf332c66d4e159c2a2cb272ece151655396e70a8b289cb338545934e579c2a2c926f6cded148939566f68a429ca737b45204e519bda28fa727cded147937ae6f58a369c9b37ac51a4e4b9bd628ca724cdeb1461391e6f58a2e9bd337a450c4e459bd2285a721cde9142939066f48a129c7f37a45084e3d9c1a282271dcdf7136938e66fb89b29c6f37dc4d84e359bee26ba719ce03132537f66fe89829c6337f44c04dff9bfe25d26f9cdff12e5381e4b28e071be6255a717ce0712a538b63f885f70eb938ae0268e2985160232713c1b305c13896339867b05060972711c83f09c2233c26f4e2183d6371270fc47309bd387627184650979386e42185e10ede1d0270cc5e10ede182a70bcb3f0bf22d0270acb211ba62c8a679c08d19e6024a709c039006538460eb8245034608f26f7c98b008226326f4ca0d1ba2283a6f5ca2b08fe28b26fcca1b111228726faca471be3035c071883d093a20fa6f6ca391bb228ea6fdc40500e62102705c9f913ee22044e74e0f8106278a706ce0d13e6278c7008e0d1c0a37dc4f98e0f134a26d44e38e0d1bee380c4f98e0f13ea276c4ee89cf138626cc70589a29c0326e443f89ba9c1f278c4cd8873133938367068e0f1bee26dc70289a91c0226646fe89891bf637b46f88df51bf237ac6f48cd919ae24626f4cde9124d37ae6f589349bf337e449f4df59bea25326f8cdf112b937b66f6896c9bf737ec4bd4e0f9bee38147018dfd1bfe272c4e689b9137626d44d289a7133626544c189751c1e37cc6f7895512ae25444a28d2f1285383e4b2808512bd38366fb8e051c06277c4f089cf1c12271c4da89a71c17264c4c5886b131938264e789b910f626ea703ce07128237344a14e079bde25126fbc9ab1bae26b2702ce031c02265a701ce031c0a37dc6f98def12ce25a44b0895512ae25444a28d2d128538166ff89769c0737f44c24e019c0237fc6fd89789c0337f44c34dff92de37544b84dfd92fa373c4bf4dfb9bda37dc4b54ded9be237b44ad4df19bea37c44a54df59bf237d449e4df99bf237ec66b8cd5122d37ee6f489249bf337ac4994df79bda37cc4ac4ded9be237b44a44df19bea37c449d4df59bea37dc66a8cd3122937de6f489229beb37ac4984df39bda37bc4a34ded9be237b449c4df19be237cc6698cd1122537ce6f489209be337ac4974def9bda24dc6f78df1199e33344874df19bd224726f7cdeb125537b66f68def19a2333c4884def9bd2247a6f6c92d1bd720e44944de9906a246a6f3c009118a002a6f2c0091186002a6f1c0091182002a6f0c009117e002a6efc009116e002a6eec009113e002a6edc00510c6001a6ecc00510c2001a6ebc00510be001a6eac00510ba001a6e9c00110b6000a6e8c00110b2000a6e7c00110ae000a6e6c00110aa000a6e5c83b106e213a6e4c839106a21326e3c8371076212a6e2c835107221226e1c00b106600226e0c00b106200226dfc00b105e00226dec00b105a00226ddc00b105600226dcc00b105200226dbc00b104e00226dac00b104a00226d9c00b104600226d8c00b104200226d7c81d001536b640d800a9b57205c0054da99006002a6d3c801001536963d0800a9b471c340054da18c12001a6cfc607000d367630280069b37180c0034d998c02001a6cbc5ff000d36562fe80069b2717ec0034d918b9e000a6c7c5cd000536362e580029b1717240014d898b8e000a6c3c5c5000536162e180029b0717040054d818926001a6bfc491000d35f624780069af712340034d798916001a6bbc489000d35d624380069ae712140034d718906001a6b7c481000d35b622b80029ad711540014d6988a6000a6b3c3f1000d35961f780069ac70fb40034d6187d6001a6afc3e9000d35761f380069ab70f940034d5987c6001a6abc3b9000535561db80029aa70ed40014d518766000a6a7c3b1000535361d780029a970eac0034d498752001a6a3c3a7000d35161d280069a870e8c0034d418742001a69fc39f000d34f61ce80069a770e6c0034d3986e6000a69bc371000534d61b780029a670db40014d3186d6000a697c369000534b61b380029a57001c1b280049a53001c1b180049a4f001c1b080049a4b001c1af80049a47001c1ae80049a43001c1ad80049a3f000c1ac80009a3b000c1ab80009a37000c1aa80009a33000c1a980009a2f000c1a880009a2b000c1a780009a2700241a6800a9a2300241a5800a9a1f063c0004d0d831a0002685c18b000134260c480009a0f03240024d05818e0012681c0b100013406057800099ff02b40004cfd80ae001267dc055000933e6029800499ef01440024cf580620002679c02f000933c60028021000d33be002801f000d33b6002801d000d33ae002801b000d33a60028019000d339e00080170005339600080150005338e00080130005338600080110005337e000800f00053376000800d0005) (ReplayFast.packedGroup 6 0x380e09481271b893c8679088469c1b20fc23e8f909c73210c14b82e9056938ee6e683749d4f02fc753883c9bd311d42a685409bd719d43388dc69bdb024443880969bf3091c12188509ffb3ff46fc8ded1bd639145148de91c7638e47068e031c0a37dc50489f7141626e47048e0f137627e4209898c9c1f264c4d38e0f137227dc040899a9c1f26d44d189b31392276c70789ee9c7338e44e18e3d1c16275a71dce3d1c1638ec4ed89f11c1a282a6fccff314a13ff65328a631ffa294c6fc8a549ffb39145128e4d1caa37fe7f98a4e9c8b39146ff8dfd13e23ff471d89dc9bff281c6fe89eb13c628144fc888313ed37f67fe89d913ae38247ffce37137d3ff671b8e39138938de71b8ffd1ffe37f46ff8ffb1c0d3ffe6f789909ffb3fbc4d04ffb92be3eb44b04ddd9626377458a4ff9969a376c5a74ff796b6184c5ae4ff598260a3c6084fbd9f7a210c638878d18dd3ef66378f9318e13bde77b8c9b1f7a326277bcef7108538ce65d8de5197937d66618de7198938ee71c89c91c763fbc70289a49c7338e46fa8def1c6537d67f789a29fe73fcc6fa88410946291a7f9c83d148e036c4224ff188fa16bc2a24fef9336013c4ce4fed93ee27e422484431b953fae23e85af1d553fa601d80329fcf075c0cb82249fcb0de420c4fe3870a1b9c7774fe19bae37227efc29903360afa7eec6e7070a18543144fdb834e06fc0c84fd986fe12fa7ebc47309b93f562ef86309fa7153c2a68e7e9fa3374c0da819903213f3e1e4853a9f9b0fcc1fa8dc69f97210c3a088fb0e853f2608380ee99f3211c3de89050f8938860f38e2099ef373c67b8035006533de67b8cf90271389e42282fd1c4d3f1e1918fc59f7a210a7e1c313108d3f0606a883c9f7f12e441e4df19be2128c4204fbd8fb60c9c4234fbb8872372a7dcc10b021a37127dbc59b02de20f27dac2e505de21427d9c0d310893ec607488409f5f04340194fad873200b441f4fab90860bac14c82b49f530b441698dc89f4f0abc1568dc49f4b0c7c14b83189f471cf44214fa182a237227cfc445088e214a7cec7710eda1dac3b78dcb087e3e6e22088529f3331543b98c569f2f1b143638dca9f2b04e4434813c9f270bb44224f9189ae20fa7c7c6f90e06214a778c33b1de13e36225844d10a53e2e1e284189f1313fc27d88529f0f13f428188529d531a247544f858a32145c7c1c6151b8d3e0679287669eef21042cb8f769eff39fc6e585d30c5d3df642085b10a36160a7bdc5970afd3de636086bd1b953dde420849907ee16d476f4f758bae17644218f73865a08727b8c55f10a53dbe2f68f0f1edb1dd43bd88529ed739fc3154f6995022a5a7b3cac902a62b2a7b2c3d30a853d8e23d8f509ec3210424c85869ebf17dc3ce8ec09e470a4c7914f5d9b0e36343144f5b8b7a0f5c2908ee29eb317d46e34f57877a3ac27aacd651ac6105a7a9c7f308ea14f42a283d71b023d463f98e811ad31d8447f87649e1b3c3441e4d6d9ada35a27a7c83d1ade3c342a24f4d88c211627a0c6651e813d2e6418de119093d26407881e9e8f0a5c18b4f4597be092c5f04f4398aa315c3c087831b953d0621d870e9e7f07641894f3d90de024279dc7c111ea1f1a79cc261115e0972765c47d1d953cde5da8bc69e6b30746ef8c1e9e5732947954f3383d20972798c2a306193cbe45883149d7b0a5c1874ed18c56195c7688ebc9e5b3c7c6e54eeb9dd632ba795ceeb19593ca63b6876b10a53c9e24b84791d293c963f787e910a53c8e18f83169e430c5c44b830c9e3f36746cf86269e3b165c1fb841a9e37364c6ca86269e2706847894f198fe611d43ae4f178c8218e43154f15901e1fbc2dd881e9e27179c4214d77907a12e46bb84b69e133c2441e4f118bda3674787c75f121a1d8a786cd7d1af212d26b7cd6f10793c2e1f983ba9e1335fc6bd84b49e0f0c9408783129e0b143422c4f03864a0c4a770c7fb1dc13c0611088a304453bfe6e58e7f0c1a174c3164efd893216ac27284de9df7139427488529df3315416a8c569def32641978c9a9deb195446786529de718d431e862a9de3043c18c4eef8c52240c3134eed8d7e214a775cca91bc632aa774c47d0eb935be6b78d7109693b9e29285231b8d3b9674087bc9dc71fcc770c47d0a793b4e3428ed29dbf160447a85869dbb196c3c3862a9db7148428f8dc69db322cc12f4ed787fa106275dc6e71d753b566ab8dc69ad335a425b4ed38d06371a768cd651af2372a767c4d711ce1362766c6590cb6214a765c7f30f3a14f4290851f1d02371c2f9875c9d93106446c84169d8f20f4762845f08ca371c6e586150ba618a2762c83d096e239c25a4ec38572228c15d4ec18c9a240c3254ebf8b2e3a7a75ec83d096a18ac6be8e7e9d771bd40ea82649d7317943eb873c9d6f237c2308dc71d6b18342eb86289d673a047164eb18d1214841fe83ba9d5f12b42598e229d5b36346e34eab8a361fcc29e4ea98d0e371a753c0c108da210a74bc51b1d2d3a9614b829d1c5a211a751c311108d3a8630685d50c513a7e373840308313a7613588509d37372c73f85eb0ca53a6642182b5057a341c1688dc89cdb06ec7364e978fea14f274acdd10a26117c22c4e9389ea13ec7374e91907e11e426b4e8f849209146e44e8d892e39aa745c8070faa1e4440c4e899bce)) (q (ReplayFast.packedGroup 6 0x38442080d101ce401c41e4ddf8dda377c7a0501389da04148094f05894a1c546e8847908c63c127b1cd1b1a2e3d8a7abcdcf079e3d5a71bc81508a139167228e369fdf39144f38fef1f7a27fa727ce451c9e38cc4f44f4b9e963bda866cf4b21993fd67fa90cca1f7314c63150f998a2318a87bcc5318c143d66288c60a1e730cc62250f19866310a877cc011be543b65ed8bf0a1d72f745f750e997b62fba873cbb5179143965c68ba2a1c72e3c5d150e1971e2e9286fce4116f138565788e14a1bb2bcc70a50db958e2b6a86ccac515b5435e5638adca1ab2a7c5584ffd9ffa2a3a869cffd151938de4f38e4e9c8b391471b89c09c8b26f44ea4e5f9966397a721ccb11cbd39366598cb69cab32c465b50d1a1a229da6ffd0d114e93ff68688ffd14f139467288a5ca1a343446ff8e551c9a390c7228a26a1a3394453050cf9ca2297a72fccb51cbd3bae6538eea9def325c77b50cd992a3bda812cc932049432e64890249e9731b47a54ff598d63d2a7fdcc691ff538be6338e2e9be7303c6f94e31981a38c279acc0b1e6a3fd460b4f359e6a308a864cbe3218f2f34862cbb921872eac860cb9520232dfc70bcff716d5390659e8e409c932cec7244e4b9672392a7fccb351ca53fde72b8ff71ff22ccc70b8b429ff33fe45a84ff79fee2d7a70acb031c2939765808e5c9cb72bfc72d4ddd95f6396272bd0bf1cae377457c9011161137766ee8b16a17f2b8c85ecacd21772adc85ccaa3216f2a5485aca7f1c7f29ac723cff314ad393e4fe8fee9fe73ef47f98e4f1c8e287c4fd8e3e9fe73fcc5244fbd93ca38ce4de89d09c6b254471a4df5929e38d272fce5f1bea38cc6604df59bea332272fce5f1f7a38cc65f4fbd9bea331a7a5cf4b19023ef463b4f4b9e96322a7fdcffb18fe3ef463a4ffb9e963222717ce2f18fa3ef46394e2f9e96321a6f9cdf31fea306a6f9cf35184d38c67188ff5183138c679a8c249bdf37bc7fa8c149bdf3cd46104e419c8237bc70b8b4a9bdf3fe45ac4e419fee2d9a724ce491c82385c5a44e419ff22d5a724cff716c9392e7258e491c2e2d1a724cff916a9392e7fb8b629ca7394c7258e171689392e7fc8b529ca73fdc5b04e159c2a394c8088b109ca7377458f4e5d9cba394c8088b0e9ca7377458e4e5b9cb6394c8088b0c9ca7377458d4e599cb2394c8088b0a9ca7377458c4e519ca2394c7218a231c9539467f98a4c9fdf3fbc7288e491c8228827f7cff3149538d671a8fef1bde38c46f98e2f1ff542ce14e8717108542c663c879f18f53b4638d84630a26419a6b2cd651da13ebe6e780471f5d42be6e986190be61742856cdcf07820eea7ebc83f09c63f5a855cdcf006e00ca854c2890d92098a7edcdd31fb53f6641e84e71fb14026420881320113d1e423831f1e8d3f2641e80231f913d366e88f4ca14f373c02580329f3b373c7d74f9f8ed61db47cf8f9c9e93377c361870e9bcf379c7a44f8b87f63e2a785cdcf1e153a961488ea49d63373c7584f159bce3c5270ece1d107938666ed8e189cd737447354e8d9ba23a3273ace75108d429611d88a504793fa60348dcf0092076c0898fe8a14708fc4388238a143106c4698420a13f210444881629adb35b441e4f3d9e7a0252761cec310853c9e38f8f269dfb3bf441f4edf9dbe210284ecdd700b1426e26d883ea1330c544235097861a211a84ac317108d424e26e883ea123137c41f508f897e20f2846cdd30ba1422e6f087a2a1131cfc4214de39bc62012843cddb0c1542166f28346a107160c42050818afe2102744c7031d1141fe6e98190a0fb013c41d83dea0f737541d650799bbe1c3a83bc2b5108541d66ec8494a0e7373c0195071857a210a837c2b9108541b615b8842a0d70aec421506981f220fa833cdd108b141961708844a0c71d0442150618e86210a82fc4bb1079417625a883ca0b712f441e5059896e20f282bc745108541566f28818a0a71f0442350518f8a211a827cde7103d41363de8846a097161442050498e76210a823c7c7108d41163e18846a0871efc4235041861e211a81fc163108140f66e783ba9c03161c4204dfd8b0221027ffc57d1081408e6f383489c87390c8118a011c1627dc4fc8a03087a278c4f389d31ffe26e46fd89baa047408c6fe89e31c02408c81e8fff13aa26f471a8fef1bde38c46f98ffb1c5e253c43289509c03273c4e98e011ffd40f64dc806113753de65ef8f7917c140ee420857f11d6160a81cc1bf038a371281bc8470fe6146c67c503580de01ac6e2503381be20fa78ec3851e3940c6409825ca05f05fc816c027011940ae53d84eb14f93ae675c8842a0530a6c6e250279b9a18441ca83749c3f20fc2718e1e9ff73fec4b14dfd9bfa27aa77bcef7193d409677b8c9ca04737f44f64def9bde263a7f7cfef133d408606980d91c41407e26c883ea03b01d40899018a0372e440e98b92a033373c0f08fe8a02f2b242a98acaa02b2b242ac8acaa02713cc0838dcb1bb63722808cb071c0a2c12807cad715922274565500d9722197c5c9500b84ba21e41335009881a15f2803c5910afd40160ea826f04493f5673f8fd51b95400e3ea87cf10a540060ea82629c0f098c453825c9c7b210c0cf832d0569383e35986af10a53826421819f063e0ad26fbc0d51081381670281870b7220fa702c17d1081) (ReplayFast.packedGroup 6 0x3a3c780526581ca2112931c3970f3a192a930cac902b22b2a92fc03f065a086a92ec8470a361fd4826500184e6400292dc7f308fa151292cc2731e01495e4fc843d13ed47de5db8f4523ed495689087111ad1494e420851b10823df42d888e90af949467cc8c5ca49f20f41bc924d8b424162925ce351bea391c7b48e3f205629a2924c61b248f1bfc36e5245a0362e14921cb6916e1490653d91f309fa20f291bceeb21963cac91b523f8a7e23b429e4e0b8b6214647054ffd8c1a18446e3509f80ce059c84f5235837209d476cced904c137fe14786ff1e71434e6fa90d31bfe299c91e92351ff937fe6ff8ffca47b47cc529523b908a30a48598c2a9beb286c7538a1c9c6b38d41c38df4a473301c37a8c04a46f32e472f52359ca24342919c40b072244da918d02b14a948be42383371e4548b62e985e9211936666cc87649a5f09cc1344d4f9a9e34bc6e3518388720e048c1922b91a2106a785c3d71e153b262d083851d9148a62fb8768a44f038442052258f1a4882911c83d0f1611ac76252219f26210a6cdc62b1b3618a290fc1a920fd3b3e767883e9ae735cc80f4d999b321d7290ec33306360c6290dc0d51089486613f900aa42f0e3c0bd883ea35339fc8d48dcaa42b20fc27184711c4546fe73f91bea42739fc6e585e10c6148463889052a41f1fcc8ae51bda37a18c2906c3dd0a91482e19c8318a41320f427184651c3a232c847520785c62142902c0e11081480e2718dcaa403313c87d91a123ff317462f8ef9188e312a8fecc4b18b147ee53d810114f947e6564855d159547de5df8fef97a62fa27b2ce7f1fa63d92705c3d70a7939167228e0b1fdd47d653d84f914f947ce53d80fb14f947c65ef824f17c147be41f84730eca35fc84851ed809a02328f5ce551c85470641f8e0d08fa47028f4ca7b09e629f28f3caa11551479641f8471212235f42a351e3907e11c42a28d7d212147866ae8dcaa3bf02f409b51dd86420c628edcac90ac22b2a7cbcbdf1f2e2f828ecc0bd20d5475e2a18d730a7947562ea908ca3a7070c0de8dc4a3a304440898dc4a39f193c47e8650a39b117c6e351cb9ae6360478751c994f613b453e51c7804a41a28e2cb2f1e262cc28cfc2cf233d470e22d9066a38334fc84851b78a9646da8dfcdcb1faa177c8dec8cb0c5d45762a6915ca377419c6e351b99be220f28dbc55110a546d65eb8beaa367038442051b185fa41928d7c1ab20fd46b673f8dcb235717ac32a51a98bc218b26a2d0591a8a416a8d3cc3f234b313462e51a384a237228d0cff51ff63bac8658e551e56390a8cfc2cd10a146762a78dcaa337098c454825ea333125c24d8dc6a32f2aa455e5119a23221128cac62b11ee18b28c9c3971ebd46462a783d50a85463e1c0862b22da352c468841ea31b0f0c81e518b9082223481f518986ee38ea8c3c4710a9a15128c2cd811aea15128c1c3810872107a8c0c0d5108945fe423811522fb0c94820517b81c221128bcc3850f1618a28bbc3d9207945d63788385079a168420c517381c221128b8c47d07ba1fec29e516f8b2e456a7e2c3311f8945b66a58d47083544c64219121226145ae42182f3107a11ac3c79060a2d316447b0516780c601946e251658bba42ba8b1c84320c244846a191619a9241728afc1250246440a8aec4750a89456e24c8588a2b306741228224a2af03a40758e20a2ab42cc8a05153908e0cec79050ff9cfe156c87f5151895203547ff514f908e0cec783514d9ffe23a4841514b82360464881514987a610dc21a5147907e1e74706514586f638ea7dbcfb702ca420a8a1c4a7094a371a8a0d119095220fa89fc0d31b8944f67cf912106fe428289dc28300be09a289cc4a1093e371a89bc37d1c753e760f580631f39441e81a9106a26b127c7a651339b9639fc2f68654a263210c82b90610bc211a46e5512f8e261c546e3512d8bae4232895c0e101a220f42c88df11c0144a61749118a24f0f4c2a791258a8e23942a1511b8e26446a891c33b068a4132890c76f0ee2372a88fc0e101a220f46f88f7aa23b175c857511b8bb642ba88cc89320c940a614c9028a22f065c83f5115835a41fa791cf23108d444e423832502363f0a783cf07108d444609281231b89443e0cd907ea21b0aac1548dc4a21700fc10e510980e2441e1418268a20b0c7c18c4f9d809600dc7ce5103838e07246e251018e321c6c6e350ff9d9a155473f50fd8e3217c48464d8b9b12363c3ae4d919b22362c3ae4ef79e8a2faa745c841093216448254e2785d221141488e269bcb1b946f285a31d1538ce61c8c489bdf30b46048dee9f7b2f945fa50b797762f5285fcbbb179d39665cb8bac9caf2db45c04ff996da2e1a6eecddd1ff1394e5678ae4a17b2b3c5754e17a16a2ae2808caa5157143065528abe9c7f38fc54b4ff39fe629ca861ca5914e543167f98a6ca193296453650c7a18e43245fb50c79fee431c5f34ff79fee43145e84ff79fee430c5de4ff79fee43045d74ff79fee40445cc4ff79fee385c5c14ff79fee42f47298e57166d3fde7fb8b6ea17b42f472c90bf15f942f685d90bd15cd42ee85c90bb15a142e685a90b9157542d685a90b7154d42d671f90b515313d066e985f30caa18742e84e3f9c8e38fc5414e479fe6391c5374e139b9e338c7308e129fe7393c7f98a5aa00f))) (q (q (ReplayFast.packedGroup 6 0x4dbe147807104b94db61418cf2a6d72f0c62e8bd7189a2fac99a92d69c83075413f8e40a6d32954861883d150a2a1c8f98a67219139060d88e40a6cf1ff419b875ca6cb1fcc285915d233a15126fac83f072e37d2776c6b91dd94d8e41e84e308ce416a720c26f04cd431e2eb91789beb20fc2de8e0c9c6b04f4436813ea1af211c1909098a1b7436c86b8ac915962b0444e8ab49c971b8433986dc9ac3106c6b08418a50733846738e21034e09fc11a4f939f26210a6f9cdf3250543c66f990f09cb7396c72550f3a1a22a2a941d28321e547169418c409e6b3cd45f28bfaa47748ec8e28e351bea431a724ce49238a39045bd53619c922dda942ce4916e93cd679a92849c632ffc718535f82de169c41e532f9a464cba945cd1d25154d7681c8dc520524b9a885c32d22154a960bd92a4a58303a49604def908216d46f75233893648ca8eac60d23a94d6e06a8844a42348444234d0d9a1a3424100823ea2cb1c4c8b2535981a221128b5c2e922d53dd62ea8f74a6af45a44205141a282211287ec68321f94476389911ca6ab0a540d6910ea25321140dc9128a6a71e7c1704e1399ba384a90fc1bf243d4aae34392aaa04f0df481352b385b64aca9a8c29903ae066c7ed5069a0d220fa9a7c509077e0f3c81e50a7823e01d40f590a69fa30a540f381ad1fa145368a68840a69b143422f849f20cd446e338911a9c4f389c4224fc79f8e1e9c7e15241a48229f2861d0cf21854d2e0eb8240a647142499153498fe2411a9a3c07104c54d163ee9044a6871fd48225341854a0a9c6e2533f908e3e9c820533d870218ba99dcfa720fd4ce620193378b5e146c8b7521f854a487a99acbfd1c614cce1cb8f90a65f4cbc4215331870a18a2997d12108d24222996c46320cd4cae3b785ef0ec14ca66cc8dcaa127139c8495327805202527c9d06d20e23a9c7c99058a64b0a7c1508dc4a6470f1c9765321850a09a298fc06900da371298ec09310ce025291cd23921e14c6e7238e3f1ed247cc533531997d24c5e9428bf91e694c562cb9308a62729ec0818a7ca6231074463841ea407139c901530f8a32145c6e3530d9afe372a985c9f9014a27da928d2511ff54c266fe88f121014c1e5c888ab17253ef67de923aa60b210424c85af20953e0e30b8f82a133211c82088b521314c0e38283970c9d4c06070883ea3571bfc8d552ff90823ffc46d904aa5fb150c4708540a5f714241ed918ca5f305e404952f787fa0f0c28492eca5eb2ad480b8abd15a5493641e83852499469e7fd9283234d3e860a78fa0a5e7077c978c32506314bbe33e86811b8d4bb634083db2079481e1739206a01f2b648078ab515794bae0ec833b1f494ba638891210ec94b9e0d381d7221d4b962d092dca5c70a9488a52e1872a126c71dc3791c754b7e8fc91db1b95409e24d9026a5bb1b9c1c2841aa5b701a496cc04920e54ace16c8dc90f024aca96bd283187d4b562ca878920a94b3e01f92cea5a7228411052d1811a21dc04752cf8dd21b8411052cd9082104495d52cb8bf2428a7bdc84122723dea95dcd191a2a4aec42052c98b6214f282bd05710854b1e2fc81af258b1d9c4718760a587013411d52c19082037c069883f107a165c81d52bf90861f5c3889056a57b164c1e68418a577164489c9080a0af422446f9056a573146c3f987c8a56f37541268dc8a56b013c0268feaa5370a2c94d52b39baa372a94dd29b046a4ac60278feaa55f17d484652ad8fb21f22955c719254d4aa6059816b026d4a9e30a912ca54b2104702851b22993b563ce8e2c9d173a2c4204ebf870a3afa6c6c7110fe21f22951c71125453a2e2d78e8a9a7334e46c68ed4a5471fc476987c8a5431fcc826529f8dea0754133529d94f629f408281071b914a6e1459299809a08d27ddc4371f75341609b8d0502754a5e04e809f10a13af6423831f1d79444e42182e91c793b9642387f31dc94a564239295055e444c7d35295908e0c9484c909502323982889ce612225482e190920aa52710242508393226d497e01f925f065a22b410e529183b24a3e192821ca51b01c46fd8e00a517440489652898dda1bcc42952019e263ff484650b19082100c409903aa34346848589200a343210c8588c4f21f649448d04def87ee3802877d0b1234148e691c90eea47748ec91c8dee9c5f42c47174f35a4723cd2867cdf5219d37768e28ddc9c97471472550bb9bea38d485d8aea9c93471472450dfa38a437a728cdf51ca13fce71a8df51fe543466fa90d09c2f37d471a8e16a17337d471a90b89fef38d48e28df51fed431671a8df521894a1e71a8df521762b9271fcdf51c6a38fa723cdf51c6a391a727cdf51c6a393a722cdf51c6a391285acdf51c6a42d455f50d5a1a643527fad0b11fe93d2e8588f4aa19b42c48664ffba1623fea879d23b21e543c691d90f09c6348e47184df3a472300c6f95285a47630ba941d23b18614a061fd83ff1b8d49fe3799054a4fb0cfc17d82870306408a93dc1ad046949e60cf826f03aa087293bcdf1107a0354422527581d203ac6e25269907a3f641bf84e724d149ce13f825ca4e3372c89085ed0ec534d628b8519107e16bc23e8d8b1b8e450c69a8e0ca3ab17cc8ea526f8cee19e46e352118fe61f5c908526d80be024a935c83d211e49a646f8fbea0d3224c834526783aa) (ReplayFast.packedGroup 6 0x50ec421549184ee421272cce571cb1523e28385091b8d52362db904ea917118494054899082146c98254878bda1932785cedb1e15504ea099202a90b07a413a913aa907147ca40c47720cd5066a0c8842a8ff3f646e5547d80e250da733c1e91ccd51ee42093e527a151ce28c9472a8f311cc3c193dea8ef20f4273837f1f7d51d63c09086a8df2394a374d439a861072a39c3db26e151c69af81651c01510e2019442a3d73d2c81291eaa3c3478c7f88d9923c214f2a37cd251a5251927cbcf8f0db94ade5ef8be123e24adc7cb546d878a3c2aa35c5db0be64232a34c4ed09e6372aa33cac9284a2b2aa32d1210ece35a42f684751b95518e0f48f20a8c311d46b4517d908e077c8be545f850647b2a2ecdd71b9535ce6be8d72a4e707b43399272a89f513c6e5545b9a7a105aa2cc7790efe214a7fbc40106f6106274ec2711d394dbe37f936ea4771424785531b8f02372a87dc54f0a9a46dc3318dcaa3d73bac79591eaa80339947ed53a5988e312c9d250cba1963caaa11d423280150aea1590faa7e7508c9f9931aa7074e0c9f99423247538569c1942b1c294686a1591a0a497508c9f9924aa1df50ac8774e59a706396285dd3f3284642ea873d38321cd3cde9c18f369fe74fcc7f94e17a7e6508c70b50b9a7e6508c85c50d1a706508c9f990d11fed43169f990c4a50f4fcca1192869c7f4fcca118e3e9c8f4fcc7234e45a7e639127b4d4231ed142d6a1193f321694356a1190d4a1a7508c8698a9f15653baea158eea9e5750ac7955457a7062ec2a2ad4231539514ea118a9aa8a34e0c5d9544f8bda44cc4668650a89b211c18d83332129512e94092faa89317dc3b35447908e425444d9040a88b106474f8dfb04b9510e142825ca883097c43e8266a87f0a14038825ca33b15348ce543d9bf601c4841543b817a0c8483b5439a06a0972a1bc2831e6548dea1590cd246d50d67b38ab4a8672b545509010a17b42f472d53ad816e4eb2a18c2b1056608729a2c8470ce64d12a17c0bd275950b619b851b108d4c1e9838b7ca85732843fe8ca2a01f2b0c8075429883a232421054279bf60a1479c542582b2055c6e450d7822a435aa11ca91283a2a4aa10c84505e64462a0fc847063e077c820541d822e147442053e9908e07a419d93e8a837211c0ef8ebca4af211c92b90d6a7d3211c9f49096a83341c4445906ea82f02a4047541586764772a09c4c309923662a08d2d71899503e30c861b1b8d5036747821ea81721040bc931f207d38e6421819f1c7144fe06c913e9ca7394c6ee54099086067c18f9070a5c3100430d92e0a80f42fc7de540590861dbc82b5403847a21d411f4d959b2a367c9625401a7e640ac41e929d26164c6a9ffc84102f201c48c54da1852e0c848ec4d979b2e3684962525f84f2497a9fec28500be09829fdc845052e44a29fccdc725de42329fbc1f704b94fd637386f504cd393e72793f3937237ec4dd4d939b2636749624f3f86763cfa9f8d28517114fbe18f82971d7a226c84a51d990860bac8ec53ed84e64fae02f82629e0f0cec0ec8f06a3bb0a5c0f491dca7d322e47e153e7840608fa9f2c50d0a1e371a9f1c29721ad495e08a851d1081393e7278e4524ae278a9f0c37b0c2e1b9c31752338c2e48ca9efc76312021d929eec0df01ca39c29edc0d901a639c28b8c5bd22e14f6606a8840a4bf067c92f4eb1809e3ac29eac39527a94f5e4218dc9033a3a6294cc34325314f562009144a7a7092402290a4a7a321042c9903aa79f2104288903aa79b396c5698ae8a797075c6e253c98aaa41d29e3c235115a08da9b5d1f7262d397605a90769cb7434472d523ba1a248ea70ad0d121b62b0c70a8ad721be2bb48728e5d1e6e4a148748b8924722e7c87a8bb326d643ba6eed0d11bb94f168688e5ca1bb434486e53c3a1a23852679c28303aa01348528cf31d1d4f060eb93bf834641fa87dcc47238a31348d090fb187643bc61b8f9918b94be602692f89da311dc7684f858c2e3e129dec26f03aa09a29ddc38510794ee6378838508314ede42387dd0cda414a9dac847102619fc82653b3823607c402490aaa763210c05d82d320d5479e56b900f202e479a7eace7f1faa0e0c8ca53af86420cdc0f4811506314eb61968136a16742cc4225093907e0e3c84953ab8ffe0ce43af53a981aa21128f2d1e511ae478a986ca7b0a0229f29cac84509324e548a05049a44a0ba48244d459a8a4c3482d53a78eba24243af51698a0a21042d78e8b11ba45a29d2cc5918b63e6461b8e32a567315462b878325654e8e422888f23614e8684788cb20b5426e1c784e721354e7e6ed8dcaa73b04f409c935f00821062683cd0720e14e6e4098ee71b194e66420851b26e94e5e68b8d1b092e118423b937ea72b0bcc41e4f4d8e363d329c9c81325714e46232854d09c641d29c7c47b20cd4e360f6904ca717038441f5389809a0a0c11a4f4988823d229c3c43f088a3d0a868caf726be2bd2879d0f321a24e1453850d1a1a22a229c2ca7b14fa29a444a8a66a7072ea40f68ba6a56731549598c56a7030ffc8a2537fa20246ea9bed0491f4724247d1537ba4ee12a442053798b5e01c442053779a92372a9bac8410b5e12a47ff51898c2e4622830c8471cc245f28d8c2a323614226421908911f241829b9c4070812371a9b8c3c52079)) (q (ReplayFast.packedGroup 6 0x77c307926d1026453aaa2c33b1e0e204c725828f009a538c883555ba06a4c82aafd553080620fc422879f0b5e557ca93911d08fa54a40f4832522a642cc15682af05be51bcaad83cb078a5512aadd55b2a4e07a4a94847d223a16bc20186e10bca357c14191070d2e557410393d5261e42b4aaa8dc725965564833555baa8a14649b8804f0506556aaacc7270ec5454e41f952703d216bc8f0915322fa17e428c914b20fe0a0caac5545907e11f42d7914327aa47049878dc72a8a372a8a9c83f2286454aaafd553107e16bc2018845107a22eca3188130a364542aaec4a703be11f42d79143261e4dc4027955ba20e538c10395549abf359c6af853f0a8e1ff4a0e8fc2aa531f5ca945559864a07a423e91e1212a42642fc87fd023214f4883804f040e08f2aabc5692141437e55a8aa114ce29544e78e4f2192437c41f4f8d93f23e344fb4ef1864a076477855558ffa55549b350dfa9a2404486f55019e6e5154a8055558bf214f4027823caaa720f4aa88844a5870cec961555181aa2102aa7cfc50fae4262aa6c1151e0555268a195491b8d552e0928e74aa930e542d78e0caa8f14148ce853aaa8b117483354e383f6081c11d51e19e421ff423e93a6a2a720fc79091530ffa16bc706847d23820e54897930f23c1390e23e8d98a8931fc4a244e559caa390aa93c47d2a4d51bea3794e2aa872104288859321615506239875eaa7f2104282953d8b5e3802781c1d91e0554ee2a388d7230d4bd697a94a6aa731bc41bd92bcaa6f45f445e94b6aa6b22f482050df9ca647e493090df13f227dc7f680a91bb6519a6f7c5931bdd54ce72290c8aa632e24a97cb9f28a954b60ef8e3384de5102717c1e91c5d534e0239072a96f077c7815433a86652dc5698f691bb6534a717c337212d52c661e8c4b18be3fec7a58eeb1cbe52c47178c5918b63be461a8e32aa572da47fc55298e224e4aa93c7fb0bee4e9aa92caa115524304a19552397b22faaa90c283009a4c72873d035205d3fe67fc900d299d409662c9024a50f2a8485c8e53286a4a1aa39c3fb28e5437e52a883d1ca64a1c8ed9013a02629ea799c27f1e65392623490749e17347468a8f0aa53f1b9c94f53979a3e147c9cb53c3a786392286ed0dd21bd39369e190de9dd73bac7264e559dd63952a28d45121cd547ea288bc4a8ab51445e150f3a1e651529e2caef2789514e5439452a73719fc9cd4f93a9de3e4a703c40303d2381aa8ec4031c0d535ea6b8840a88737eca2154d9a9b22102a35c71328d5417e82f883ca84f100ca1353efa7de211a783cf07108d4f5630b93d49e7f3cfc4235415821e5052a8dc0d510894ebe14993aea36346c4422532f9a4e4cba900cd1d1a3e4802945cd1925154cb638a932ca4770f0c91d4da19b42210a7a4c6eb1e914ece02d93b2a783064c9e05169a2d22102949c6112525546628b871508f644d29aac1d726a949b63709246a52f4a5c93655178a320f6c2d78ee0aa2b383c2b3877d1bc55166a2c8c56a5930f7496455138cce41e2a88c3212081543e01d8fae9bbb07a4a615287a50e3772a86c59d0b1e3ca2a62d4c518a9542e3bc8c56a47f1fec2d7923eaa1316bc2828588a91b1fdca46550783d24faa72dcad321793e6e62a8c570efe315c7a193870ef23e6a85dd0bb1cb54c9619093252081541618f9098aa0735fc3af51df8642477aa80d0e917ae48e45f59335188e210c61a8f9921dd469687a91a4a88f4c94a2354ff9ed24302a7cd4f9108153f662c91eb9ff638bc8f554fb9ff64092a7cc12127fd48fe23e923e9fdf3fbc7185369a6d2514aa2bcb9d28ad53de0f494b4a9eb16bc97f54f3a02e2b4aa78c1d504de0992981ce7f26053cae4fc80a913ed40967a58e2f1dd640947268f2b1cbd53be4219071110e41b2a76c5df0cae18baa75c8d51bd153a66a48d3d203d3f8662a8c571e860b6c16c8fe0a9cf0a0c96154e582fe0232a71cd2b1a4a34a493854e185b241c29f5c28327d5508e8e28c4c9c0f37ec1418e06a65b141c99654d1939e2954a688f691bb6508a931c5f324c5350e6a184189d470ccc75154cd94aa20f441f8a6923e65332a6fcb85299d50cea198f6715a5531e14194c6a1af435c4235463908e0cdca3154dda06a50daa6dcaed2789536628285932105535e2d7930f25fd49ee19b8dc51cca49eaa6aca8528a5534e8f492dea9a3273c52a883d1ed24fcc8e48feca027404c53e54cf9736515a856c3cf215953368648f68a997046408d8dc4a9932efc5e954c7809208d2a62d4a118ad530e14190351c0d530681a92d8a97f04e4442813aa97b3da455554bb8b6a4ccaa5ccf69202152dea198ad31ed2498494e54b5850601c470354b388ea1e0c6b454b1a04a3caaa57cb73170952b6a338ddb25bd51a653d8a7d253a375ca345433955650caa55cddb1fd948de96b8c8f246d47868f0883ea953396c5558ae928672ad497a8abd2865529e5748e5aa46f313462e8ffb246d52960d3907ea653210c19080bd05ea4c9483b51efa3de4ca2a51c06b00920232877d0f525ae46968d290eea9430b6416d8dc8a93f17e411a549d870218aaa4dc83f0b5e485291ac05f2469417e271846720bd52660f792e2a137426c41f549797822f4c7a28be8a65b11ec9965495808a4c72a00d4011b8946261c49188a9271f943f08852a877) (ReplayFast.packedGroup 6 0xf1498855ab99c6339cad955f3a996418295fc185204541562cc9054ab9f47d49868dcaaba744e4ae94fcb9086119c3b88fcaabe346dc29d5219a8ce394aaf5d5eb24ca037c71055ebabd6211c40788091026070490c8597288657c4142944104ba1bd4035806f2052210cae785e5257d57c6af588470382037c40995e3294a50e290cd5eb108e204c0e09218abd757acaf895f32bd60ab49d995aeabe70ab4157903501ca532caae80411d7d57aeaf886cb0dae237440981c1060637c4ada906501a2037c9ee95eb0b2e57ccad595b304fe3a8c2cb85b12b8645f2751c02b2ab6528c1368e0502ea0614ae18ea31f6956ae9ee95e3294957ce9dc838525ba0f2c6bb8fbf1b364ddaaf5d5eb276656caaf5d3dd2bc65292ae6c6b32b99343ea659510abe30704af181e91e6601ac0378fa7294a56caadad22520c94d3623d934ca49f493c6e355e38382578cada95f12bc6343cada8847102657ac78995b5108e578c687828b2be6203c4048813216624140f695ab24e6099ca1c8dfb0dea0a6c2cb83851ac244f442155f391ea42cc42187d70fe6414aaf8d0b3206d57ae14d95eb287157be42385110fba410aaf6c7f119f157ae0728e20abd3037c6e25373908e40dc38f871d22f64dcc92955e39be2578aaf3c6f1070a3bbaaf1d5b52bc6211c81b851b0e3a1c7c8bd95e18b2e5782af2d44300e2420275cc8430f16118438d8eb8abc756d44238f130606204c932906504fe037c9128e2104ce073c37a83851ddd4d0e423851b26853e560a381411f2957869409080abbf03f46e450558dde4152ae6c6af1cde0e0cae6505590121f4c82a50498b2e0fdc76f4fa39f464122991c40f264557761e68ebeab631034ad855d7a44a4192ad8c5050b6244aaadac1c12b6a0c8414b95b12bae066484c80e52995575eada86f1070a0a5c78995d6ab5f0394ad755dba0ce44d4753906aabb313dc70755d786063bbc9129064ab6b07a4ada55d581860532ae9c46120b1574691e94d4a90b16a482555c998ca3feaadac1c12b6a210cae48d0f055e50e420186e30b2e521481a911b2a3203947d38dcf02364b646e380411fc944f689e9056ab9f44f47cf83cb26215726ada8d0f055e50e485988431e261e2c83195c92b6a0abc68793b301ca3712ae4c5970de20e143138f8b080657146b0916d08c2386c6e555b58382210cada95c91a120c0c83280df039e441aadac3032b6a3c4c37883851ddd57367c48fbeab9714fc4788540ab930a2c015830303a2073483255c7823642aa831c84308ce1dc48314f599eb21ab2ae2cf8322f1570e6f895c1a83a045470055bf97ae536ca9855bd8232046c81c55bb8b224f9484055b981763722adbce81255d56d63c79064a38711bc8e155b3a4ca56baa85d50b18a956c6ad884031026146c88f55b1838256c46878309055e50e2ad8c1c11e260c0c83293dd244a510437a81cf070a3bbaa1cc285287156be06f8dc4ab5b0a5c83255ab8ce607b490c51d58e3a4752821d045121a410aad4c5932b4f100c84055a5908e1c4481b55a395a64f12751c31d1d4556863b388e50ec5567e8a192e8aa634a14a98559d9a4611a4aa3559b82f6528aaccc3810872106aa9cc3ff2a71563e727958eab2f0f742a1556d8c1e1414ab65595973e5142ac9ce53202e4a1aac8d2871c2e405c729558fa1865352ac6c5e50c51562e3889584ab1320fc23e91c11b3314f46cc8544a94b06f4a52554fa39247a4aa7518b908204a4034918aab0f2df48068e58ab0b1fcc41f847d1dc6496c8e08d999aba3662ac1d1db24c2404a87dc66121f556060dc9484aaff440ca3e557d9c0a4de48c5557b8bda1da2abcc3db0d5950ce5508ab528a6465ca19557785064002abac51b20a5413e38087f90b7e413aa7ecc3b189a312c8ff94fcaae70754139828300be098aab8d28127a136663b28d99230a372a86fc9e321bd34d602490a49cbf06e49ca549186525242775ceeb1cbd454e027931ca7273a049c94d8b9082164c201953eaaa720f4aa98843052e0baca1d52cb9cfe4b2aa4cc5af0a0a54ea961c1e92585554e422955301a220f2aa9d553108a526416f82af055a5372aabc10f25e53ebe0358faea3271c248c954999de25262974c395270136262fc85f72711553e73f944ea5870a0c9615499aaa652641399506a933211441f95530f3e20f4a4c847d2a9e362438887f30eca55442d792b91fd6146c404880f24b63e7c6ae92e9070247042bb95569b133624422879f2932362ca3591529b17554441e4d89908a1e7caa99499107a20fcaa7847d0de2362438887f31b1655442d78d3525723fac92d8d5d25d20e04ab891c09b1321143cf9499107e07a48f08d8922a6554441e5571a28615a47c5554f83d220fc3eb954f23c2452c08c85f920fe5372a4cc8452932452c19b92f2aadf071ca609102a9332114aa983372932537408c92f2aadb1c142d891272ad739fc899838d1d0938c65f48e30aad307648bf5553908a554c068883caacf06e4a105565a92e38c2ab1d1f91fd9558602f9320aab34d845c452cb871e1942a9dc4710a9a54eaaaec2af1f4e399496c54019f4e5002aa4d549107d46b673f91ad071e473a8ddd1432375357e6e38ea720cd551646b8546aabf44bc9538dc6aaa7554c20188452abe183c0ef8ef1055a0abc16f95450806)))) (q (q (q (ReplayFast.packedGroup 6 0x4512a17c3850b2e108ab16ce7f1d0953ce7d6839702f202329dec283277958ae137962aab9b573441e55f9abf2210aaedc49f2bb5588668b9620a417043c90555578546555aafbcd172bed38fe71f94f2a9eb53d442050bb8ce642eaafdd5fb1079343e6878846abc357844205325a64a211a965cd23259556cead98844ab3b34acace55b79a3a56daab8d57110815a26307861304b959ae37f966aac0f0a5c4224db59b6a581aaefc11b2bbd58063899600a55f1c4c957559f81c22112ad5d5ab1089569ead38840a4db19ac9365049a0922102ad4d5a910814ba625392e89bdf37bc420568781a22112aa5d54b108d52dea5b8846aa6f54dc423554daa9a211a781cf03108d38be7178846aacf559c422548d8f365232a58d4b129f53cbe4238f2f212d3cee79d88469cd712947355545aa8a15127edc1ef1fb541563c89054a6134c2442051d58cee4752a39c66f28e542a637a90a8a3e347c45ef5349a692211aa96c1b92a5933a66758ce9253933b66788ced25394b069608844a03b1a248c652c18392071c7dc92c0ad0705fcb4152c18392071c960883f203a338caf4512390263aa4891501d84b6440c0259018a5834b0442281c724ea012c80e52c184b2453c420861325821c7438f96870d12567c7545687ad0e2104960871d2d1221140e481c71082204c81d87111086243438f871d1f725054822853126be210cb1688410932409c77395e0ac5b20f4b16942ead131494b4452c1908221140e4825704b2184c96086872c0247542f990af2402210c7ba910b2d0a010475f883ca583210430992c10a4a567c77352c19082211440996872582440c6e794f4ad0b210c175803b017a40a4b4256898c26567c773568788062102b42c6871a32347468f85f32c4e48047ba886d20ed5a0e026936cad0344846e585ef258938f642180bd1c79580e1de96029c7b0bd471e567f908a223c832513190861c443ec9130acfb211414c9128aca3165cb28508b8f2a422ab3dc711269159e63c9908aa087410c42355bb908244e4add5677908e532c8be5675a6be165c81f56739e263bba6efc6b70dfa377a67dc843065a33eab38c8410a2255c267dc843033633eab37c65d20f558ae41e85910dea09ccb328385250258ac315566d84e209ac8cf566b851e017c13151a38c4639fc3108d60aaaf0ce4aab51f197c247c48d1566981a220f2b33c5110fb24142b32c83d08be4932b31c1c1287d598613980390439597e464862cacbb3a9c761565b833641b2b2cc593083610741c083c92241595e01e824904414d0e9a18846acab00e496d5653907a165c24c9268aca320f424c9362ac9f21044098511259a56eab26c847102619fc9a1d34312164972b25d0352031592628887d920a5591e06f8844ac8b2114174829722314cee99d8dc4aaeb211c3f99574ac87204c7205641a36e1414892563f88c23a32732cce719c2399419d8234a4431e3c910563da142108420d80410dea0872b1dce0502f6210428d92feac7303542548840a607183c98152af8bae4abaab1d5912ac6394a919d2331e4e371ab1bc8470a161fcc7415635813e09f404956338f3a4e9a735c5231cd553cea7994a6ac63010401f8ebea55b144495655d5829e5752b17cd61240558b601d913eac57358473f5629818a05fc0a656279d02371c75490ae9cbb210c1758e5d108545460689151107d36363ec8d8cac4b14446e3910108c646ea6c6c67f1b19588e420858b0b52420ab10c479237533ee42180bd1f5553ee6238c3d18964e9462f94fa9fab183c7ea4fdb855a3f6a969d2d3043d479e5548ac323cd549e3ce952699fb33f467d821ea7cf07e49f3561f9bf60972a79ce4f219e29c4a6a8aab216a53cca925299835a4a62a7ad14329e958760688844ac3740d4a875619907a12649045617870a1e2c260556184e65582b0ac84706420a4c820561381a22112b08c83f107a0344422560f8506440c12a8049263942ee0f690bb2882071c81a533d8cba4cf2b06cd5b22494fae0ea93eaa92b0264a4a5459a8b23152a72c04729c9582e859829720a558263788f8aac0f155c87f558796d2561ab02c3cb1d45580e1e8903cac0317cc89655df99ba39848fdc03b20e54a7653d8a7d253a20f4815883f23f6577a950c8470a364a82affc1d5220d4ed642387f12769578e32d87970ca14dce3d287a91ad142f67d4919f004a05d40538090a86b0704a1350bb8ce60a0c13155259c9e433c53894d521923da4a928aa1217242eca1a90bc9b1f0e0c93555eb838257aaac6c78b2b193a8e3788385082d448e7739122abd757ac75188471b1e4dcc95282850056528caf1903721665294ad9526d8c1e49b29b9cea32bd64dcaafec3c52771524617381712921363e75188472bd640dc38f871d250157ee37883852bf617546c755fb87f6165c89c92811ad641626c7cd8f0c5157b64238e812bd9579637a94409d47037c0728e651d465794190941d052e146c82055e5abd657942cb84031be245ec8404d079a0e41daafcc0bb20ee41b416b9206abef3a049c755f588ca551aaf2d5eb1be2165c0f482852bca0972ad3c5972b4d44f6201911e9d47210c75195eb2b4949ce42185e3280952960f394a49f6b043c55a4ea39d46165caf58df122f64c22a94c6732a51570e79b90e89d4737ec2018f32a623) (ReplayFast.packedGroup 6 0x424ab99c83d1a3234543c5837d2d253da6034950ea1930a1403881df04d1544e14180929d2b11dc74a4db39b7e36f46d98dc32512544a978c1d925e13cbe1518f2eae5f0ab4a1c56d5a3a650e2675cceb034a5b529c4cea91dc9427e84f88409a1334249c455978fea565aa66c28303ce09728a4c5bd2291428e11e90a3009e1ff429e5149872e1c148a454a9907e299c815972ca6d3479ca6d562fac5e3efaa5dd4bb107d466e37a919aae6b0bdc17d88509f03210c8338ea71d863ea4a508f509e533ca47c053f98bea4fe2871c83d06f249aa956c7112559438687090e3260e2e22a19c83d286603444224fb595ae3ed45605433a8665cd44f18e4526d252a4a66972f14aa299c8648f6919d247a4b998593080653440b084a92a7d5346b9a89e31c8a4da4a5494cd14ce295486494d1108a5cf414181e91a5d5d1e2fc9696a8675cd44f18e4526d252a4a668a552866299c86494d100be2114b9e9436a8672114068883cae6b20f4b9a883f01a22112b9ac11b02325cd408794332e5e12a42de83f70b265702a19c11515be529ca19879d022a16f4ba3941d20125d2441e543394aa20f40f48283108a402c4e78e4f218650cc864961d14cd5d2642285bd08fa07a479087fd0a7a10bc0688e0cae8f045425488409beb1e746fa4e65851601340d38e64ae8b393c86453a3ab7a4e8aba1c3dd0e1210d287fc593079a1f9cace4f7180fe37b26dac65b0cb236d47b890feae83337c67394caae7f1b9c30791f9a3f2476ca4e573d838e0724a65573b83d24e22b9cc40329b15cde20193d0a93b39fca4e9212ae6b2114b9a80d910795b6e99e865d07025b6ab9ad4cb055a2112b99caa1022a043c5548adf156a2af4a5394ad15a55cc67cf9658ae5f0454420500ba206402ab96ca7129a95caea6d811515bd52a608a810f15be52a2988c6e307fa4c42b94d0b305464b12b93c79f23715c960f6867f2cc54ed638893b4a7d74fac960913aa2b716bc8ad572383d23622b90cd711afe35a2b8fc1c110894df69be8842ae3b05cc94b571b908e4444733571995822b5ab8bcf2b29594e462389390a9bf2df480694dea45f211c0ec922ea8bb4c34a2e57159f4e3bc2b89d5991b9554065b492852a015c4637183cd084549fe2ce880924fd5c3e8908768ae1b3eecb80570b83825b9aa80cc3516fa40345c490e52a015c2689095a0a5e30cdc9784f319e62211ab83c847212e11f4b4b5569aad2211ab82ce67108d5ab61c696acae0717bc6cb8d951c314d269a48846ae03164cb7955d9abb220f26a0cd410ca95bfe6e5919d07aa15228ebc5b107ba475ab7ec83d070a4172906c5b124193cbe42383391e5d5946b28883ca3cb371c7c191e4adf717846e556f988ce585ab7bc8470a464ed2a80cb9f2a014cce999883eadeb1c742f99200ade70f24a1456f1907a44e4b77c78b08d64932a0bc025282d5416a828846addb0c7c73b54aba61647d4a55929cadd70f0c20c51778d0a45dab74c31f03b20cec18c54a583365292b73c27f253d45660ea9158adcb20f424f9664adc73a049a456e19e563f82aecc38520b13a4e74995d8a77f06549df56df8f3e59fab6ec1b3272a20fc0688df11079488e41e8591244536466e38ffd25d146e6b3f91b8a27b038489e8840a9c3210c0ce94e0a7ef1ed43dd81ed2cc6070414288412c3e447c41f81ed2cc6210414281c12c3e1eec3da903b0b2e20f49fb806b00de3e9c3d693a32cfe1e7c6c8810f0f761ed43d681ed2cc6070442082852c3e40ec2cb883d27464fdc035806f1f4e59fc3cf8d9106764bca6c8c8411fd611f46aa8d9129e95b6e47c862aa9034664a4056d988d65a4ab27c6870d12210489c964eadaf039441f56d583b23a3c1204e77866e39da798c3371e615b4ea6582ad1e415b462a28d5d0a7956b642281b92b595b3e0708844ad9b3a9c05e8ec4ad97077c8824e2580e23892ad6c84505d256b27d1d2211f455b2641e838524455b1e68a8f832d3955063c19540a11719a4278908aad8b0f5435a86ac9ecb449c8ae8f65289d5b0e3fd85f70ebd51768fa945d2539427e08a909ead83380c18c51f19ef237548f856bf850653c2b5ec27324cd5aee0e381e72c3d50368c88e7ea3cb4bbc9574ee1907e3b841ea87fb08fa47948e08dcb224217bc3b44d059a0a5032b5cce812b095ade024936cad6b00946f656b391f218bab58cdfb05063ce27aacf551efd5abe13d826b04c55ab632e8e84ad5707047994fab9086066c7d556a9908a07049d156a789f641ea9a4c7f1269223bc82652499c0a05ec8a34eed87aa3bb435656a5a62e3d145f456a3ad465a94924884101c22112b52d3d5107d5a8e924884101da2112b50c1d51a5d492633f881308221b9c924569f83825582b4ec4a1226d54d642395351f85435e423829721ad5a6e3fe833708f635a2b4cd38728b14276052909cad2b20f41c29694ad2f1ff419b93a6ad2b183c201883d0b2e582489c86f11ac235dc7df8e7f26ee177c3195693907a44e482c56918b5e3d829bbd0a11ac24ddab47c8452d0e57ac41e556183be5582755d403047a013c2d88eaa9e2b1e6478a568d908e0a8ca31568b878650a278ac70b1e295a16881825c9eeb46346e3565facbe18c2857cdfb0506098a9f9c2812045492e92593f310795446a888846a9873884a6151458c22)) (q (ReplayFast.packedGroup 6 0x3f363ce95889a63564c3398d371a62374442293b32afd481e90391189a6320f469b95930ce607b408a85971ba22114ad393b9008255bca3e4d37907a1eec3da86790cee2104ad38f7aa04f37ec7bd5593907a1eec3da86790cee564c937883d06fa19e47fe88451b9a19cc33b81ed204e34dc6988fcd201621127e6d2811f9a52d4141947d2d76380c8d9883f05061bc403b884501d249d4ab7804900821e749248ceb1fae59d4bae8416ab27210489c95e0a17342e4ac9500b81d219cc0f682832766402a813c845107a409c070883eaa1f0784a8756018de24dda9d0d3a110794ff60e093fc9aeb0a446ba8ea4a12720fc3ce9092abbf338caef4d759aea5122888c4791da94eeea7793bb1f2547be76688530f261952a2dcd3b28b53a4641f8e9108f2424469f91eea9cb20fc3ce909b1c3e372a954c03f064a04649544d7d9afa423aad3d5a71089408e0c28335204541aea50906a9ac71bd436682629ab335646b18542ab4f569c2018dfb286e071c06f95af0092577a6c0d22505d64eec77755a78806076485786f51bf650dc3098283286a381c1fd83ff1d02146c3f9883f256a16bc23e879d2b4e4a042f9875d26ce1da41518d81107e11f41fd83ff1d021e743f98dfb080650dc95a95a7250217cc3ae82a326ce07240e3861303b2539488892c3220a58026c0cfeb2da236048c292cb0d4e3dfc890823b046a0e141018201107a0b24a7756019da65802ad3cdd12bbe440a6c0c83f0f3a3fc4b68975323c636048a185f30ed134ce1419000a59305d40c29206aebb112422191beacbb47d498691bea26b20fc3ce954899d7544c98e8e05228d4fae13993eaacb7596c4214cf199e233aaa72c40303d237ec8579437040a080c0e4915f2aba0c62b00d6011085552e7668f8f0ca94e2e70281772299566e4238e6122fd3e066fa883ea38f20fc080883f02fe471ab59c8470cda1fd479d55b79a3e3b4cadb506f80e237ec76f55db9f7e3a9c9129076ab1b2f2c8fb4f2f9e5e211a67cc1e91ced3ab682588dd1c01354e6a98eaca263210c3ec87112262372c47c932e9a833504325542d8c1e46b2a63c3851ac13c769fa8f1ca71f211c0f49094a32b183c3439600a10f03cc078808ca903371c22f9480ae9f11f4b19571b99ce337c67188471f4e5c6a899c3251caf0a8c18c5457a99e515c9838e56aeab394c78bcce9261a52b28c1d28923055d5e8038844a687211c3429342a653210c6728199265151b6290946caec31bc499e56498fe25922833c78b235134d630981c12ea620fc69a90672ec2373cbab82910c2607040dc8e7f1e2e5d54ba9883f1d0a01ac89990672ec2373cbab82910c2607040dc8e7f1e2e5d54ba79753107e3a1447f9087071634ec8ca922501a220f46f8878b0de246f478985d51b8e506416482c70a2e4e3c75390771f8a0c844238f3b0cda07b4a635133a26619541c58d3b0bf217cc2fb875b232a371c91281eb0506531c19b82c7285a211c67c881304c6034437a883d237a5634aed8f13111641ba69ac0e11081421e6e585df210e39bc36281eb050634d2833d7570522419cb59861303825d4c7c050678c260704ba9883f20ce5d8467181c91cc6184c0e08e7f2ea620fc7428fad2b364e2caa580d1107a37c4a72913510795396035828329c9566e30981c12ea620fc07081c10c2606e4bab82912ec2338c0e48e632b360b74ba9883f01a220f46f8965d11fe1d5c73f8f172eaa5d3c7428fad2eba4b240358ce30392398c6e782910c2648bc14194a31c0a05d40c2853d0d4a386c699966d04c6204cad34d33abb6371c896920120e15d766e78049245e0a0c85293d32eba0b2416394c6a0cf03844204f81907e038442051358b6241226afce1b20e15d761258e7f2eba20f46ea8d3b1d1e357c89a8f809abf371c05d8ec30bae1e2c316575d9b965d748438ec30ba6357ab2ecdcf1cfe5d5432a85f90be617dc3ad94c71b8e0b1c89a965d20cd566ebb097570c260704ba9883f1cfe3a141c58dcb2b3606e40e086131d0a0e4c2f68d2d1a6634c467181c91cc65d3c7d6803b065a5d7c12590871e263dcc12985971c023814a51559b81a220f27b9c03b1ee55d8630981c12ea620fc0e395aead67507428d941e9c373f1418f8f3aaeaf184c0e09753107e071cad78613038206e473f97552e9e5d5c84488431d0a078470d838b1a5a372c89996b30bc217b4843868b04965d8270dc613038239fc74297532eaa5d5c70d4f178eaa1d6432a56b3ad663c5a70dcdcf0372210c41f8fad0c26386c1c682832b362104068883d0f1639e4a8c97589c37210c41f8dcb1c361e2c068883caec33f1401d975f8442087c37a8f130c5d5d762f0824b210d5d5e42197570c260704ba98e7f2eaa5d3c742975d071a0e2c41f8fad05065d7c6e7959b10825d8442195192eb55d86068883caebf20fc0e395aeaebb372c42185e12eae184c0e08e7f2eaa501441e975301a220fabadd0572eb3175c6e357578c2606e473f87350e62597abaac7530e9e1952ba9ce7f1d0a1e741c79132aea30344422574f8e9a1d2c32a561b838e586c88151a1986a30ec8d0574d865605b41389084a0130a8c80454c199ca338ca60574b87923afa98ac84108064c5295ec40325794d560e39354ae9308341049076a0130454978522ba456107aa68d09b11c2) (ReplayFast.packedGroup 6 0x19fc9555369a6d2211a68bcd171a323f9295cc711257256928c5ca67107e462c862977eaef75dec420571181425c429c3d3871e86111ca2c5245aa5e4914a2a57a19ece4f32bcfcaa12eed363e3948c34a6c720f43c593632406363c6e5579d908e03ac42080e5107e036441e88132912036441e80eb0b2e2102958cf3d25620252885d2b501194f5e9d893d6a51f00fc947579981a62112bcdd30b253959862c9968aaf2b5c6455091e6abbf2114181967e9b832dc46e04fff8292052c04652a79b8e4bbc2fa92a6ad8301c46fd8f60af2f08dc45a823c9ab7105c6ad92fcaea3110c1e48416a6633c0437a9330ac33586441e549b8932526ab0cc5912c313d461ea92fc9a3f347c7a88d1f2ea25e5cb608d1f1ffe577cbca96f50c1a17cc38e908d1086475418f81df052e374c07095af2c72039442096612b4e0e142cb979b1aee489483882c729963e927a8d75110795e5e68f80e51a3e577c8d995a72d823ffc42181df2f2e4894175883d070a165c7a8979923aa347c7ff97952dea210c0ef827322155e5e68f8fff10860a5caef8dd3063e5e54b7a979720ed5e6e41e83852c7a1834bcc92250c4a41dca638ea71efe35249d05799870a18347b586f50dce0a0c1314f519a3234747848d6f1ea13daea638f6aaf2f02dca658dc52033012480c57958f6a1eec8d995a7223d5b0668f8fff27f6210aaefcd1f1ba6037c81a52ab8dce491a7ffcfff2556374c81a94dd22060124aef4d7f8b6653627ffc0df1a3d5e46b689254a55717cc9554d1f907e1e7430685f31a42347c42097911ffe12a441f4fff8fe61c7441f879d0be611f43b488410b5e146c30695a721223ffc6bf87b5245a372caab96d09a3f045468f97910bae5bb44214d1faf22346468e8d1f2c4e0a8c6e9947d03d20cdc0e483252d815e46bc8883eaf270baca1d57918be61c743ce8ee98fe63ba29abc8410a224d5abc7c7f32e9d5e3613795fea797076c9e5578ba02252e49859012a1fb175c87e56399be2039c41e9639107d5da6bb48840af13210441f91350a2e53d2a4bcbcb292d5146aca978328a152a672794a914a95e1ea9994b8a317299c8c55785aa5e5154bc1d307170938ae0148e2aa3f7012c0ed91faaf030484975532780de4c9abbfd4bd2462430abbecea708d6210c18f8e38a70b20f43c595d8a8a7129476856b581365ad2a0cc8430522506298dc75f2a824c6a6a8cd511a9a4922727ce4f29aa514c9c297449d171414745577bab4e4f3aa02c8430bc25012bbcc5a50b3e214abbbd4ff279a529cbbacf671fad5dce139910aaee33b4c9a454f184fe06c4a785003a0063c94828576fa97248f4808576d87860fec20c52b98fae34c495c576ba286362abb4c5971ec14c5698a8840a267076419b94cb22655b6641e878b2db15d9e70294e49fcb4a042cb8fe4aecb378c35f86bb1b955d8e19c810f22655d6eaa49248ad931684b645315a2724c52b6cc37d2db138a60158e28a1f743ec8ce51858dfe1a04356542d8dfe50b29b8c3fd26e13f5e55a94b899d744fc42252498b5e14f29e4c77109ea4f22896cffd225952d61c286e70c5541ae42095a70a363ffa67bcabd2b4558fe39987391ddd4da6a6593e29c8b3914a6a9453270a54ca8c5d18b14e2514ca548a552a65563e41e8a532056563a86ad0d526d13fce8c58ff2a8ab2e84a2a551f9742547aa28cba128a143865cf951ea6c34d84870510da6c22e2a942d28521c137069428b8aa78b2b549e254a795aa529a879d0f3155943068798aaea1a743cc869524ba4964302808d24b2021430e9258aaa9c9f393c86150cf9c9e433a722ce452185428e912879f20c9500ea0190a2aebf4b4cbaf4fa39f46210a6d8c0e1108936de6db8db11b823b3430791bc99cb3394886502780e2409a6bad0b31ae9520689f8844adc75b8c423548fa91e5202b91c33b2e45552628c85172a9142be20190aeada75b4c42356219a3e588295dd2bb10814ce640993389beb12642d5858d0b11444638f9110a0470a348114d8185d23602746c0d110893a5624b8e94a2930fe48a454d1a9a220fa965c0d1108959eeb3d88469ccf399c4235739ae7221029dad3b5108d4fae0ea93eaaccf599c42356ed83b25bb296ac7e325a94f8e9f18846ad8f345cb63565583b65952905c293241557de28f95f69a433484965550f80d6543aadbcd192b6d36ce2238db2a98307aca60546d8cf251b2b4dc0d1107d4ca66709328a5d3184497452af8c2a19f495752478c1e491a95dc3ff2575402e3889574adb320f42c896d89c071c44b1b4eb98d0a4bea9e1d0b322314da686d93692785462e72290ceae332ad480b9718ab27141468d849f08be57da88aced324b959a6af596689a6f40a49df4d319a6220fc69b9115108a564c33b86790f6a462c8a1861325d20354a6b518ba31639f488155939a6220fc3dd87b50cf219dc71294f49a6321140688d36a22b211488a88411c0a1eec3da8d312b4e3ffa698d115108234dc33c86772286034441f51159a6e05749ec8844a21b443488a54eba9d63d9269bcd3700e234c469b95931ba220f43d687b90f7619cc0f6828304ba3ae442282970392071c8818e032016125c8d9883ea017402c69891b31089402e41f82dd06424774805969b1c0a3c9c7468df52c7e3a9cb5b8cf720d5402e41f93af282a))) (q (q (ReplayFast.packedGroup 6 0x42048ba849f176e5f34be88283108a211c2c9941b2e7a5d04a1b929f206a374cb7557cdaa020704ad597cd287140ce42195192065541642281c926d154067a28c6516d2436c7268c8f17965404a6d8f072e315ece41e80d11089499667d97aeafa32114be888470a225c42be8d7d124ca5ecc20191252a0a210ca8c97590b26211436886d70d9609bc0dc8e8522da3afc1e683c922420104421846b0a724a4478990569f47371c89c8e3aa0af415c7d193c2aa0b204c42281d91e8e0cd43fe8297289a14149f795050c1e100c89286d11d0a197432c86572bba3afcba592e51b9601041e18dd91bd2457402784251c0a360c83e828307c2505c71b9267089e5cf413580ab240d4f2623a93c8af674994bd997d11d7e0f0c421878b0c1e1b9cba584030b264494b6396eb225e44742f98d870d9e194c8318e7eaf67211414b84032f66447a932c83d01a22112be8c4032fa2499442388130a22593c96688471026144477283c31d7d49969328843108a5f4420185052a324494bac964701ca44acad88e0500560a2c0d994a32f1a50060cb9400aeb3100c75f86e72d8e0f0cbac95c4a4cb499440997d2a4cb21149a881d91d7a4994a6557d38a0a21142019006afa32114068883ca73f47d4986939eaf9b374c0de97cd1b8d5c361fb8d272e193bde5e58ef72f062f5aa8fcbcb1e8a43a2bc1d0e12f06547a6a1c9f9089227dabb0c6f12ec2350a873c04d0506439a80cc06b20314d1e1419346ab772df4aac95baaf9f07a40f695eeaf9b0f0caf254858b165212be5cacb0aba2b22be4c2912251592642387112c9156ee806952ea017402c4235101a2025acab0ac8470fe6599aae8d5d11c9d4e7e9cf929ca343561c85f5497a92e4c5aa03cbb71e8a501a96ac6e525a95636647958d262e4714a15922f23414d3e8608fb52e5543be99a8c8f21dd4bbe977934ea7bb4f74b0a55f59a4634acafa545b9ade372abb0d7610baa4a02bc3c83d14a647d4bc3534d908e1fc49db4f55908a184c3068ffd223244e422f922505d64932b34d669108940063ee866d0d2d449642280d1224a100c0ea90af04de1bd41fb82831bf640047aa88471f5a47b43f985111d3e483c1ff83fb1d02164c41e83852b264a047fe934d1a7e4cf4a2d8d871dca3cec2bb95baaf8f037cb0d57c5908e1c447699648af8706e471951259d3e21147aa88470a2244aa8a9c27f2f813d963f98f64af83070479c4f559eaa5f0420182832d62569c42188452d7607249b44f55908a164cbdd534d8a0a164c1c2934d1b8e3dfc7aa975122a64492b06c5052c194d3e9a78dc6af83141474f912b10895efeb688dcaac1b153cb069700af7b53fcbd051ed850647b2bddd63901a250ea8cdc6e72335515ea2b8bbeae5f5ea4ad5972eaf731c94395965eaf6b0704ad597b528715ede3fd915caf6b374c15695df2de15ecea0e8511283d5c36694970ca36f46dcaa255038f0e3efa6b8cd712a055ec6a1a912aa3db05fc8f657a7a33a5e9a74fc5051d3d5ebea8795e8af5b211c74095932ee15eaeac38bc0af530704aef57a79f9e372abd2c6f504e63daa95ec38510fa017c9fa8f6aaa8f20f41c285930c26183c88c9441244a1bd413996e52a8d37b620188132555511e423831f288d3dc60da9116abcb510caf24f5d84de06c4aad5245aab249127f2d1f51fd95ba6a5e92f4af0b2dc4bc255e5abca1062b15d4bd2956430ab88c81322794176a5e94feab4b34f4ad24d3b9a7e34ec82e55bb8a66423a951c7d925453e6e7a18f9b2e01529614f94a49d3f10cc74f56598ed64a24b2c5785a21a5e1274fc84501a23a7ab75c3852dd656ea74fce9f2e223eb4b155547add63ff29f6d3552b5d58ae41e83850c260a0c2c9929f2c56184c141929f107a0e1470294a3108a164c0ea8f3927da01bca2290290786446491296e51ff958ae421943b093e07549f6944507863ff274fc84501a23a7c2b697111f5a381414194a3108a164c41e943b070a210c0ea80e52052034406f88932b5e440cada8dd3288235dcb154e9f9d3e20f40688844a06737ec9408d63218d3a7e42284d51f5a3a7c7028283294640cc881559d88d61f643c5959d235234a4aa3515fa2be5ba274fce9f108a3f948038847070a0a0c6fd83ff07f63aec2d485b31d02564c3f98ee5250241446c38f5d0f9e1f548de87870cb2214a7f2d711050621140f4961f200d3a7eb88884503720a0c0ea826f04cd38ce0ea8e32a5a340d4b5f577f9d0240dab88c60f108a5c4442388130806401a7cbc8471bca0e1437388130806410c3e78edd1f2d5c462d888452e220764bbf883d080638142c98fad25a215b440986e7070a3a7ca1d8843052e3d1c7f280df112620f414194a31ee2440cada942f9aee3daa7f2d64503963f92a1dd43b10793c060dc826f22114b46201900710893dc67b892d1045a3c02b88c6e3079a5dfc41e84032e22109ca17571188065dfc41e8e051f5a45d41c2971100be37b2a1dc46b2709342e1758847052e4da4685943aae231b8c20185932e224af2bd1c4432e013dc603d8f70a96b1e2ca5a52a7a5ee4a9aa2ac847066e0a8c84a577f81a22112ad2cd3b0841599e42387112ccd41ce8398dc49d3f1b9c2018e051f5a010474f842300f201f42138dec9fcb067c18f821ca263348c6938d2b226143f630690fca557) (ReplayFast.packedGroup 6 0xbc4ba655f79a3657da922d2452b75430e72790c2a9ab07a41188262ae8716c41fb97429f474a047d157aba1725eaa69dcd3b10893fce7f994d4aac317c49fe54df96d2537a9fec7090ca534ee9f58d2f1a76070413993fd2ac2593269dc0d11a5e09cc69d961503be59ac89285f70a0a20f42c8846b2a325ccc760878b25461e64aaf8e850cb23f4ca0680e501ce401c2d4905923de14ec9be8dd31a9d557e309860f288134ee69d8d32a81b1fecbdb940ca6fb20f4235878b20b259dc30f829726f947be3ef87e323dd34ee69786db0da2593436586d30dae34ec0e095609a7734bc9ac85f70ff64abcb268505107a1644235878b2a325ccc69d955f25de0f6cac08de9242546de28291b6a71b10342d8914cac5b1bfc307962c9a77197469d8652a2c320f41c191609a0f44446c84e8b9d9a473aba1c38d08725d0a67bcab5202e33da9c3c6fb0ca55a66b4c8441270d3e5e0389152a99b071ca66562380e25aaa9a2d0172b4548d691282eb249934be42280e11a5d38ee2508e3aa4bf17e4a015547808a029404953f383024fca70cc5ed0cae3862a98cb6916fa4034a9856bd807e5af2697cd2f2a8e211492f9235102656049a2525faa8e34bc92f88131a65497e697925f2b26551c6998511259a3aa4b118d2f0a222114ad39006ac473b9420796230c1e3e5a92fc84501a220f29a2d61510861fcc288934524bd3f563708fd49a5f211caa3884503b2017c1418d2f038e072474554df96e2537a699c05f1a654afe14692bea5ab202c96a57d1908e07647a34e8b908e4ecc7d39676aa8f551c745884507ee14442d8912aaa8f2114aa388430b265eeabd8c6f504de18348635547aa8e5ec442297d11d16341c9c697c90ade15dcb5f83fb108a0a447aa8e8d0b2650ec1c28dfb050614440ea93d32d6242bc6b180df27da0b74b0780492ea2429410082031d323754b41920f1efd5afeac99280a71b341c6fd88452fa24e340dc96bea71b551c68383851d160ffc1fd8e812b4e144442287f32b263b949c6905125023ff46c390af0faa1bd43178edd0cb2039c97f94850b66400a683ce8b2f625f446838e8b0a22447c4224d07908a4d540ea8291050614442c980df22565eec9f690351c0a0124b5b903104c6429474782dd0402080c68355479d1a20f2bd8d7d1108a5ec40dc8e32af635ec442285932f76210abd8ce8b0b265ec4aa383f70b6237c476f55479d165ec4ac99547191a5f44bd981d51e8a2edc5b48c4717e6273c86790d315be21145e589e3050648ec5be900d18ca50ac6fd83ff07f64a046b1961f1d023ff42f990c7186e51740ea8f45176e311c5f990cf21a647cc8af8a6914e2574486090db234a393462a8c5721ca1e043c18f371fda43a48629080a8bb294c72790c121b646947268c5518ae43943c0878305b23cdc7f6945d21d2391c840542b9d165ec4bd9923b18ca40345be97d10506278c1c295932a8e32340ea8f45176e1fcc80b8b69188e14445f989cf219e434c2c98adf17965a445348a712ba2430486d8e4d21ca3cdc874961d14a65d14b15900f29b64fc4a978bd717d64cd46f9942b262e47dca678b8516e24bd4adf8e15186e1c443ec900b08d61e2cb7e97332e42354c0ea97c71089354ea20929f2f4a354ca22515f8f3a3ba2adfc9cf18aa315c3c0878305b23fb4a2e8e3ea34b436c72690e51e6e43a491c91a525ae4cd4be38beb2e3256fa91dd7d103aa21140e0935101be50e2bd8c84501a220f2840c1d51e8a2edc5f994bd201e536c9f8952f17ae2fac99a8df328564c5c8fb94cf170a2dc4be392f4aa8f551c42285932f76210ab97c1c12e5d551e74595a71afe2114bd985112fa2164c56f95472d2229a48408f7d0b621ed476f97b12476347c89c508196d2273c86790d314e2574486090db1c9a31941c29593108a0a5cad38f45176e44945f985931796278c84080d11089420652997452c56403ca6d92851e6e43a484086130382457cb4e8d1f25ea371cadd83c32cc22f5c5f593351be653f461b959d08d61e2c6a496fca9fb0e1442282972b4e3d145db8b69224a311c2c98bcb0c2607048af969d16fa347c97a8dc7201a2dc4add83c32cc22e145eb8419299e2fac37986ed23ee4cd4b4c931725ae43d4a7e5547908a034441e508185060e14422829703aa164c94f90810832347c1e195472d3a371a6bfc80f1afd5ece74595392f661f7442291d520660fec9408e811ba2564c14195752c2207b485d879d256a3ba42fc8207047940ce8ba80d110795ece74595a722ea2114068883c9d172114b4685052fa2211c745952d10893a2e74597d10506211442381e92f66587cb5d8613206621140e49368af673a2c1c297b32fa20a0c422884703d22fcc4e790cf21a6164c56f9175176e5a445348a712ba24304b9e929f288a0f0cbda8845108e50dc037806b1f4e07a41418385253e164ca2283c3288e3d1c3fe911924420bac7aa92bd2f9a4572bdac8432f6a5402be6c56d1aed42060f494a52a0b56aca1c573d939e433c2c9969114d229c4ae890c122ea2edcbe8884517e6434c56f81c12a022114423973d28353a2e42280d110795ecebe88845108e54b4bd997d10506211442381e91d16587cb5d86132a0a40ca745c9cf219e5ecc7458a6914e25744860838525765f44422884703d22fcc869859315be)) (q (ReplayFast.packedGroup 6 0x20fc24c949b070a16bc974879d1fd611f42fb925b2126545c7408efd0ed20f547118db51b52372c27492891e3e3674257862f0c1a46ea8f8c83d1ef247c4a3b9221276153ee42280d5108a53ec5b48b7d139e433c55090f32952479c57094db27e22ad45db900d21b643748728f37186e210c5548a67107e20f4529902b2e8a52e4bbb94df16e22efc7078bb71542273ca548aa915c220fc41e902b14ce294cba2977729be2efc55a94b9108a53ec86790f323ce536ca98900d16fa2da486d90dd21ca3cdc3fa8c6524ee38b469d88429c5b311c3ce847d22e217dc8498e2d2d86278c3d995152b0e43445f986d7100e203436892e10caa52c47594e0f9796547c77b8f4517a643c47188e0f188e11f4a0890f918ca49dc7c0909313c65454ac390bf1e6a30ec8ff8c4b23d64e0c9d252178fe620fc23e879d188e3814b688ecf242e36647a187b31d25383e5b48b7d27e2537c5b88ef7176e2efc5e58bd31e8a38c461b951f21e22b84421883f1df2402496b8c651fea39548658ffb18ba47bc61d93191e6a2fcc85f86d70da2561c72997cb23b65d4aa58cdb507b64bf2868cbb7216e436461b8843266a50447a290eb22be315491c87832e594aae4218ef9186e4cd47a2900925df43ac98c923925dd53ee42280d5176e2a844e794a915522b8441f883d2056299c52997452eee537c5df8ab52972319486790f323ce536ca988845201a2df45b490db21ba439479b8c37108649dc23e8f812126278ca8a9587216e4364a7d8bb7139e433c55090f32952479ca6d9531155220fc41e902b14ce294cba2977729be2efc55a94b924ee3e044f1847d21265454ac390b721b21e748068b7d16d2436c86e90e51e6e4aac69d8842a557311cb61902517e64b8495583fd1d6553ee5e5951f1e8a559485f90f11e6a30ec9be91ff29f634ec42154fb988e312c87c94fb23d64e0e62c8fe11e863cac8ed9382a04b40345b48c3710862edc5be8aa1266a50448128c551fc23d0c16d87831e56476c8f890d121d63cd47de90f121f252c2812d335186e3d148124d3b9fd24d5493a55159542394cb8b90b8abdf36748de51ab9e8a457aac1cab5157a4f34ac19776a953433ca54548fa5c2523a9dbc8470fea4edabd9cbcb1e8a5ecabb7cb7d16d24fc4a6f94eaa92b0a0ca4a572da1f23a4c7fa8c5518ae395416d972d2195353e61d8e5526fa47fc6a754eb96e2547c77b8f54af6743a4bd956bf9c6243c4b5f4eeb9fea3baab56d6ad29d655aa812d41118ba3fec8759319247230ec8e28c4b204948f691e8e4eaf3752e4bcd976ea1f743ec8d5523ba8223e6491d51a7aab22dc4a8f8b852472533c87a8ef7234d438680690e0a3e74034aca55b1a20609a2927d2f7249d48ee87a923aaae755cc42295b12ae634bc8f9866b2bde54544228d3b282a210aaf7c847102657baa8ac8452a2a034441e5515908a034442295731a5e1bfc8f98d3b10860a5c33595152bd6164470793930bee1fecb6293230a0a4734695915d1bd211d42328e052922013c976911905c6489493685050ff637a4027915d0b5216cc702805f0dc217dc37f880b1ae215b43c995cd29261964a899078a4db49b42b58d452d861e7cbe782832046513494b55138142544a976c1c70392096468751cd8c1e1b84b168e7f237e34fc1c591bd2c724e842ea91ccaa2b34ec9fd88429c1f55cc8f98e0f2a2a21129c9d3230cd61f74b519392aa2b34bc93695a72d19383e422957310265a32bd9d2392f65573641e95cd0f0e383aa49d4932a2a214ab96d1f1200547ce0ea95731a5e47cc28887f52e5a19fc4098d3b108617dcb5196e3081e4bb41ed91850082092c92c55d19e8a3a66875952321e23a629f6cff527d93bae6a78eeaa2bf43aca918f54ae5b47ccad391f3108a55cc4098511200d48f691e972ca46f43a4a979239236a43d499a9236a3e7211c0ef91f304e644ea8f9c8471a762114421914b283543be87491b5247243ba91dd2a318ba48ec72a4e93a1f25f22ae6c83d2b9a119474993a0a8bb07f40ff8e5d1cc54bbe61d91c523de47fc7fa92eea42743a4a6d92392a6243d48da8ff5266a5044909542b87f63ae28d3d2a3266a469c72a523b9ff63b028d3d1a71d815ece8da8e989ae320f42c8850508ca45746b8856d27413d2e7a590f925ae3be46235003a6323fec61d91fea90b30ec8f74d8796fa40348724e99a1ea4cd47fa941127db3bac62e8d4ea87746d47aad239266a5afe87a94112f933fd4909cc5d25df39546a7cffb219543de347869323793cd65f48f34a38b471487b537da38a313a96bd2d721ed47be96b8c4ea1b32f645f650ed97ae43b2869d0d321b1436e86990da9feb32347fa50cd991a4332865cc8d21954a8e6478ff49d83323c8655733808240f2b35c6f50d96098aaddc813108d5e9613797a4a7f34fe46e34d0b9a16210aaf9d5f3108d5dfebbf8846a22b445442350b583aa3c02896cd1d225936dead78844aee35dc442353f386824fca6bfcd7f10815a46b488840a1cf3384873562b9c8a58aaafac5912be95ea6bd48844adb303644225793af26210a80ec3fd2039345668a96d899cb07bc6724dbb9b7636dab10cd1b2c41430e86190b49c770ffc71d4f7183ba3dc2a4dd49b107d3ab67568840a6e319d49b853c988ce4f228fdc10d23f5492e861924aae9b) (ReplayFast.packedGroup 6 0x479ca6d8b7d16d24fc486a8d871e6e2104a7d941d2d864094b5c91489ddb0e14b5c8840a09f20fc970851f1d523b6c29088f3070a183c3738edd283a210c19686ff0be23bd432b92ab0522413c403880d0f621e7468796f51e820b5483696cd0b3e59d493b8eed2ecd413e2f8860f0dfe3bd432c92e1070a210c19682910f3a3a0468796f51e82413c82382d51b4e5de483652ab9d024aaabbcd7792d995ae60bc96752d714096a7d883f139e2ad481287b11ef2299c5299745107e20f48158aa129722b8498194eb13c65454ac390d89ef311f476a52ab8f3a3ba286ccbb7219e2a8487994a923ce2b84a6d95311552299c5299745107e20f4815977729be2efc85b90d921aa361c79b92ab10815b0e5b88c371796547c77b8f4517a648e499a93191e95409641e8aa129522aa45db90cf21e62b8486a91e729b6361c79b8841107e40ac5338a532e8a2ad498189e308fa1e74a5c977729be2efca9894eb2a2a561c85b90d92556311c81296c29af7165cb4854fb908a53ec6bd883d19f6034c81a4d7ba9f635ec0388dfb107e165cb485459a8b25a64376841a9af753ec0388840a0e35e84ac14f4b986e210c61d937d23fe3fec8658f4b1ca953eea7d88449ee707847b954fba9f606e49de51fba3f620fc970879d1082210c19687f308fa49dc07580e924ea53449e59029221e41c42fc8ee926363d5c7405303907e11f43ce83970b7a3b3a756cf571b8d343e3fa879d0bee11f48ecce810ed153ee421884529f6211c14b91d919f6076406c8d0ea3b320fc41e8843108a53ec423829723b207642cb84990b5e45fca888ead229650da8ecc843108a53ec86b8840a9f753ec8ec884519f647ec89f4f6799f6543c89f51d9a3b2311c5db94fb1ece273c8678aa121e652a48f38a6714a65d14554883f107a40aca7f95a32a6221148068b7d16d2436c86e90e51e6e30dc42191490b2e4c0c41e91d9108a53ec8a48c65107e12642cb879d188e2edc7b389cf219e2a8487994a923ce299c5299745155240aca7f95a32a620e148068b7d16d2436c86e90e51e6e30dc4218ded0fe217dca75919317e6278c6bd8f7921d648e4b9694fb107e4dbc422572d95be4f34a6f8bbf2a464cd4a08972d216e561ca0a90b92dc246aa981cbcb1e8a43b48da90f126062b7c85893cd17e6537ca0a9335177e50445e990f9263230ec8665303907e16bc41f883d0932451c141804d29e535ee41e847309c61d7c6bd908eae5b311c87c8f7925d244447698ded17e630dc42193192e5a30ec68f95a723fe312c68391eb2c063d0c62c5149907e1e746238b6916fa3d9c4e790cf154243cca5491e714ce294cba28aa9107a40aca7f95a327e22edc80690db21ba439479b8c371086210457093cd29be2dc45df957b1796547c77b8f452f022f4c8788e31282243e48668c3b26323cd45f990bf2b0e31947498c5518ae1e043c18fed250e278c8a49302a19b47fc8668e55219631947fd557b90824dbe07480eb232605e4a878e6322064dbc7af8fad28bd476641e91d90b2e20fc42294fb2af642c44218291065a4c145db8a67139e294cba28aa129522aa441f883d205653fca7d8f67219e43cc8f388452b464764abd8adf279a537c5df955710860a44a9885af107a165c41f90b117e63ddc4f18adf09324ba44218ef914ce273c529902b176e40345be8b69219e2a8487990db2952479c86e90e51e6e0cb461b8f61209631941fd880f10121e743f88e1f1d0247c4875952324724cd496b8ff51caa432c7fd8c5d23de30ec98c90b72b0e42e423e89f913ee3fb477e8f6d24514c1602681d50506097413190a52c36080405b82dd20ed53ae2fb879d071e34847af86131bfd3db62268f6caaf7210c8fd935524e9476641e94fb108a20fc4208109070a05e4b3a96b981d203ac4218291065a398ca87961b24ea066c88782c9059641b4aeb96cca9f721145db900d16fa2da44e790cf154243cc86d94a923ce43748728f371552299c41f94fb10822b7c97494db2d7247643ce957b14aa5d14ac194eaad7320fca7d88410b5e4ba441e85972d2212641fd96b929f620fc42085af107a12641c285972d222114421832d05224c1484d865d071e139ca3b8fd920f648848518ea7082a41dc309933ca60b53ec420883f107a165c9828809101e4ce4b4883fb0b5e526c974879d08fa1fcc92d8e812da236d46e581d505065ac42f6966b0c2657bc3b456b98f3a5ae2a75cb6916fa4fc4a6f883f10824ba461b879d2c721fcc41f88410b5e11f4b688c4718ca4bfc8e0958510263d0c3d98e8117e6545ca754e0f88fa1e74707557b907e21042d785972d2212641fd96b8a3b32104421832d0522476416a8cfb107e16bc974879d08fa1fccb689639227e47048f18dcf1b963a04abd53b1aeee4f348628f2b28cd4cf6789933ca9f7211406a883f29f616bc9748aa1139e52a45548ab5157a21145db900d16fa2da486790f321b6479c86e90e51e6e30dc533883d14a640ac99c84992e8a52e45f993c52a624ec4a7d883d1d96203c4048da89d9720f441f94fb25d24cdc1fd8ecb108a34ec4214ecba222569c7409114a7632f2c7a290ed236a48e499a93b118ca3b2c69d88429d97311c7658f81228e504402782831f5a485c0464e0faa2e3aca9d8c83f107a4ce499b96b1038e3fa493a4da98fea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc441f879d25c23b6c702927701d603a493a94d12052440c9e0910f0bf24aac7ab83c5262246fc75895471bb25392779c84101aa20f28e5c0d5108153969b68dc89db7183c378838529da20fc9708edb08fa1fcc8ea879d1d9e496cb68838f237e53948e591991de60ff41e28eaf2771413e82788409a7734ec7808840aac7558c69295149a7721048bf8d3b2bce035441e4d3b908234ec421538581aa2102abdc84100e255ea862c84305220cb4ba290c514a64c2c79582eb27ad579e2f2878b2bcd45fe8bf8844ab1b2fccac6517fa2fe4e1442391a129f620fc75e952d08061e749e3941d023604642d7847d2ed220f442381d91cda036489f92951f4e5d1c88b53c7907e4f1c3ce91a1270a211c1928f0721323c0c85987fd0b5e11f49b385f32a9258e4ac453c7a70a211c19281d928a93af65db89cf219e2a8487994a922fe2b7c86a91e729b6361c79b9385108e4684a7d883f2a6207647a28f070b5e3af420186e70c1e4f1c41e973f29be5d3c623952718ca4e14a7d8f99176e273c8678aa121e652a48f3917f15be536ca988bbf2a4643546c38f3721d62f2c5e98e311be643d495191a1107e39547608ffb18ba508c79a90bf2b0e12a47c090de9d7b211cb468283188e549c3ce8f9908fa2f2c75e941d0232452ca6e9441055a47842fc9403040241fa75ecbf31e8a3af461a8fcca2df20fc23e879d0b5e211c7e187fd2d2e17cc9878d9921664262ba7d3852d193f3663290eea2ff4e144238115234220fc8bf85750af215cc78395691e06402485987fd1f9945fe9c28847022a0c948d094fb107e45fca9684031e063fa40ec90090ffa4cfc2d7974f1b9a17cc987916f1f8145fe4238115064a4ba40ec917f1f8654d485982af0ffa1e74783957f0dce183c2d7847d2e9e5b6c2f9930f1b314e169c28844a393273c8e494b8a32b46549748ee7216216742c7860f0dce1c443ce881308063a2497f84a51d52448c36e8d890df23ca4a8695e3099a3c3a9c2d1a1270a204c41f85af0a364ce441e840322a13edead192611f6d4a8638892a09e03075478053c78b2e12641c2878b298e3dac6cd92032df13edead193c523b6404ca5c5385af8620fc4e790cf154243cc86d94a923ce53ec8d093851e8a2fcc5db8b7d16d24034a9390dd21ca2f2c79b90e9209e2b7ca6d9531236a3edc407880911ea363a7dbd52718ca3eda6c7c83f18ca4ba43888c470b5e5e3c23e87f30be635a47b08f9f107a363c14195a70be620fc3ce9723278e56249af91431aa250a26c7c7731f323d5461a832d0e5a02f417591bb1fbe373c89f4fb79f321c4462385af0a365e3c23e87f325fe17cc6b48499094a4a04141883d1f6e363c9e3c5f903aa1e7495a972328064f1c92d8d99048a0c146ea8e8f284a02e471a4d8faf66363c82851c9a3924044bc58d291fd94e16be1938526960a8c9788119229641c619b81d505065374a208d0d25c54d2e9a5923114ce273ca7d91a120e2146c41f85af09320e143c5949b272e3b82838ca552e8a4e140ea828327a64d2cba6883f1e8a2f2c5db90cf154243cca5491e721b62da486e8b7d201a439479b90e918ca2fcc5548ab5157a035456f94db2a6246d499a8df320e2537c5df8bd326325f247de90bf2b0e437cab5806f00d6021c9a090a50486091c122929d2972394c5648acb02aa5cd4b3f81c7227d55ae41f83970a3616bc79c86130f3a3fac92d83d3086235ccab5523181a6580a9b1d4b923b6394abe4cc3d26fa3e648e297c8a697468428d883f0b5e53ec41e8499070a1e2ca4d93971dc3165c0ea8283251a3ce413186132f624a04bd25385af8620fca7d91a103aa4e141418ee10686034c9a54ee1907e53ec8d090fd25d23b9c2d78ee0ac070d0c0ea828326970134b0d8f39288240d40d692e304024d2a830d31920c14e1697490fd1dce20f4b29859709320e143c593852ca211849408d911da6580c9b191a90bc2184c77786f528815ef613781b9288203640698e629dc3545c8a18ee0a0c3508c7cc8e929ec316bc2cb939725023d828d0c84523422104423811501d603a48308fe91f4d352e6a58420a343468442090b510894fb69be91c527d9560eac190712f7a48c492551a1a3422112bb3cf9925ad5ae641e92e1070a1e2c30786e71d8a119c75b83fd1ed5468642080d523415cfe55089cf29522aa455a8abd14ce20fcac193cd2e8a5cfc3c58a54a343468430794fb0dce5b6c41f883d0f160e1497090c71b363ab46e5963920bd5c3e2f98d212e1d3b8641f879d0e223b828d0c841209f01c47f494cd24e945260ea9346a4f33fb48084eada72e3ab2812d35f1d8953ee422884329f65074812941aac630cb4b189278a04b53ec28d8845204a42d44204edb8a4239f476d5025a04a211273ec5f32555409642080711dda409468f94fb107e3bb4812883d10823b6c9708e7d2aff3fa4abf4eed81aa2102812c83f107a53eca0e90251dda4522812c83f107a40945f992e10c1e31945db8aa1139e52a45548a6714a65d14570902b2eee537c5df8b6916e2433c87991e729b62df49f890d51b0e3cdc42094fb186e2ad476d94b9209e2f2ca8f8ef71e8a2f4c878879d260617cc7188f4b1a42278c79a9515234140966328bb71542273ca548aa914ce294cba28ae1107e20f4815977729be2efc1c290cf21e6) (ReplayFast.packedGroup 6 0x381c92b811b2ed220f49948ceaa77b211c19d810f064207a47e14ef3a2fe20fc77988450b5e4ef495b866d28e637b47b3910105464ebcaf390fd1b22374423b955703be3a5c0279553038e452cb259102a75f20fca398f6725d2146c2d788451086347c8a18d9108ee388c9d7883f28e621144218d1f0b5e364423b8dd11ece0a8cbc996d924163a5c0278e71043233eca65903520e54ebe41e93af070a11dc3fa86f129ae1eccaab94832da212bc9189202a20320fc77992b722fe51cc97491011c3d554e41e88452cfe51041089552aeeb568cbba93c49c3f4ef441f8ef3256e45fca39851b0b5e387c41f8ef3256e45fca398f671086211414892e9017a0bac76182d51a1d387e41e883f25d23a0470f4f67a5d239f468352b7a2fe3bcc95b93bd1ece4dfc4228d312bce035441e4d31850607a40389689022a34c4378883f25d2146c2d78843275e50548ee946d0ffa1e74ad391c1215a478c8df80d510793d9e8bf8ef3256e4dfc28d883f0b5e3d9c41f85af0a364bfc40988452b4e51c48ef919501b2034cbb39070a32b4654ac551df90860c8414b80bd05d641dc10c91df0232452c67d94dc9ecf20f4ad39768a6ff12a441f5767838e44ca6c7c613237d4ade77992b7107a45fc9de8d8f0b2e1bc41c28f8b293620fc24c92e90a3616bc23e91d52efe3a0471191bb0af64ddc25792318bbe3bbaa36c51b107e16bc3ce9147256a3a04a7995849b1f3bcc41f85af256e20f424c859722fe4ef483786f1070a3e2c28d949b25d23ddc141879d08fa451c8e091d51d02388c7d691bb256212bc77785df1b96110cb02558b907e1e74ac552b7908a03548bf883f1de64ba495b8d8f28da48c4252914324de3ff4a3552319f02363e95b883f1de64ba428d917f1b1e129493792109b1f4ef45b48b7d139e433c55090f32952479c56f94db27e220fc5548a6722fe4adcaf38a552e8a560ca6f8b711dee403486d90dd21ca5654a8f86f11de64ba428d85af18ca4bfc4098bf3266a37cc6c792312ecd363e779883f0b5e146c97f881317e6202440793bd16d22df44e790cf154243cca5491e715be536c9f894df16e23bdc80690db21ba4394aca951f1b1e2112bb3d7670bca20fc3ce87f308fa4844388914723aa19e49bf87330e5a1da431a863d0c6148c65f993bd139e20fc55094a91552299c52a97452b06537c5e588451e8a4c645e98bc12b0e48c486f52b7907e3bcc8bf92b728da3d9c8ea91429ecf3e0495bd17f0de220fc77992e90a3616bc95b859709320e147c5847d23aa3a0471184b123754ade95b883f09523bca95bd3bd16d240345be89cf219e2a8487994a923ce436c86e90e515be536c9f89595107e2aa45338a552e8a560ca8f8c3716e2537c77b90f113c6210c5e58ef30a3616bc632884522fe4bfc409880f10122fcc99a879d23824adc7a28c471df24b5c7fa8e5521963fec62e91ef18764c645e98bc12b0e3d9c86f52b7986e210c5e589cf1eaa4adc62a8c572a163f845e9877f1f1a33a4bd553bd9de6146c41f85af108a06e49de935b107a165c24c9339251a50da9add35b108a45fc779851b22aa4ef441f94732b5a549c1518e5f0b5e4bfc409952cab5b211441f88431b424ca419095ad0f3a44fc75993db02360b0472b53bda77a546c422915522fe3bcca398fd12c9a5ef29dec83d1de620fc24c85970b5e146c94693bca2031f5c8804fd1908a20fc28d85af10861e7475996d92c72034c97f88131fa13ace41f911108fa44d468c8eb2a2ab4554779883f1b0e53dc99c93a91079361e8bf8ef3050621148aa8e0703d206e428d883f0b5e5da441e82f31b0e4ae4818806f00d63e9c72f8fb326a657b495a927aabdb4654ac54d878a364ca47d99375102653728aac84522fe3bcc0dc91552a5238ca8aac83f1de645542548f80a2ab20fc4228ef30372455441e93391c65455690d884510860ba48bf8ef30372146c41f85af22aa361c40996d91f663f426c3cc47139e433c55090f329522b7c86a91e729b6361c8bf8ef3108602f442282e9186e20fc23e8bcb0372146c2d78c6516fa2aa453395ed108a4084a8e55edaed22954ba2915510262fccaf6838f2b06556487084a923e643b45e594711c463f247a2943aabdb20fc2d784a9228d50ee7f0943aab07278cbbb958313f227dc98584432025455697f9155206d3b66383948ca32b21140268283067607a441f80d5232a543cb8a94e300de072476c520ba4164f6c4224e1f870a4154378883f25d219b424c879d0fe2387c8ea95ed2136414c6e3880f0f9a11e4735909124523bf42578efb1e3e3b3437d8f491b954ef642281b927793f467e894c2a1c32df4aac90e12f86537ab5fcbd32d7d494641f884108fa49dc8494ecf907e1e7423e8ecea00711f47cf8d68a7db30ec9f652b7a4724cd4a0890f91eaa3fd462a8c571caa0b6c3c190cb256e400ab8bcd432e2d3bce7798844aecf30d461d937d2ece3fd472a925121953bce7798f01108137de1fe8ee49de745fc77995e71082035441e4ef390823bcc08481791bee20f469d930310863fa48bf904f107e49d40cd80eb01d24f2c1c2804d065a55ec141807125824db4708967523f644247d09225042e5b3409c50b99e5642e2779d17f1de6579c8e5883c9de745fc69d904f10863bcc981884100e20a0c0ea860f1fd2)) (q (ReplayFast.packedGroup 6 0x54169cc80d12a0a1bd49cc922710260754a2081c727320a0cb35806b2b5d541641e83852a0a58049cc91e3244e47542cb96092272204c47a8809101e360c1ff92811d0237448e1960e9b0720f41c28edd0832106c700942f1b063c92b07c59703aa5ac4857960f2eba3a8cb028e7f21ed3c9641e838521ee1a54346865923463b34792877d1bc635e46be5601a732489c30988132d620a0c9cc9227107a165c1c295052c123ff46e886111d02184c8ea9139102623d44219601053240d479c5601907a0e143098ffd2232470c6c092250bbe58047df5505a3c62b7c9cc9227102620244078bb72a0a2da44e790cf154247fc8798a531c9e479c86e94db250a3cdc5f98c652732278c6238c3710863d140ea8ff903825f1c5be9531156a43aca6494df177e457ca918c5518ae3bcc16c87831eda42dc72390111fc3561c7f092189ff32da44e790cf154247fc8798a531c9e479c86e94db250a3cdc421832d2732489c41e8597070a2fcc6328c47186e0a0c7a281d52d62511479c841b00de01acb4c902922323604a3a8ff90456443cad94ff9979643a47aa91b52a624d44ad95505a3c64e64913883d0b2e0e14529881311ea202440795a70832106c6b080412d3254144219399244e2024407883d070a165cad3841b2d32358420c81df052e0cb48f18a5311ea204c30991191b023c4ca3a81df10860a5c5b489cf219e2a848ff90f31c9e479c86e8adf29b64a145db8f372732489c2cb8bf318ca278c6238c371e8a50dca0a971700d62ad49cf9691299229a45b897852ac643ac7fc9239177e43d4a919335282231748f58c59189630ec9b58bcb0456443cad9550583be2da44e790cf154247fc8798e4f23ce437456f94db250a2edc79b8843065a4e649138597070a2fcc63289e3188e30dc7a29415156a5a44a648a692f0a43ac91c90f52a0a537c5df9523266a504462e91eb18b2312c61d9319216e561cab18ce919da47d47478e7f2ebd54160ef935103825412a17c83d070a50ba8f1c0e1273156e60e08f38a99f4914a67524b9542294c7278aa9107a492c7238ddaa7db2114b679639108216c4824577597963d148774ddba79a49846e4caa12eee4f348acd1db273d3f866ea8fe0acaf0754196965722b23722ae0c1152b8156f688f8844ab8321042d888452b820c0cade829723714cc67899330ae2f0cb401e824903aa087aa92d4b92a4948de5db8f45246d4f1655089e31c8a2aa455a8abd139e433c87991e72b464f14b8b9010a9932a844f18e4515522af44e794c9279a529c6ed94671e564042992c84700d601bca659324a9ff2a84a7f9774a993391455489cf157a4f34a5397cb24f15f0640982852f813bae42281b32c8954964f189cf1cb65c5ca924f739086067c1378e3d1ee640a2ac2c51b107e16bcac251ffa1e6436a7b6c9f913ee3fb42258f6ca227210c88980b71b253f868068fe0a1f330dc4219523216e4cd498c9411187643e48ff8eeaa99f2dc48da8b85266a533ca6493eca63f05e49a8931f1b254e860e09256a7332114421917f273203a40758d92a8eb3c4c0208693043d38ae7158dc69b273fa49ae4d979b2e364ca3a536388024d8aaedd5db2741538642194a1065a3b0ca7095b89bef1b6c2008df6a16b070492bc0712be70a1479c5399908a45fc4209435108620fc9cc8847052e57cc41e859724ae5a42af9c84319f6211c14b979901b257ca921c285203740d479c5399908220fc422917f286a4e6424c85970b5e3b7a84ecdc91d1e42729ccd17f050a21140e0883d19f62104a1a883f2f3240d479c881327314d8e1fe8e809c5717d477455fd87fa57f26cacd950c4d5afe5e58bbf1dee5afaa81cefb2a06214aa3ac5ef1b2a51d298fd31f1c554fb6875931924724fb27f0ce5915423f847a18ce926c55146aca94512036490a779cc371086311c99a94111be643e47fa8e5521963fec8ff8c3b1e8a4c62ab1caa1139e5d14a5c9562a2ff45fc7038ef3108242d47039551108942d641e95e7216a211291dcc4724753bce7038ef3108e210408a884327c62112703ce071de620fc8f195272d1a21128f1cef3108a5a3441f879d1c0e45fc8f1911b2a924ca4378860f2db6100c23e8ef3108a16bc974884703d20a0c783931b21660a5ca378d99186a4b7c3fe8fb7094a450c6f59371215a013ca4f9708a637211c0f4883f09524c6a7dbd329201a273c8678aa121e652a48f390db16d243745be90e5107e45fc70395e7107a299c52a974515522ad455e8fb727e256547cc8c471de631945e58f8113c63d148e490e91cb6537c5b88ef721e243d49518e551d823fec62e94112aca561caa690dea3c73bcc42381e9108a478c15682af29ba452c881803b2add478e41f8e0723c63bcc42381e909524c6a8f1cef31e0d4ca641f84a9108a3bccb468ef3108e07a49948e071de62114423931b055a0abc0dc978ca63720fc2d79147072a1e748e0847d23c24c6c2f685f30ea24c3c8f197bea63720fc2d79147072a1e7498d91e0a6533bcc7834da19bd642b2aa6d54d15bd4c6e79085f30ffa4c3cac44e07907e12a4779917f108a210c9de8847052e381c378883f0b5e0c84b4681e9271e1ff492b879d08fa0a0c8e091e32da2372c73f85ed0bbe4c6c6d0883d0b2e46f4b6096889c0f21144218847052e435c41f85af27c6) (ReplayFast.packedGroup 6 0x5b2c3fe8d1f0f1601c40ef82832292511437a95a71e194b9e41e85970f160e140e082851be257640ef873927ea3bba770d399244e100c409851b2b795946422939923b620f41c292270b2e126493584cb107a165c24c878b070a3b1423096512672146c7705399a2fe20f441f884503820a5c1428df103d24e6499c88411fd24b9c93a5399acc6097442093790b2e41ba8edd1db108e3c949cc93fb10854fce18093f29de73bcc77c92eea3b721149cc8f2523b6033cb3e90b31ee65ddc8948843052e40dab3ed1db1e4a559c9cc5129a7323c944219777102644a4b3e88450536530a8edd1db108958c629286852099476e9cc88431e4a5ddc8ed96312f863c92b18c83d0b2e58c4afe91d51b624c528edd7771e4a4e644218813225259f4422829b29870394a615777a732489c422524b939e492a8afd22710893c964218f25245e4e64746939922be5ddc422883d0b624122bbbc845244e4e62998d331043d4bbe61b92ef1085457e8af8844adab5294b6a515fa2be5a34792515fa7323a348af524ba4964c2cbbb515f90860cb48af91db1e4a0a449cc917327323efc0ee81e12b5d3efe8af8ded1086476c9cc8f250522037cb1c8fbf19ba210a7dfcfbf2232071c8819035263945ce9aa81d5050645cc9e9930903aa210c9aa832d10264ee406f95af206a4c72984d309107a0e14378922527723a84b4a5309a7ae4c24b1c95af1bf658ecb5b53b983aa0a0c9e992bf107a0e1437885971f16210c148922505ce360475096931e261a4c75393b920da37ecb5790bca63b5abc4218283257e0124131931d042209c4a0c919f014642f27dfc83d0b2e0e1437892251b023efc34895fb2d65476e9cc80d12732457c4218f2523b60a4442381d9065a0bfc41e83850b2e506c08d914b1e4637c4aeb90591d4e56bc421910f058a596a8edd3991d1a476c0ea8f2505064f4c8af93990a363d14421935517962da44e790cf154247fc8798a531c9e479c86e883d0b2e2edc4f18ef9201a30dc632917315be536c9428f3724f2522453490c52eee039406f9639227a56bc89990352c762fcc02494cf1c522df2bbbcaa1139e294c7278aa9107a5ddc6948fe4a57f0bfc19e92bea4f32edc5b489cf219e2a848ff90f314a6393c8f390dd10864e6479291db22e62b7ca6d92851e6e31948af828303aa3d145e58ef9186e204c66e8bf324f240c4be095312f8e43ac8da8ab524724cd4a6492d729be3fd49b58d4ea61358e441e8597261134a6694939e9cb33a3ca3a51db98ca2edc5b489cf219e2a848ff90f314a6393c8f390dd23b62b7ca6d92851e6e457c6f68bf310863c949cc8ef9201a30dc9aa8f4503aa0a0c66e927922a63ce45be95312f8e43ac55a92392992537c5df9523266a4b5c7fa8e5521963fec62e91ef18764c6485b8e590506278cad78049210e29ecab18a6901ee03d4a515279a7323c94421935500d656babc3d44501be40d266ed35522663374ad751dba732457c6f680dd00e25a12a92d5251a52476cbc38e5aad0b07541418fe92d095e1e52989cf2f0e49e27f2caa1139e294c7278aa9107a492c7f29776a2bf21149139398acdf10e41c6966ea50707049419438a0930384b1c9048aba32edc5df88472ba2457c4098bf2a1073eec84194292cd63564b8954458c26183c12e4f25a7323a349cc8f25288a211c9f6883cad7f3564a14544590864e64a228f2503d20a0cb5f83f70642211414b90d7277a4f8c9c7941d22961ff42d8911927ea4894175883d070a165c78e95c11c0235847a78fbb085210acb938e7f290d5116422939901a23c9441e93ed27313c96422939901a23c949cc88432d7e20f42cb8385108e0a5c0ef941b22964464141929f288a211c14b81df289a0a0c790941b2296046c08c83211b023c4ca3a822d0452090c887933b25924c9481652658b2e0e14141929f045e5114a3a8eeead7f489c4224f25908a4e6479280df2d7e20f48739264ad7f4e640689399244e5afc4218f252a0a39c41c285972c12475428d977f204e184471d8fad23d939c691391d5070a165cb04913901be0a5cad393b900823efc88c81c9220639c47d74fbf8de248946c08d771f7e177c9bb4f259e4a4e64746883c9e4b4e6406896bf23aa4e64913851b2a0a165c37883851f1644e482a87f31e4a489c28d95a7223d3c96bbf861107fe345c7868edd0b1216cc2d48f24ad7f4e6406896beaa4b294c4e797451542393c5548abd107a278ca928ce9261a4e7ca568cef2f36396aa92c9cf2e8a2a847278aa9157a5492b5fc83d10860cb49cc92272d7e37ec1ff83fb1dca037c873950f2d065ebc8148dd3033644e46e397171ec657dca508ea72cb53b969cc92272d7e0ffc1fd8e812b4e146c3f98a532a0a2edc5b489cf219e2a848ff90f31c9e479c86e93c5250a3cdc55a9399244e100c5f98f4518ca278c61b94352a6243ac91c8ee518aa315ca5987811fda391c8088fe101c22b7a7f0c84318ae315416c8b7d188e2da4a6494df177e3f8487c4ee5976e4f14a988b69139e433c55091ff21e6393c8f390dd250a3cdc55a83ff07f63b942018bf31e8a311c74c97b3177e445435294df08f614f4a64857115bd5afea829399244e146c88f55d1976e2efc87595d12d7d3c3641e8597070a1064a178f6b227211d47868d4d2b9557466f68bf32ba1))) (q (q (ReplayFast.packedGroup 6 0x530493a4d5b8792153c6ad4e1d907a0e142d092f72372575c70e966528ee3e0c6cd919d1ea2372ab0fd43f2c3e4f42a6cc50b107e46cca1a95bcaeaf21140ef96632836210cbab96c929b20354b9cc8410b5e5ce2a6cc27f03825aaca1f961f26f25362b64d6c91079382e859912f212e1ff47055757908a598c41f91b3286a1414bab4ed787863b5ab77d6ef107947e637d86a72c8140565648acb202a47e42b19288ad4b42dcb5255239e8a548a875cf4521d5598eb31884505464bc2718d1b51c6233c2a30c77128c15436a869428acc7598cb098845218e45f415696632336543c89f519b908a45fc0e090c722fa0abc156903503be490c8cd8e2f107e0c948ed860f25d25b6c8b7572fae5e2112845c78521155c568a19584a18f598c71790c72e2a4bcc0688844a5e721146ca8ef10a364bcc3fe83350506476c38895a72e9a077c192883f22fe5c7c23e85af2dbe4e849fb94412cfe5da46cc955505f2554c6ea8df9040208140b48d04ae2b21148638e2f2cc60344b8a4d9583be0abc15694dd28cb440c01d956eae2b476c388883f22fe5c7c8a9806b00de5c547d38feb2dbe1aa477450c7908a598c06891db2cc638bc6f686e7108a20fc8bf851b0c1e5b6c8639464adf316bc23e879d1b3151963ce87110fe611f42d796d128c9431e732950f227d5c56a8797149f0b16bc20186e72ed212647c290c70b5e100c37383850f165da42cb94c72df23e149878d9b2312372ab0bc4e308ce1264b0b56f989c65be2b5fc4372d7d38beb31955110894e6642093a1244e45fab31d663108a4e641518e2ea73320f48ed95e723b63e64623883d2732165c63288452cc62da44e790cf154247fc8798a531c9e479c86e8aa9070a2edc192941b03be45f4a5b8c3521660ab415787fd1b2a29a4ba2945b16fa40348728f3725ba2fcc87795a307fe0fec75b86f5215d568e8ed93992cc645f485994b70ffa4b74422832503be0ab4157883d0b2e40d4ad186f529a9568e8ed883d0f160e1420c8eef045e51d2877cbcb1e7e3d1455a90ef157a54c4ad1926129fd3ade41e878b1dde3adc2eb9692a4c349848ac52dd907a165c3c583850dce100c96e860f298e5b6ca4e8d652242119c6b7972120e9516eb31884527320c940ef917d055a0abca5b87fd03823cfc92191db107a2114a1a81c10f16441cbd89048ab3320f43c58385298e566477791210bc2516c6b44d95a96e1ff48be90b3107a165c8ed878b070a1264762926b08c2365441e84990b2e50d4b85962e9b2b381c3ce84c5274e35a42f9872b1b223bbc6e786f5220657fab17c83d0f160e14b1785e11b294dceaf3883c99e343c491d5399a7322112943c2ad24e94e6619288412cc642647f482ad24e9598e41e96630b2e4e648ed8845250e555cad38cf126e61bd40ef8ef1055a0abcb0d95fea6e71c4441e878b070a531c20d95991dde44842f08fbb08ce35bc9b9916299e3598c422928719e2381ca87804d05065c54037902e99e3598c42292872b4e476c0ef883d0b2e1e2c1c281c1050a4fd420c841b00820a14a87832506760134b8a8cf100de40bc993883f01523e82b7dcd492df53e867d0939ca50f21140ef96632732476c9438f532cc64a1c42281df2732476c7a782a325e13d3e2d8851b107a165c3c583850fe63d3c78e4f539ea60a8c9784f53907a4a4c2d883f70a36165c3c583851ea61c44a8c87f31a3e371c7ad8e0b08fe3b841418f7d0f4e1ed4a028f0b21063564044808b1b9641a4280966e9e3b1fcc38881c10b620fdc28d85970f160e1413f970b1e3a531cacc8fbb2242501478d87a7258a4c048a65287908a598c9cc928705464bc2ae9d5d325014a1e28d8c65108a077c61a95a70fe64a1c68f91db107a1e2c8248bf314a64f14af38bb72a622da45be93f1139e433c55091ff21e6393c8f390dd250a4034aca8f99188e278c55a85971e8a43ac7708adf2d22532453494df177e548c87890f5266a504462e91eb23fa30ec98c9011a16e52aeac3956329564042824c6e70c1e3c32770c28300e2511478686f50dce4d1a943d1db107a21140e081df050a4fd4ad3851b0b2e1e2c1c292870382077ca1f933926014a1eb48883f2b564a1ca6e96731fb54a1e2cb851b2d225c4441f5755a44e299a8fecc471f3247f2808caa114a62ad4808883d2eaa4a1ab31c845244e20f441f884122fe070486481df2cc601c48cd91db20121fcc23e860f2db64b84bd890259d5a49529ced39d02763a9c8125399908a20f49cc8ee1244e16c48244ee1852e4e648ed883d0f160e1491385971dc259440ef96cb2aae5f1ca2087fd0dea1c44ad3841b2c7e3bbca6396fd22c21784b908dcaabc3146c41e85970f160e146bb95d90e6e1ce439684612c7e4a04af086f50de63804407955f0b52597c73c8db52eca3b32b28c83d23b60c849cc9651244e3b8497395e7176e278c52989cf14d25d149778adf2496537c5df93c52a620a5cb6581df16d22df49f890cf154247fc8798e4f23ce4374942900d2b2a2ad45f98f9919f23d1490e8335188e43aca91933518ca37cc87a8fbd06420a5c41e91db2bce5b2c0ef92270f1608bc9328613038e4cc401d95ae9f7b2f2c9b5942318ba47ac62c8c4b187a3ef485f95872ac629ec53e8ce919da4c4c07f8e9d2cad4bbe8ed9399052e20f49138ee125ce) (ReplayFast.packedGroup 6 0x34bc41f85af225a11f43ce8f31101e1ecc3d5880924b6400c3b285510a965962798d2eb2c46598cbab8d2f107e44b4a3785af2c1a597c5f981df18ca141442188450b263cc4700947d0c264d1a798c8431f32311c8068b7d16d22ad44e790cf2cc6405c86997571a5e52a4860971921ba439441f92e92d92299c61a92eb0af2126456f8a5529b65d149f895951e6234bc41f879d08fa210c7cc8c47201a2df461a8b691c1655b49388bf323d25ba48d34f31a34e278c80392f4acbf1b5c3689752a25b211415192f0a8df588cbab96630a0a210c975856f07f60ffc2bb946f225a51bcb31975703be210c422965f28963cc2b2fd6632eae211442185932f7620fa896d527225e4cb42fb940d107e4a047fe912d224a175c8e78e852cbe36b43c986fb0d4636acb20546fac4640345be8ab5139e433cb31901721a62da497597570af62b7c72690e507ee278c2018bf30aee0ffc1fd856f03be31942828c351086211469790af050620fca5490c12e32536c9f8959528de100cb5886131a5e20fc2bb82a31e620cdc3da8ed106324f9c9459280a8df311cac58f99225e1e748d3946f25ea3fb48c5528b8bf24a2ab11d7572cc6141442188450b260704b118285266e20fca8b96c90b5e400479c92af01aa5daab11c8432cc65d5c42294351a5e20fcb6485932c4658e406a8d8aac4734bc41f96232c7254fa800d63925194cde2c997baa68f077c2c98d2f268e54fc41f5757aeae2114a0a9336aeaf2114b319757108658e4b775009a2c2372ababd3d910894cdeb319337108a4bacbab87ab0f662104aa8883d0b420e1423290092e4258e4847533790824cdc309860f28f9463e6b0918ea66f4cdc800883d070a598c2d0884529f24bacbab87ab0f6e210468f91b300e20a0c0f4883f2cd6356c76e8e7f0c561e746d5883f0b421eac3d987b70f4e390c6e5920329a20e3c83d84ab2332193c22383c31b5e57c299bc84529f2210407480eb1b25463e8c78dcaa00355444224e43adda390aa7cc8432cc653e4aa888449cdf0f347379000aeaf21149f197572cc653e44215757aaa22112a7cc83d1be25bba732cf9f28514bae9758e6529f220f4bab95a7266d5d5e97597571cca598c41f8d2f29f220f489288452b4e347c9c051c3a2725bcc38f91c2ade744e48a28dc6a7033ae4ac991391b8e3ff49c056f1a1fa5bc2bbdc5110b5e483aa25d0fd25d2514c769944b1b2153e6a7c92eb2cc639942c9921b2ef553e641f80d11089399673294f92cc65bcc42296c910865e0442054f9a9f25bce73292eb2cc6142c42296f3241e38149bc957d207e58e49af56f3a5d65bcc3f997572cc635bc2858e65108207a4a9b9551108954de41e85a1070a01c414194452a6e45246ad5537908201c423e879d1cfe5d4c85491bd1e2249446e551498dea1b9c8a454ed870a16843f9850b0de253b46ad92511b954d7e9af9208a5fb0f542a792fcade7211415192f09adf46cc4225255907a349c69192550f1635ba7ddc6571cfe3eecb794e65907e46cc42256ff8ff611f42d796fea5d721149f192eb10863994a9b9526a8f71e742fb8d211e0a4ba4ba98dcb28f63864389912f0d3e1a649f29281231951ee3ce85f71a425d4c8908dcb258a1a7470c52ff81aa4bfa732d663107e399442288430b265eea718cc351c62210a975d2eb27c62112975d6631cca34bc41f92e925d6184c307860d2d6251f4a3d52ebacc63994bab81e9139e34bca5490cf218220fc421884525d65c1c5db8f3118ca3e646238c3521b62f2c8068b7d16d248dc73281e92cc634bc41f8843108a4ba49a386e72db60c948b7523795be39348728f3729b64fc491b973917e55c1e8a79718a68f0a0c0388d2f107e1e74974947d268e072437a96db22de080c109955d0a0a5c1c23e85af24bd4baeb318e651a5e20fc4218f0525d24bac309860f0c1a4f94a3e9570a5d7598c7328d2f14ce273c42197572bce2954ba2883f03d221147988c651f32311cb648c35219e52a486090db201a2df45b492eb2cc634bc41f884301aa5b22975cadf1c9a43949758593079a210c78297610fce1794378879d25d20fdca27947b0e264cba975c9e3200e403ca6d93f12b2a4bac961820d1e7d4bae97a973925d545be7988f3f22dd513e2c983f72e1a513c8d1949c9ccb399442090d71089399642196631cca20f46f896ee9fdf2f2c7a28fee9ccb554442252eb97e6469a9edd3db28854bfeb1c92fea003177c8005007939e52a48c594bd13f227dc985844320255366697883eaeaf2114b31975729b2401c422975725d62114a1a96630b265364b648e6501aa4f3a732d66329b25b2442280d5108a5d5c732966303be0704a6c82851cea3c14a1a859327ea4f44287961f1f064abc8f2914306f64e048c48ff71bfa358426891210a4e134c26393df1c9242cc6e590970bde4eaab0fc28503823ce4037806b1f4e399a975d2eb1085401e9ff96c925d6210a732c1c125863994b8d8f3f040657faa6cc8452cc620fca6c91b3286a144480354d9908a20fcb31941b108646cc2c997baaeaf21140e081df2cc65d5c285828527ea5364b0f954321923e94b3181c10a160a14b0f80d52a853e9641e96c90b420e144218ed71f4a0a5c18f87fd1e4e3e0c6ad96650082083c20c8ff70daa4d8c6e3922d240658e4aed5665a6a2)) (q (ReplayFast.packedGroup 6 0x525c3738eed107a16841c28ed725b239dc423850b25c23c9c9c4d389108d3bb67768844a18b431480352d9908220fc0708844a92f2104422949700e205e496c903ea92f525c5708b69139e433c85a97572b1e430486d8e4d2d9230dc41e902b070a16845298841108a319474a90b317e6598c73b8847156a5c6428587f529b64bf49428fb116fa403403893f1236656545339745297a4bd45b894df2f063d2c85a9757107a525c73b88470fea142c2d08e950e3a424c6f4920907b64662849d0b51cee2114bab883d1082525c8d9847d108e1bc428587f525fa49dc8498e6e9e972edc8758bbf2472548c99a8f4b232653acb5289e31e86561c8d59591188e4c2c7958fa9065a58e47c993d71e2645246c04e6f9cde372a7d8c84127422112a4bc841108a525c0388fb1299a4b64a05549797962b845b489cf219e42d4bab958f2182436c72696c9186e20f481583850b42294c420884518ca3a545f996631cee211c55a97190a16536c942949710824e84422549796fa40349f8959500e246cc1418a672e8a52f497a8b7129be547c77b9239266a3d2c981890d292e4dac4f195870de256446ad930b1a864accbb78c470e8e4e446c78f38aeaf210406a8844a16b20fc8d988449d2b21044228e9502f201c481f92d980e253348ab9275026a4b6274ace95216a40345be8ae116d2273c86797571dc6563c86090db1c9a439441e902b070a16845298c65108a453c61b8bf32cc6210473b8847156a5c6428587f500e2536c9db92fd23664fc45db8a672b2a54c4ba290eb297a48e497a94df177e548c99a8f4b2d4a45c43ce85f729d611f4ac389e30ed23a94ac8930b1e5653849128f0922923cb274ac84510823a540bc8071050603a48ab903f04ba04d4ab74e95979642d48068b7d15c22da44e790cf2eae3b8cac790c121b63934872883d0b42294c6328845229e30dc5f98e77108e5c642858e9529b64fc4aca8f5b13c646cc53397452c564bd45b894df2a3e3bdc91c93351e964dac3f987dd23aa45d48298d571a72466490494ec9eb7211c2de879d1eb63ff48934ee39dda2112893c50b24b615442a5920f224e39fc3f98ee3072e3d94b568381087241ec385842d09e2460a85ac841216a2112babc83f236621128a7d14f2d923bb4422514f9082453c41f4e03908e1f6470156639086598cb648eed1089598e41f91b31089453e07180cd2ddd39de73b914f2cc65d5c9758fc72c324f74a8894992e0a1ecc90584731da95c16b3192eb2eae453c73b8fc727ba5444b829498aa2334bc0f49511101e1ecc3d58845282a407a9eece77052e21127e3d14f2cc65d5c2c992eb107e3f1c42293dd283e1ecc3d5972127d2034442253e9907a0e142329639211d507ea0f93e91ced507eb31883f2eae3f1c89292eb229e49344228d2f0a0a5edc2b7941f1a3e3a349c0883ca83f3f1ca0f8e76ad9745d4b0853ddacc64bac8a78e772eae49344228e8d107a4f7419c96caa7bb34bc28287fb1bd25edc1ed856f1d3e4f7468f91c2a49b2114bd481c1060658e441e95d708ca49327e3ce77052e2112906c5050a9a11d49064e77acc6453c73b88432cc6077c8a7846925d642cc42282a30ee242247e387fd28c139de898917ca31f44fc4224d9b9b36463a8a7d6632eae4bac422914f1cee506c73a8da51a3e3ae47b396ed229d3d9e7b3883f224a4e04746883c9ceb5d5cad3941a9b4b21140e092eb28365d5c4099663229e39dc2c994351d72369441f84a90b5e41bc13f8f389b4b50d40e088f510260a5c06883032b5620f4ada912b2dca3a7c9218dd32de5506e422941b229d39de69793e3101e1ecc3d59415203f20fc28285af203e07a41908e76a03f5be4ad38ff108fa1e741c0838f0aa2152c6b494e9203e3694944922a9ccf5b240e09799050a490c9fa819b235e399aaabd181095254fa8a7d6632eae164c9758843229e555c40787b30f56202487e95a71cea341c422946f03be5d8a683cd070bee0f0c73292c49ceb598cbab88451086164cbdd883eaaaf51bcb82914f1086555ca3788452cc6077c73a8f3f23265d5ca6990b3055e0ab481a94eb2c3637fc7af8fad28f65e8c1418f3ca8f74ba4782947b1b9618347fe97031c324f941e1869b0d4240f279fd6632eae2114421883f0b265eeaa69d46f108a5c14bab84032d620abcbab8dfb03be440ca698f3f042642baaabd46f2e0a210cb31975728de2114975914f03be555c78281c1050a4fd4a2182af055a50e4aad90351016204436992af2e6242cc19d8f3f009a080c10982412aba4b1c6e686ab27ca3dd2733d7312589555ebab88432cc621142c997bb107d453ea378843108a598cbab859325d634bc41f914f2aae3c14733880f0f661eac40495a71a3e36441e194291f3e5c8c9624e6783d251bc19d88451cce5c6c7e182ad2586080c105956f2bfd555ea3795571089453eb3188432eae34bc41f81e928de0cec42292eb03825c2ca21914f101e1ecc3d588092e624b1cb9d514fa8de07a48a7546f9086598cbab946f225a3cc4a93883f224a588c87e93812c21588ea3796631e625d5c89688432a4e20fc8929623228a4cb4422917d21664a9c6ca5623ac46598c89688431e62549c41f975725d6449428287fb0ada4644b1688451b2a45f2798c84505464bc2896d46f2eae598c282884325d6) (ReplayFast.packedGroup 6 0x373c06c913f28ba3eac10a9440ac2320fcaf596109fbf39dc42392d924fe3f7c83087110fe64b1c2c98d2f2c2a20fc407945308fa5e3c97490030be65894940968aa58f4b1cb0e883d25b2034470352c796d2273cb0e8e7720c24b647ef92c71d565874068883c9d572f2c7a290cf14aa393c86090db1542479c86e8f9715be536c9428847107a07543f98283155211f453397451d562dc4886945121d2319495a85af038240643888f99188e146c5f9944122a601bc7748c351eaa46d4bc28bb7242219dc33c8217042a538c8a194bf0282562a755caa12f3e3aacac152c7ac3a20f4068883e9d571c446748ced1d1e3aac0d292c70ede51a2830d2d92c3a0a0c7ef81d520c239dca32883d2532211c697883f28a64ba42d787d90b26146c95a920f0f3a402c7f5925b214a3554296824b1b8e3ff470c85f31a425e9a809ca55139e299cba2883f1c9e20f480394bd13c65c348095299a0320a0c0ea9299227d4186b0e883d28ca4b648308e06ac2f01c479c5465ac3a4b8c41e527f8fa21e2493f4fdf9fbe549cb0e883d01a220fa7efd61d107a4b6473b884725c63f7ca2590611c0d3f7eb0e883d20c220fa6e2d79926b93ba60e097992052490c73196df033646bc7744e67a052399abe2cf052f895b6688182912db20bac05e832d2cfe3714731910f05863f7a75ac8470fe21c443eb866d1e7558760ea828325b21e2c1c2961d1bf6358c75a9464ac3b075414192d92c3a12642cb96170f1639dc42396f300e216bc76f546583aa5ac49408dd128c9488e911926b0996381a971c28503820bf497156f3870a098ca2297a4ac3b20fcb0e96f31796273c867883f14d248f486090db16d25bc456f8e4d25b234bc55091e729b64a14af38bb71e6e3d148748aa90b2e2fcc73b884714a65d1485c9531236a4cd46f98c651f321c443f994231cee4b64b788adf2de62f2c41f8d2f139e433c534923d15422aa4af390b917e63d1486091e729b62edca9891b5266a436c5b48e4d250a3cdc8748df31f3231945299745050607549e9828303aa20fc5f99011156a2af46e494df26d647147fa8e5521963fec62e937d187630d49aa80df28ca406aa11cc4728464daca6f979f249633a467689e307ee566437a8f552cae30d285cc28325b21e2c2cb8e77108e070475d90b90e221fcca3096e72bab1e2c1c28eef0836531c7b585e10c8618fc6e587670e56458285cc83f070a56ca75dc597070a37ec1fd83ff1d763adab79c83f01a25bca830c1d505060bfc97180cb28c94b8e79c967f00d601bc9a056f39cee4b64b7896f318ca211c3fa851b2bce07547a290fd15be20fc3c5838517e650ac38895190bee4a048bb92e32de6579c5db96f115be273c867883f14d248f48608e77108e4b64a158aa123ce536ca988a532e8a1e2c87e81d50a361fd438895190bee45dc4f1924b29be2efca9190db16d239345be900d21ca3cdc8758bf3266a37cc5b892811f324fc41c28c651e8a0a0c2cb817f009a404462395d120c230d485b832d2f8e561c94f926521723bbc20c95d51cb14b8ea928c471e1a037ca324f0d83aa0a0c94f8eef1e1a3c4c9719786a02320fc06f9602a2ef4a041c2929322ed549655a8a5314d2273cba289e32c562af4af38bb7219e20fc91e90c121b62da47268b7d201a439479b979529b654c4875952529be2efca9193351be6404483056f3ade639dc96c96f1108e43f43fa883f0f16165c1c29343101e2024a1a95b32e16495420d94c7293a1c442fb8f9f0c8656828bbc709108e371c76983d922ee5ccc82986ad1f8a092ca3a82210dea3bbab79c0d1107d5a4e87e87110f16165c1c2969308c24a04b798ffd0c9218ecbdc9448a6874d0c2cb95d3108e146c9a18f7aab670a140e08f3900d656cc0ee921f27ea59cab78c0e1107d50aea1596f0aa4b2a844f18a692a4a20fa96cc84525b2210474d80e122fd3a6e74d883d1c3a4b648ed93991fba39dc42391b324a2210496c93991d3620f48ed8fe90f163f8c789921f24e949463f9847d25c249448124e1da44e20fa7eec78b0bae3f726b5c90b2089487e0ee921ea91f4034a975399a5b24e644224e9b908203544224e93a66a37cca11d4231d2546b641e92e10b421bfc30792f7241239fc8d68ef5119e17c474d8dc7291e35ac7ec4eed907a3c9c23e83850b4221143fa850b25fa4bdc33f8eed1c3a20f43fa850b25fa42ccb0596390a5e14cc92d9413211d387670e879f1c56126c8c492091b9617bc3af8d9f1b3a4f82715ce811c553bb6422829105fa387642286e703823872862c9cf14ce431296cd2d91dda0134a4b96630c1e1b9c4208e77108e4ffc41e85a1070a3b5c902879d25c23c9c6e39627050601c42f994f325f2348432897510c3a3b1a902c845240a20fa9ffd3ff25b142e64f18ce921713bb6a4b96630c1e4b6473b88470e0a4ffc41e8eed107e498c9194eed908a03844205663a5b2525cb3188411dda3b2442280e9263d3b26373883d10823b24020884526a2429c93a52338dce16841c28ed724653bb642080d510894b66a4b86e71cee211c28592d91dda20f42d083851bca3b5c81f880d2982183c9708edd08fa3c9c3ce96271d02371c2e98d851d0e348485a954aa983525c776883d108a598c9a8903f070a168437388410db6106402094c124e942d62d69364a07f)))) (q (q (q (ReplayFast.packedGroup 6 0x3f8c373860f2db6210442288470fa21f2c485904d101a4e8406a9639107a4f5490a83851d5a419a7f1ce83216659fcada9275107a3f8c789921ea743183c2d68ecd01aa52d441e56b9ad7221049d08844ad7345fc9138844a5b320fc91388449cef211473b92d92d723c94b5393bb108e204c201851127a24ce406a883ca5434a8442356b9ad4e4eec96c8e77108e146c40996b9080616bc8a856b9a5b25a9c9dd883d0b2e5ae2b53c83f25b24eec73b88470a365c429ddd3bb2d4e4b2c3ce8e77108e4b64bb88809101e4ba47ef8f250a22164c6878d2f050607543f985af08fa3974888966b288a53a46cc97711a1e0a0c0ea8e77108e4b647ef8f252d4e4eec2d78e5d222234bc97480d52d320fdc1fd85772556451c6c48fad1ffd5a66965900d16fa273c8678fdf1e4a4b646878d2f2952430486d8b6915be3934872828303aa39dc42396a72ee24eec2c98e5d2222098ca228c470fe63d145e58c651012203c9748511186e2fccb48953f2d321294809884305d614443ee80bd04220854937960b20ed404e5db90131e6e403c9094d999b325dec7f896d126ca1ebc38f8e810a965d4c7b7966d0786368ca14501394ce273c52a974529521e748039013297a278c6eb954ea9d30e048e094e90aee48aa888c5af0b2612a48374e5d83aa4ad4141884305224d548528e5d00d644fa687d6a70f3a4b649748e77108e3f7c7928d0f22223b4c71583fb25f555062fb87f110860bac3ce8d752a8202f476156998b265a647cd8381071e197483d84ef28b1343e73b88470fe23f7c42193bb05d64b64b5392e91e4a1444148847d1a1e3f7c421950f2775343ea8b8e811a1e0b547618ea71cd646ec76996f51abd4eee73b884725b23f7c79285932d4e20f41c284992c321e74bb88511277634bc14181d52ea24eec0ea96a725b239dc42392b505063f7c7928d2f107a3c9c24c83852c321e74bb88809101e14442c990a52606075414184990a22164c2d796c11e7249f413153038fe616bc23e93031d9e53447f896d12d82388c7d68551288a098cb358efb2562080c1008f7f089a4a04b1e57518b5e11f49818ecf2d82388c7d694452cd64ac4ba892031cfe3c448de53bb9cee211c96c8fdf1e4a4b2cb5396ffa5d220f47938ed32c3214442c985af2d8253acb7f966d1d723a049dd8d90acdb0fec9408e8127773ff491651d5a3aa58246c84e5d9e72098c102820304023974ab7527d83aa0a0c421829124fa0134852820504060804ab793bb05a659b40b98cf301d23ddaa87c0d32a1d5d76bae89f6aee339dc96c8fdf1e4a5a9cbb888470a2216bc97f5771ad4e1e74bb892d91cee211c7ef8f250a22164c41e9619070a12647938283256a07543f985af1c1a52248ad94d1287a4524a799281288a356c7bf550faa1e5b62bb8d2d92d4e4ba473b8fdf1e4a34bc76c80d1108e14442c9883d070a126479397711da61c74740904325020f0c3ea87cf1bea10643769502a36f1d2437d91b6ad4f20fc06896a69e77211c3f8838527021a0c306922d1e76473c7428dcb0f9e1e4c37d8f8920f611144294edd908e3ae4bd68d1927015a9e41e8385107e3f7c79292d91a5e4b2c73b88470a224494ac996a71bf60fec1ff8ffd2f5a203c404856f05060754b58966b1dba47e40ea97c7107d47e6a0691f91d095a9e73b884725b24b2c41e96a718ca3f7c7929593107e34bc2fb9125188e1fd480b8a69139e294cba290cf247a430486d900d16fa164c61b8bf316d23ae48ba93811ffa2edc68c86832b6e1c742e997ad2aea203c40487cf2e025c3480790dd21ca3cdc78c92411f76278c86193452a62385c41e8fdf1e4a20fc96c91251cee211c69793811ba6543cad74e17a3562ad45df8e171cb6537a7ddc5f70b2648347dd93fca48329ec53e92412b9e140c94494c69e333e347f687931e315c364e7962b297a278cb8695cead4f39dc4238fdf1e4a4b6441f8d2f0fea20f41c292cb0a22164c42182912d4e203c404908d07f60ffc2b785771f8a20fc96c908d07f65a9c2bb83ff1cee211c17f8fdf10860a447928d2f0fea20f41c28593018a5b5c9db85f72b263a049408ed31c364804aed93bb238e0b1c7d480432c52075467e4fc5a32217dcac98e81281a5edc9408ffd1da655d4900922d1f8a1f3caed8dcb1a7e3e2437d8e84aba35e0c7a295d0a76f4b6417f8fdf10860a447928d2f1cee211c28893b72bf6575c0e397aea11b3f7c79292d9107e34bc73b88471d7220f41c2859301c217dcac98ffd226e3a046e38ed32aea423429b8539083218946f89058a26f164c25091371d3e3b7a949cd2f2e1a1c24949920d1a695a9e7ef8e771e4a4b6441f8d2f107a5a9c1fd83ff2f595a9e96c8e771fbe3c9441f88470a22447ab80c3850b26315462b969928b21e0c3c097011cfe5a9c6e55141a436450476f52939a5e20f46f89293070a0fdc2c982ff0522575c89596e51aee3a7c6e38ffd1f765582965ce77108e4b647ef8f250b26070496585af050a3ce4254906eac2f16bc0e085110b2620f4b608f38a59720fc965883f1cee4b647ef8843108e585cbe0806b00de037c9ae56179cee4b647ef8f25107e07041429617107a211c6978511257641841fd97aca0c3211c28892bb107e34bc75c97ac9f5707049a89242a8bb211c42180bd2a7214449a690b31d02) (ReplayFast.packedGroup 6 0x319488c97752b1a30d4a6f82eb1bb5500e1009402a783211c0ea914b286e01bcb6987fd0232537415693c128823c1c55a811b1ad22b7c1418f4517e62f2c86790f3283a5b540d38fdb186a0804bcb804f008a021c040929d13c627dc7f98aa923ce5cac55e93b108fa49229d8d0cf23fe2da472692851e6e29a49d897851f993aee73b91d323b6509c4228d691d76381c749978f0be603449114e93a3a63aec70394271cee50bc4228d6915be0a0c0ea8bf30fe63a4c08c811b22960c141859437206a51040378d0d267617e46329119111e5ec2749d42f1e8a2f2c75d8bb71cee474c8ed9427108a35a456f89cf219e2a848798e0714d248f48f394db2a6246d4554900d16fa47fc5b48e4d21ca3cdc8748f99188e2fcc6328e9326d6537c0688ddb83aa20f452997451bb65e7c55e8ce919da2ad4747814729cd35a60b081112d093aeea1391db0e22474c93f942f0506075473b941d0fe63aec97492b50f3a5e3c23e85af0bf217cc31f86370c8a35a46f38235047a3e7cbdc8147049639ac8dd96f9250235446d9950c9d77476ca138845107e1c443f9946101a2474c8ed9427108a0704141883d1d76165cb7395d4a84f2114a178e7705060754a13811922960cdca6e944119c234346725427a84e50fc8e98e8d1c0d50feb4691d30fe650fc8ed8e77283a20f41c2878b2d264afc53485af08fa3d84b29849920be5b4477f52bfa85e476c41e95e71e8a2f2c5db9427287e2b7c4e790cf154243cc5298e4f23ce536ca9891b5201a47fc5b48e4d16fa439479b90e917e64cd46f98aa91cee5a4c55a8abd23a6381ca8c878b070a31940ea8f99257e0a0cb46927f2e8a376ca6f936b2f924714a038ff52b0e39548658ffb18ba4df461d8c3526aa0cb4bc3956323b6579c3c591d319d233b48fa8d772cad558ea5c95631ca6278c56497cb1e2a04b40958d77202a50c48425427a87e474c73b81c1283a509c0e0827f03aa097467a806f2682577c88c883d244a0e14ad95427907e16bca13543f908a39dc8e981610222044c88181d5050609728e9d1d322fe489c42251d39cee2104088811323a60754a1f54079796501aa17d42f1cee50748ed96b921fa593408a84030b5e5da441e9527274656d470353a3a7462112a17c845107e476cb5c90fd255e39dca0e93b5021e1fec0689049880620f43c59048ab6b21141518e770c1e0bfc20186e722960344b1c95b5107a165ca1757a9ae5e0c1cbd456a9ad524d6470350fda1fa476ca938d6d108a39dc8a581df2d7243f42d792d923b6507497494410dea509c7039359107a0e142cb976907f63adaa13c845284e4b8cbb4883ca1fb211487e8db70bee39dc6b687fb107e4b6456f914b17e65ae40ef8c6528820344bd8c6f516d220fc4e790cf14d248f473b8aa121e6479cb958b7d27e247fc7269285201a56548a5810f156a2aa455e91db107a294c1c285970f16579ca8c97b12e8a3bbc5db92811bb6523c2f094c70836537c8758bbf2a464cd46f9923b0bc220f43c5830b0e2249546e58d4922c249ac39597272b4148ee91d8c350e4658fca3090089aef1bd41c285972f624a047b54db7907e0bfc6b682a31cee452c08d96b923b6077c6db967f223246e46e9883d244a0e142cb8d7724d65764230928128821bd4777841b298e5bea87ece771ada476cb5c8119229643f43fd883f03be50d492182ad22ee0a149fa83850b2e1e2c6f88eef2e5e57646bb87212ba945deaef883ca1fb35b441f91db21fa5aa441e50fd870a1e2cad94d6da5b25ae48ed88471ada381c87e91772916488a8bbc8451ada5ae470380d122ed40560ea8ac915964054096812f02aa36d46f08df92ebd45de6b6900d16fa273c8678aa123fe2da496c8adf1c9a439487996b91c0e29a491e91e729b64fc4aca884723b643f43fa8bf31cee507441e8a53070a165c3c588452bce5d1463291771ada40345be89cf219e2a848ff8b6925b22b7c72690e521e65ae47038a69247a479ca6d93f12b2a476c41e95e715522edc5299745291e43ac4238e7718ca21143fa8bf31e1a184c0e481c71f722ad455e8ddb29be2efca9193351be65d0c4f18f9929562114b1c95e0a95730d496b8ff51caa432c7fd8c5d23de30eca5596a49e1b5ae46b68e07108e20f442291db21fa1fd4a8c92811e1a211473b810b2c053c360ea878b070a5104bd88f0ca2ef311c92a8f9922ee54644f1928124962dc4a6f8f4503aa0a0cae895252de630d4086810b2c3601bc19690292bc257a425091390336443c76983db2e6608ac10f55e1908e43f441e878b0b2e1fd4aec95e10e6e07b480557438f16165c1c28e77283a0fdc2d897432d7e475c8d456938216580a6b6d6b923b64b6473b941d1ada16bc422969325c6549ab49c83d286a5da26b6d1db2d7235b4422969301a220fab49c8450382211c3fa871128c220f4b49859707f65b9caea4d6d908a20fc8ed92e3107a0e143c595b31089522e0688844a44720f41c285970f161264762922329163b7a8bbc5f7108e1fc438890fd107a0e142cb878b03aa45dc24f8d6d1e994b6673b8111108a5ae40b09684ad732114b5c922722fd35ae4238d6b20995ae673b941d23b6210408a96b9108a0444089903925b2489c7f1521f908a0bf4152921f2cfe3c4c8bc883c9fc7211c3fa867f108a210487e952705fa)) (q (ReplayFast.packedGroup 6 0x2104a1a8e77248601c48af884523264e1444c811d023e440c6ff8f5f1f5a517a9c2d1d322be4e14a1a9243108201c4a7588470fe2311c73b941d25fa3d0c727515fa2be20fa9c2d435270a474c41e85a1070a210403892431cee2114baa96c9232650b444c811d023e440c6ff8f5f1f5a517aa16c83d108e3c9c3ce87f1283a4bf4a16953b241237a423293910b5a16fc26783db1d8a1df47fe8e8aa85b210c4208071285a4d541418f3903924742baac845244e20fa745c7911d15393ea1a8bb715c2273c867938514a6393c8608845107a40acbaa900f29b654c48e996c9186e31948068b7d16d2436c72690e51e6e490c42388411cee507497a87f529be4bf45df91ab17e649dc8d65385908203544225243908a490c9c2883c9de74cd47798842a487210473b810903aa2edc5708841286a40345be91d316d2273c8678ab5202e434c72690e51e6e490c5298e4f21825e54a6d93f11c4a5b24815884500e20a0c8a4944518ca5d5497a94df177e5b0c5f9884723a616841c294351cee507476b92e11e4e1fcc3ce93891d02371c7548d5b0da2597c7a08f0927215d5672794bd2eaa5d12712c83f244e2112921d385108950d6a1a924323a620f48ba8dfb1c4a5844aee96ab108958467128e77022a2102712d24323a6211ca1a883d108a3894aee9611050a585a9b1c84726c658da712d24323a650d441e828b1082211442391751bf639dca0e81c11c4a37dcadc5435a86a21148e9979d2302034441f96390b2654fc0e093daa86b490ca1a884723a65e7442291811d6a550cb34883e9d6b070475a945ca86b50d48e9979d108a07040f494430b2634bc8c0883f2c7254faa1ad1d3108e50d442291812f3a34bc41f97992486474c42387dd1a5e20fca9c884328a649bc8055435a3a65e748c08d2f107e362cb1c8844af3b46044205243908a490c41e91d32f3a21042c98e77283a50d4b48883f2f523aecad58faa9d773aecbce9243107a5ea43738841286a0a5c1c291d30b2639dca0e81c1249a35ec420524d907e0c0c92695bd2bae1b5c6cd57a9a486210c8e996ef1be220f2921d79d1082490cbd481c123a6164c73b941d0b5e4004af957a99d76490c73b97a9107d490ebce924323a658e46c5524381a220fabcecebb022a39daa6cc8412a86536275dcebb10865e7473b8d011f555e6642091d304fe585c9a881c12f32490abcec84723a639dca0e979d102656a40af8e76ab5358e4ad4579d908239dc0848841108e5e7433f86e71d76210c8e98e77283a5b3c77680d510813bb641e83850b4237dc7768418ad9f5b3c41f579d908e474cbce84031026164c697883f26f65422bcecebb108621049a88e772f3a474275dcebb1c06474a75dc9cf219e3aeca5490c121b62da473b8847107e4dcc971904915be39343888f99188e474c93f96c914ce2fcc3ec81c1176e5074a1a93d118ca203cb248bcb1e8a075413f9153253e33d4b98806f256a371461a908908d62954ba2900723a639dca0e84a91bdd401e4f19007201e536c9428f3721d23d548da978525064bd2b24c8471cee4124a0e91d3286a4f4440787110b2649fc3ec81c12c921fc4be281ed1b9a0decaf282852f8214d49fa8cf52e62399c844504982c2454a971cebb107e474c97196c8a6e7070492b88409d77474c91385932f75474e42291d323b639dc75d884726e607a4824917f2da720fc3ce884708fa045442085af01b258e4b6991470c8e5a5a824d1d323b603449b951d3908a39dc75d8847022a474c8ed8841209220fc7c2883d22fe046ca5291d31cee3aec423810f022a2104824942f112e0764a2a91db107e1e745db89cf219e2a848ff8b6915be393487994a923ce5cac9428f3717963e14a19978521da2dc4632847d1e8a38c45e98bbf2a56437c9bd94baa94b52948c750499d76211c73b81151082474c824880b102203447ee5049a3a639dca0e913c9fbb474c8ed883d1fba474c3078e771d76211c08a8841021e476c41e9049296a3dac3f693c91d993aee4228ebb2db645fc8e98e77283a5c427b5d1d30806183c37391db070a165c3c58f6a9d772114b6d922722fd5b6e8e996db1d7639dc0af8813080650749ba56db9082476c8e98ebb108a39dc08481150dce507430796db1d06474c307884123b6211473b8111022640e4373921f24e93a0e38887f308fa3a0cbc887d10f9616fc9d04ebb908a20fc75d91d31cee5074b884ebb908a489c41f52838216051c94151d3a3b6474c4228ebb2bce20f47038e772782211c08791d32f1e16bca13847d0f3a476c422914b03d2046475d95e7107a1bc4a0e8f332e5e537403782ad2da647843fe85ed0c7e191c7f896d12db635ca703c0d11c0d35ce6b98dcaaf1f476c75d95e7108a20f4068883ea783476c75d95e7107a474c42293c101a2381a9e0d3c1284e476c3888ebb0de2474ca178e77283a1fcc0ea978f0bf218fcb6d96f9028e4a6a9e0d1db1d76579c41e884501a220fa75dd1db284e2114a178e77283a07541418ebb108e046408d914b286e5374a20806f055a4f04534879d26f211f48f085f928064cea9e0d42f1e8a2f2c5db900d139e433c55091ff16d239dc8e991db284e21146b48adf1c9a311c7cc8ebb108e452c9e08b7d21ca3cdc8748e07023253741568bf321e648f455491e72e5654c48da93351be6) (ReplayFast.packedGroup 6 0x39dc8e990172f7620fc423884522620a4417f8e8d107a119483281c9038e3ee2832d065237248d2bddc8451cee405c08794352f7633ec8af94a923a65bfc4234cfb9cee52a480b97bb108e457c6f691d325d25f141418cfa9d87210c17587f11d863a9c05a8e6b22063b4c6e78e812dea371abddd7bb108e39dc0879016af77211480b8e772f7607240e38fb8af7720fcbdd884301a2457ca548ded1cee5b946818299206a0a0c79c56e5a2be20f41c294a91bda39dc88c92251a02039473194410dea5b948e9915f0b265db2b72d15f23a620f41c294a91bda164cb7296b12f495eee8af91d3107e164cbdd56e58c263ff488c92252dc9405e422915f2952405ca2585af23a6164c73b941d247e184c307860d2a2e450c9469436a47f457ca1a94a9289616bc8e98e77283a48fc2fb940d0d4e3bd2a25d44b107a20fc7079381202e07647a38297063e39dc449914b2bae52a4932915ea897034441f4e0fa2be474c41f85932f76210a9c0c83f202e52a48e9915f286a569c68f91252702034441e5017908a211c8af94352952405c9748e0f23a6512c42182910fea39dca0e879d08fa545c74096ff24520bac16a8ec31d4e58848dd8ed32deb5bd470d94eea02f211480b969b1079405ea1a900d16fa2da48e99017139e433c55a90d3107e29a491e90c12f2a437487294a9108e1fd48af8e77283a21146978a53285630dc76e8adf29b64fc4aca8eb907f64aec40788090aee15bc8c897b7188e44942fb9593281a58ac7fe8c572a16473c8db86529d7350d48068b7d16d2474c80b89cf219e2ad4869883f14d248f4860979521ba439476e8adf29b64fc4aca915f108e52a44228d2f285630dc52997451bda2fcc75c96cb1afe31945db953125762024b8692f529be2efcb8094a922be50d44238ded17e6273c867883f14d248f486097951dba2b7ca6d91d30fea5b2c5db95311cee50744228d2f14a65d146bf942b108630dc8068b7d16d2405c55a90d321ba43949f895951d72164c63292bb10125c3497a94df177e548c99a90eb24723be4ac9929325ae3ff44f18ff5226e39547408dc71da6432caba922d1ff61f3c62e924123de30ecb5295872b223fb4b3c8f8cae03311c892970123555ede8e994a9108e1fd473b941d2322457c1ff83fb286a50ac42183850b260a442fb95931d025edca0692811ffa3b4caba8e1b240248b43e795db1b9634fc9c38f88ac5750d48e989cf2e8a457c1fb89e32c564bd4a6f8b6916e25e0ca548c651bf6211c6f68bf3156a164c8d58bc103aa0a0cae895871ac651141e68ea30fba5974ac895f52eb959e63c3877709ee196cb3c570da952457c8e98e77283a273ca5e962b2e1a29ec53e89e31bbe3e1c2d885512b2d4aeea54915f23a639dca0e92bb2f593b768af94a923a63b741fd83ff0af65eb276ec83f2952211c3fa915f286a474c73b941d224a4e0476e871d0ae6203c40497b723223cea697c0d1107d3ceea068f3aa95352a473b810f23a6457c697883f1f225b2442194a9063e50d40ec8e77283a20f42c985af2d821264b0c922f23a6457c6978e77107e3e4441e94a9283a164c2d796c10932569c999815b26ad48be917879d08fa0a0c8e096892c0e42543fe8ff12da23f4c8ce97530bda42a4af7875ea95352a442391d322be34bc41f8f91107a12642c98e770b5e41bcb8a54a9a3a6457c69788471f2220f441f933917e639dca1a88452d9231948068b7d16d2273c86794a92182436c8158a6714a65d14a5e900f21ba439467b93f12b2a0e145e585931e8a43a46b48b7129be438477b8ef317a62efc79391d5176d35a641f883d205652a45338a532e8a52f497a8d6915bd3e4673b8f91021e474c5b48e77286a457c7c889cf219e34bca54960d2f964d3c80690c121b63ed486e928516fa4fc4aca949b2866507441f85af230e537ca8f8b712f063bdc87f88430ffa34bc41f8df3283a1eac4228d1f243653d468d96709be75f4442250ffa83a34bc41f85af230e1ff45e590ff176e2efc7f78bd31be65dec42297d12b1a3d145e5946318ca38c2ac6cc652b19518e697883f108a0a8c08a954328c55836b068e77021e3e42b06d1d322be34bc73b8f91107e2114b068e77022a3e42b06d60d1a5e20fc2c9914b2d6212a4a9f560da2be16bca1a91d308065834b2f973899f704340858cfb206a440c79c571582864cca7c8c8471f225c548e9915f1a5e20fcaa188451cee0a0c80596b12d7607247dc500b9f22474c8af8d2f107e164c254953eae2b211c8e9915f1a5e20fc7c892e90b265c548e9943522be34bc41f88471f2221149748feb0b5e39dca0e847d0fe65b44805884305d6550c2c982911c9a184cb5891409c9b474ca1a915f1a5e20fc4238f91108a4ba47f585af1cee507423e87f32da2402c421829105d62f2c7a2900d16fa273c86794a92182436c5b48adf1c9a4394bca94db27e256548748c65009e550c0ea879d17e60a0c89390a513c6431497a8b7129be438477b8ef317a62efc5db80bd2e915c56b8a83fb095254fab8ac83f0f3a3a0473e9714a017211c3f9847d0f3a1f643888f0520163554b128ffd2e1d3e468af815f1ced4cce41f847d0b5e1e7499982831f223eb4885515f9cee210408a915f2486474c41e91751bf6211442387dd1cee4d8c42081112d09457e90d8840a487))) (q (q (ReplayFast.packedGroup 6 0x44f689e9687107d44f6b47883d227a12642c984032a1144f6422883f2d1e141489e56ef907a5bbc24f8ed6ad1f39dc720968f108a554446e85932d1e5a1caab883ead1f5a3c7208e76ad1f5a3c73b93491c4e20fc77595ab22f62114b1c8843108220f4a8c90cb108a48949a48e772efa493c6e98f5c9daf20f48658ed71a295a3e8bd8841269239dc4228e27107e06cc40980e5252a0c94b4795ab1cc2446415695af00764b4c11790ca9c4f45ec8b4883c9ebb077c7ae517ba2f6405e4229349064a045407580e91cc23fa499f517ba2f64d2480b8e270f4e1ed43db88071e4e20f47139391269239dc42281b3236220f471387b721961fc423590170b424bf473b88451ed2500297ed2fd08fa4cacad2947ea2f745ec41f5681ad02432a793c83d1e4e432c3f8846b0b42211473b922522d63b143b5876d06f20dfc8908fcf0aca359c6ae8e73203a3d62713d0172692045441e85a11cee2114865884301c20a5c1748e270ff620fca04937b0f3a03ac074977d1b2e51e47ec8e092b36372c88287b706764bf280bd34921661eccab45257908239dc42281b324ad4d2642393490a22432c3f88e77108a06cc80b966710864d447cb9737107e4b449a488470a2239dc80b8f972e6e20fc89e8844a5a3037c96857378b2639dcb9b903b1bf653c27cbd3492196211c73b9017108a3e5c97b9724a693210473b8f0110895c9642390cb108a5c9473b93492dc642cc3888dcd22254fae4229109108255cc41f93eb22d220f4282930710262374b4f88432fa21ff47f8852b2aad5a7eb4f9109108255cc41f93eb25aa4c1c40981d904e644ec0e49294a60f442442095732e7220fab9bd7371081491692293072a5d38267048cff1cc155163ce847d0b5e1414aa290fb10225232835c841102641aa7facff52b923952884c273108a03a48848fe9220544268ab9108a80303ac074940124e958d60269634acab595493a50fba1f6467296ac79d0c1e4b5423e85050b5e1ff4b4b8ff12da2461c2f685510a96372cba98f8f0ed6422a68acd1523c94266b518e809c9311cc3b884e31c915696b1c8844a7231dc49c84d41a1961bfc2fb8d412b4a0f0ca0750cb908a432c4209099108e38f440994d923b64a8434486870a3644f4bc44e3d908a5f0c73b50cb9cee3c0442255c9ab92432a84cce77213238f4a2a96449c7b38f4bd0883f294e507408a884126f6100c2cb953ca94f211484c883f2f424f8c99c94a69c7b38f473b90991cda591271ec83d1cee211484c82972f4220fc71e92f1022a33ac42084030b5e4542978c84521320a5c73b883d25e238f2736c845037239da84cd099108a39dc08c811b1cda5084156978ca79b4f3478b905ca8435084422909929020454bd08841283a5c42a10d0991cee211408c811b1cda5e34a109099112e076484a88451cee046408d8e6d032e445c1149004a84342644228e770232046c7369421055a5e32a10d099022a2104a4097a110865084422911b1cee046408d8e6d2b1244649109694a843426442294811cee046408d8e6d28420ab4bc65421908a20f473b8119023639b4a105481908a5e8484c811b022a2104201883f0b5e5074bb4883d22a2210c67582ad29014546a0e881322a133ae4228e77022a2104201941d107e16bcbb4883d0232046c7368ceb272a07bc6c596d322fd42664228e770372211484c82ad055e5e3473b5099864a426478197a1108a3c1c28d9710a8ab39dc0dc88449e0f489c4225589a84239da781cf0303b20c9442197a1108a20fcac494a7267212647839455213242ccb195589a5e2210ab19c83f0b5e11f43ce96332b1217ccaa454a7908239dc7808844a5e320fc422883d2aa216bc23e8f032f421e7497890b305461d742f99549294e211441e9551107e1e74151847d21661d742f995490b5e5e84201881322a1529e78384a92b114bc641f879d1e060c944228e7725e2529c77890991a3206cc38888132b0a450c8bf868925593e8e06888449f17210c88d95191f16165c20186e31f46371c6968d171ac21a54421927328c2372a7c5c59708061b8c1bf8f8b214234f47d14da1a61e36846e354a783b20c9441f8e771de24e5482092f12dbe1c44ac24fd78be644d2bd0ce772f86211282ed05d2f423f5ca534f038ffa1fcc781548d8e025232ad2d5a50c9a351c6a54db99b72370ca544d199a32347473e55c998ba57227facc651fe958c6b188846a71b4e3442050e799be439a80ec5152039345668c8d149ed307947b45047908e1f2c3f590469f47503c7d154a99ce61b7c36e57bba27e211280bc8132f86211276bc5a1070a1b9c76b4e779cee405c08797bb2952474c8af8e77108e37b4422906525d25864be29541108e211489896190f3a35d4be284730fe217dc6808e6322063b0c6e7878323b1398e06c8e632cfe0b2c887903505060972832d065107a0e14a1a88472952474c8af85931cee5074a9c934d2c123a02a1acbb7286a40345be8b69139e433c41f8a69247a430486d97bb20ca20f48fa8a532e8a52f480790dd21ca405c73b810915be536c9f89595021a52a48af8847108a042c88191d3026604c42c98e8d0fe20e1492a8c37188e31948988d231a4e3d0c6f68bf31bb254c48d58bbf29be051490689e31c7e27e479581d521ce427469b8fb8a0cb20fc06888449d1b) (ReplayFast.packedGroup 6 0x77c139913b2886338c01f81df229655ba82dd05b21c61cd49fc4ce399c6077c192811922d136f66de8dbf1b7134ce69996f6a6734ce442356a3ad46211ab13d627108d45a68b4933eab4f1c4442355078fa2211a699c71f108d45a64229169288645f46995169a2d2510c1399506a2d345a4674883ca2d345a441f95a71a66510aad3c8410a3616bcad38813229945f6674917d244e146c41e92db2ae61fccb5080e11ad64ecc06f91029ad735ac343868926295a8602f82832d4155ce8be95731f4e33a441e88432922567c070941501be4b047ce93f31082146c409938b271a439c02f8283009a3884af490292a4258d4689925d277e39a419680bb2bf23e54684559fab3e03840ea9573154233a45298e5121e6278c72291e715be536c86a8ab5232e20f49138fa722fa4b6c28d914d0b5e29a4a9993cd26c2017c95296b510865254a62941d186e49745e58dc1037209d489d4dc196d237047258bb72ee633b47a292452b860674a5c91b528ce5f048788e5316fa561ca579457216e42fc7f78f3525ad567e8be92db22fa3e9c674883d2b3e494a96bd2d7290a3fd2725c83d0a36453430785a90b661fcc3398e4b0dc2415482286f90f9a214c3488dbaa4bb3e9c8be92db244e210c33f925d065a1bfc33f87f3248e4b3c12585f72af24262a0ed3b3283a071cad7541d80be0a0cb50517d908e45f48a5941d04e644ea8bed17d108e4f8c4218ce9107a1e2c88d941d213e5464192904121660ab41578fcb22ce36846e6803f2ab9368642393e31086427c7d38ce9107a3684ac08fd4a2fb50744238273064a00fc110917d108e5074139914b227545f68be94b7055a0abc116822722ce384cad8541d83d2211a7d3cfa7283a455c987851b27c54c3e8b48840a2af210c7d386d50db2455c423916910821044987827303be51ac8b251579f4e09cc28d884101d2455c8e8913a9f4f3e9c3fe8dfb0fe6211c0f48f21055e0a0c9d991032d413e9e36d86d51f4e413467491090db61b547d3904d108e3a0401f86db0daa3e9c6b5884302ce4eb4b3b4e819082103c2088e80a213211c41e9109259a21042078e80acef37ec14191d12d413e9e8b4884104e6077c9d9913b0392071c7d395a72ced344614196a099d333a406a88409a27344c688971c99d30754674827322763fac4238ce901a220fc97f825903924fac6858feb2d19342e3ce92c11a164ecc7d38f2123c21ff42f9975aa7d7034423e883e9fd7034441f92ff25823faa97fd2ff0a364bfca0e804f04b60964674884727d642ac9549102a5ff034441f92c10b5e1e74027825b04b233a497f8dcf038e44fa97fd2ff2b8e496c68c87f31aba44d48a1871f1d21571e41f879d0392211c68595c722063e9c6e88fd723c14bfeb4680d1107e16bc409851b25fd59ee42388132cf6211aa21d169288533a667490cb23b60354a218847276a4abcb518ee6a55f476c95790ca99d303544204ced99da33a4b5e528f8cfe211ab3dc67f2cf53f563c58fd4a2cb45949475169a21221147808e76af835f044225573aae645a2be0d7c10a365c42be0c2852f8237ec42281c11e715f0642297c10a36447abe0c8452f82017cb218e76a5b7204c91353ad82224eb28e8c1c9038e47448818e21006e4b6a9c6c84110264e328edd16923b555ce88495731081510e420944322d25aa441e8df11fce569c2cb8edf22fe211473b851b2e2254b28bfc5af107d3f9e422968d2887211473b952d22d2510c4208fe722fe20fc4228e77267216bc835883d2dba3ecc1568f5ca88707a48b48fe722fe211473b81b91082510c41f91db04de0c94990806f00d63e9c99f92952cee50743fe8197235e11f42d793a72ed25b7c41e4fe7908a39dc420916923b63f9cb2295eb01a6559c15695291bb9559eab38e76abd745a48ed88411fce59143eb88451cee20f4af58d1f273654b2b22c1e91cee2114a968fe7108239dc42281b92c8a3e8c41e90cb28e61fec8b491db1cee3e2c859912f22fa3c846e694cb04663dc29cdd16923b6432cb51939a9fcf39dc422952d21963f9c6f688409fcf077c1928fe7108a39dc0dc826f055a0abcaff4fe7a2fa3c8408c8e7704de21140dc90cb045e3f9c88351699cee21148b481b91c6545a6422916927b2100caa853d9a2d221149ec954322d244f406a8844aa87211c06a9542a27b44f49ec879d219621042c9951727b2550c9f7912527b2550c420916921963c1497b9527226a374c79753efa7de210aa8bd5172a7e5ce4252880b1a823ff4aa24f2f908a3cbc09297baa24b21049ec913d0f3a432c37f85f7224a183c32553d9a2d22114068883ea2d345a44228f011ced4fbe42281d927dd45a641e9169107e21049ec883f27f6210cb778840a7b3211442385112e214fee9fd8e76a27b211489e93d9227a495c89e884126920c944228e771c72390486596391ed211f43fd854f07aa15042859016ac7358e48904e39908638e405b80eb1b25405e89e901710813da689e8841269221147b48ef1250e2102b1cc83d108a1684720963924d1448689e8e4110824d2441e884521964484b4787fb2722372c2f797292ad15a3e8908e4126922114b478e770366432c3f887110fb236348b5852923623924b404e41908a20fc89e80e1108144f689e8e411ced44f689e88450806164cb4796392a11)) (q (ReplayFast.packedGroup 3 0x211467381112ca955de73b805f1cee2104abb917d107e4ce441e8ce9108945f673b917d108939de73b88452f862114ad3883f244e432cb2691daab4f569c42088451e0239daad3c8451cee06e413781d52b4e56eca2055a7a3b6569c8659443108a58c476c8e7b251e33a4201967b1a665a8ca079047107a541cb138dbd0b2e12643978efb20b539ee4228e77037207541379440a887510c73d567ba88659ea823d443208d58c6a219630a673510c99c4d33a88634cab26d4432c995a8ea2196a2ac4f510cb13528fa8864a3aad3d4432b4d541ea219506ab7756eca21c845288609cc89d8cdf19c20724aff513ba886) (ReplayFast.packedGroup 0 0x73b957700ba3fa46738e77108a440c6884ce79cee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4800000a00000800000200000000400000008a000000020080080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4800000a00000800000200000000400000008a000000020080080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800000a00000800000200000000400000008a000000020080080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 43, 53, 85, 87, 91, 122, 157, 183, 205, 207, 231, 234] 0x4800000a00000800000200000000400000008a000000020080080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
