import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xcbd9031e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19222424809)) (.fork (leaf 0x1762744d81b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf83ee)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4888f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x128820)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x17e2dc578a7)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11562326a)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca31452865)) (.fork (leaf 0x14624c41803) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12589a)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xde19c27847)) (.fork (leaf 0x17e2844f81f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10ae0e41a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023fc70881)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf25dd256)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xbcd722e2)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13a8c4)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1dc33837) (leaf 0x140850))) (.fork (.fork (leaf 0xce12423843) (leaf 0x123816)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x153876))) (.fork (.fork (leaf 0x10915f) (leaf 0x105e04262)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224446889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeadce252)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11a804)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x11c63126e)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x15a2744688b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdfdb836e)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba3344e88d)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x110619430)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x6b056)) (.fork (leaf 0x1722644b889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfadee25c)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc4581300)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x10a16f) (leaf 0x12be50278)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ea1d432855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x122814)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xba1540e815)) (.fork (leaf 0x1422744d81d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x102dfe3fa)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63cc69873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe75c738c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235c6a8d3)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11862926c)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1922a444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdd5b324a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x20238440861)) (.fork (leaf 0x17e27c4781f) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x10de14266)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x4e01c)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12d8aa)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x13b8c6)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea39471865)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd212422809) (leaf 0x124818)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x620bc1682b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x108e0a264)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee5d53a8)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb7d68236)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x139842)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2744680d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be35c4f897)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1358ba)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12f82e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x10b13d) (leaf 0xc7d8830e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x12fe5827a)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 2 2 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 5 (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1d439855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcdd94242)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xda1341680d)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x101dfc260)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4688b1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe65c5388)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ea3946a8c5)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x116e2626c)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15224444809) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdc5b124a)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2b3))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10ce12266)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf45e1258)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x11d88a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x125e44274)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 33 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xd55a3246)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x15a29416825)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x154878))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x107607262)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a22c448889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x106151) (leaf 0xecdd2254)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb5d64234)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x11e635270)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2744888d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe0dba372)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de33c5788f)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11161b434)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22644a889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfbdf03de)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xc658523e)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x12de54278)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 31 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd1d9c244)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x152874))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x103e003fe)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14224447889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1298a2)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb1d5c2b6)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11a62d26e)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13623c45883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xdedb624c)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023e440879)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x134838)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x5a034)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf8dea25a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc2d7e23c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x129e4c276)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3b472865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd8daa248)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1be2844f89b) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619431823) (leaf 0x109e0c416)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2744a893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf05d9256)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb9d6c236)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x12263d272)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e2444788b) (leaf 0x1458da))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe3dc024e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f636c5d89b)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11462126a)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x18620c21803)) (.fork (leaf 0x1b627c4e89b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfedf63ea)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc9d8c240)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13e8cc)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21d439855) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x121892)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xba1340e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x150870))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x130830)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4778e9)) (.fork (leaf 0x15e27c4788b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe5dc4250)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f63cc5d8b3)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13683c)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18628c41803) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdbdb024a)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xba16c2684b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1338b6)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c470881)) (.fork (leaf 0x16a2744a815) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12c8a8)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xbdd742e6)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x125643274)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 33 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d6394718a3)) (.fork (leaf 0x106a0b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd45a1246)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x14227c1081f)) (.fork (leaf 0x1ba2744681d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x10c15f) (leaf 0x106605262)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12a824)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb4d62234)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1388c0)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe05b9370)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x17e2bc4f88f)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110e1a432)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x79072)) (.fork (leaf 0x1422644a889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfb5ef3dc)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11f80e)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x12ce52278)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc39837) (leaf 0x13766727e))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd0d9a244)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1035ff3fc)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x11218f) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe7dc838e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xb0d5a2b2)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13783e)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f63b4758cb)) (.fork (leaf 0x13623445883) (leaf 0x143856))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12681c)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xee1cc33863)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bf))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10e615266)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xf7de825a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11e80c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x128e4a276)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca38c52865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x141852))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd7da8248)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4d897) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10960b414)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12b826)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb8d6a236)) (leaf 0x1101a7)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12163b272)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3ac668ad)) (.fork (leaf 0x10e18d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x14227c4e89b)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x113e2026a)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x12620c09803)) (.fork (leaf 0x13e2744d88b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfe5f525e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x120810)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x130e5a27a)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ea1d439865) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xced96242)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1422744d895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1025fd3f8)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e27c4780f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xe6dc638a)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1a233c668cb)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11762744c)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239464869)) (.fork (leaf 0x15226444809) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdcdb224a)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x10d613266)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf55e3258)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbfd782ee)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x126e46274)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d2394718a5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd5da4346)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x132834)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x112a23)) (.fork (leaf 0x13625449883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb615429843) (leaf 0xeddd4254)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb6d66234)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11f637270)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x12789e)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba3544e895)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x111e1c436)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x640a813024043084)) (.fork (leaf 0x1b22844c889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfcdf225c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc758723e)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13d8ca)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 31 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 21 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd259d338)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1318b2)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe9dcc252)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb2d5e2ba)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x105169) (leaf 0x11b62f26e)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13a2444688b) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdf5b736c)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023fc4087f)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10fe18268)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5d03a)) (.fork (leaf 0x13225c4a889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12e82c)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc357f2fc)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x13c848)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(bitC h 51 0 2 (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da39462865)) (.fork (leaf 0x14622c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd9dac248)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xda19426845)) (.fork (leaf 0x17e2844f897) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10a60d418)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16a2744c895) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf15db256)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbbd702de)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12363f272)) (leaf 0x1ee37c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2444788b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe45c124e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1da394568a5)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x114e2226a)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1322240c809)) (.fork (leaf 0x1762744d88b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xff5f73ec)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xcad8e240)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13365f27c)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 32 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21d439865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x10ca17) (leaf 0x121812)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1005f93f0)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1288a0)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1722dc5a8b3)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x115623444)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18624c41803) (leaf 0x142854))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdb5af24a)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xa213c2684b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x133836)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023e470881)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12c828)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xbd5732e4)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x124e42274)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 33 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x123896)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1422741081d)) (.fork (leaf 0x13a2544681d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x10aa13) (leaf 0x105e04406)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a224446889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xeb5cf252)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb4561234)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x138840)) (leaf 0x1ea35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19a2744688b) (leaf 0x146685286))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe05b924c)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1da3345688d)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x110e1a268)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x73066)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfb5ef25c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc4d82302)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x12c651278)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 21 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc39867) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x122894)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x13a2540e815)) (.fork (leaf 0x13a26c4a81d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1035ff260)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x14785e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe7dc8250)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63cc758e3)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x118e2a26c)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3b47586b)) (.fork (leaf 0x11e23445883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdd5b3364)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xea1cc32863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x10de14426)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf75e725a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x128649276)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x124898)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1622b41882d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10960b264)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13a2644a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xeedd63aa)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb8569236)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1398c2)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe2dbe37a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee35c5b897)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x11361f26a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x11620c05803)) (.fork (leaf 0x13e2744d893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12f8ae)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc8589310)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13065927a)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xce595242)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x10f19b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1025fd260)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe6dc6250)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be35c678c7)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11762726c)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19224444809) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdc5b1360)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xba16c2a853)) (.fork (leaf 0x13e25c4781f) (leaf 0x2b5))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x10ce12422)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x85)) (.fork (leaf 0x16e27c4c897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf4de2258)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xbf57723a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x126645274)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 26 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 33 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac71863)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x107147) (leaf 0xd5da4246)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10760740c)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x340580a012223846010) (leaf 0x149862))) (.fork (.fork (leaf 0x10c151) (leaf 0xed5d3254)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb6565234)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x11ee36270)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x148689288))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12781e)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x17a2d44e895)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x111e1c268)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2402803004003004)) (.fork (leaf 0x1722844c889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfc5f13e0)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc6d8623e)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x13d84a)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 24 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c4f85f)) (.fork (leaf 0xee1cc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd1d9c336)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422744a81d) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x131832)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16224447889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe95cb252)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xb255d2b8)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x11ae2e26e)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145683286))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xdf5b724c)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023f44087d)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xea19422825) (leaf 0x1348b8)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf95eb25a)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12a64d276)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 20 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da394628a5)) (.fork (leaf 0x12622c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd95ab248)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x20230440841)) (.fork (leaf 0x14227c4d81f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10a60d264)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf0dda256)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xba56d236)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x122e3e272)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23bc758af)) (.fork (leaf 0x15e2444788b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17a2d4568a5)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114621440)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x12222408809)) (.fork (leaf 0x1762744d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xff5f725e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xca58d240)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x132e5e27c)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1d439865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xcd593242)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1308b0)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023c4748b1)) (.fork (leaf 0x19e27c4788b) (leaf 0x14685c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe65c5250)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba354668c5)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1368bc)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13224444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdbdb035e)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbe16c2784b)) (.fork (leaf 0x13e26c4781f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10c611266)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x20238460881)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf3de0258)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x11d80a)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x125643484)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 33 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xd4da2246)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xda19416825)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x106e06262)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x12a8a4)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb5563234)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x11de34270)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15a2744888d) (leaf 0x144858))) (.fork (.fork (leaf 0xda17426845) (leaf 0xe0dba24c)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1be33c4f88f)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11161b268)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2102202402803004)) (.fork (leaf 0x1722644a889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfbdf025c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11f88e)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12d653278)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1dc39867) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd159b244)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x13e25c0f817)) (.fork (leaf 0x13a26c4681d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x103e00260)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x129822)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xb155b2b4)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1378be)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1f63b47586b)) (.fork (leaf 0x19623445883) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x12689c)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c440871)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10e615428)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c868))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf85e925a)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x12964b276)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239452865)) (.fork (leaf 0x1021fc3785f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd85a9248)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227c4d88f) (leaf 0x15687c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x109e0c264)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16a2744a893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12b8a6)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb956b236)) (leaf 0x1111a7)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x121e3c272)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da394668ad)) (.fork (leaf 0x10f18d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe35bf37c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x17e2ec4f89b)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x113e2043e)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4e89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfedf625e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x120890)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13165b27a)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d432855) (leaf 0x13666527e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xcf597242)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x420740c815)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x102dfe260)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe75c7250)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de3ac678cb)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x117e2826c)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1d239454869)) (.fork (leaf 0x19226444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdcdb2362)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2b9))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x10d613424)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x87)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf5de4258)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xc05792f0)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13b846)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 26 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239471865)) (.fork (leaf 0xf61cc3585b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd65a5348)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xee19c1b827)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1328b4)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16626c49883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee5d5254)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11b806)) (leaf 0x34c3985b0ae15029c43026)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11fe38270)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2744680d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe25bd24e)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3545a895)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x13583a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22e44c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfcdf23e2)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0xc758730c)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x12f65727a)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 31 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 36 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd2d9e33a)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1422744681d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x10815f) (leaf 0x105603262)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14224446889) (leaf 0x148860))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea5cd252)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb355f2bc)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x11be3026e)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19a2444688b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xdfdb824c)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x17a2b44e88d)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110619268)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x6a054)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12e8ac)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc3d802fe)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13c8c8)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da39452865)) (.fork (leaf 0x18622c41803) (leaf 0x13f677282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12581a)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xea1942a845)) (.fork (leaf 0x17e2844f88f) (leaf 0x15787e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10ae0e264)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2744c895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf1ddc256)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xbc5712e0)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13a844)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe45c1380)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3945a8a5)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114e22442)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xffdf825e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xcb58f240)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13365f4bc)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9aa121c24b048513861e783d10bd5137e099837689bb0a542ca858e832b065446b44db8d1613663b8876b04d9132629688d0898b0cfc25ac41b07e9107e20f88ab11b512ae3e984aa89670bf417184af85720aec13344ad85621ebc255c7d704d912a629888d08487090c133441d91b6106c04081d281db106c20e867481d703ac076826a894f228c44b83fc894b1e3c3c98268886f130c21b82fd11a10ac646f87ab046e1eba156c2b1055a099a15bc24508790ad615b82b504cd128e14b829d04d512866a38d5687d30fa45de449f87d22eea24ec3e91771126e1f48bb689330fa45da42ef85de2b3a24bc2ef159912561778aca89270bbc564449185de2b1a09bc1371581123e09b8abe88f704dc55e4473826e2aea22cc13715710ca61948aa288af0ca4550445586522a7a229c329153911461948a9a889f002c549444d873628ea225c39b147111261cd8a36888f0e6c51a4445864e286219cc3391411110e19c8a0686db0db44fd439d86da27e217bc9eb073a0bdc4ee4441873a276221fc8cb08e508a6466822880af233402b4437898e130c21b443d85ea0b8a21dc8d70be625a42f8443791a200f405c44278bee16642eb44258ae215cc47843e9976200045d943e7954a168455341918322235a1f2c07900e90f8e138805d04f10ee646a85d712be17521d6ca1114260dce26288d8866f13644704329952e0a5454c4137956a2adc09ac1350b5a236c09b88e2826b235c09a88e286332a944948aa685df2b0c1548ac485db140446e42d595062a0452a892314ad031e53580c68017002c53e8a6b05be002c1c1839b14fa0b545158a3b149a002c1cd832714fa0b5453f8a6314ca295452b8a4914720eb451442df947e248452042d594d6288448b8a2280170ee4176839b147a0e0c5178373143e0ce4507833705be0bbc18c832905aa002c6aa8d53133d002e00589ac85ab0b544dd43298652271218cc31913a50bbe17789e285bf0b7c4f94337866e2802176c39b07060c9c19c836d14a2294c5208a3b145628b45118a1b141227ec1f182f705da276c4ee89d7139604844e443e393d6279c2a143b987360e0c1938a6714d2295452b839f149a28ec51683ad943228444898a12873f295c52a8a3f123a29021cec39d138e0a244e4439d85da272a1cdca31054e28ca1c1c32706e62872193c38307360c9c17b82ed13da27bc4f389db13ba275c4e5811f13910e6e1b689fc87070ce4505437386e60db419b89fe86e70ce4506436d93ea000c4fb433994060a2c502433785be0c9c4f842df85de0b7c4f042ef86320bbc4e8431986520c644e1432986520cdc6a98d5113390cde00589aa86530b544dc432785be0bdc4ef42df85de0b7c4e742ef86320bbc4e0431986320c9c6a88d4f13350c9e00589a886330b544db42f785be0bb44e642df85de0b7c4df42ef85de0bdc6a78d4d13310bde00589a685df0b544da42ed85be26f417682ef1a9635244ca42ef8016268a176c2d513610b7e16f82ed1a9a352c4cb42ed8016269216fc9b305ab23344d7400b91922682004c00912ba002a169c00912b6002a167c00912b2002a164c00912ae002a155c00912a2002a003c0091276002a002c0051202001a154c00511fe001a153c00511fa001a001c00511f6001a000c00111f2000a14ac00111ee000a145c00111ea000a144c00111e6000a136c8cf119623b2135c8cd119223aa134c8cb119e23a2133c8c9119a239a132c8bd0015098e443800a84c31c6c003425b8e32001a12bc717000d08de3898006846b1c3c00342338e1a001a118c70b000d08be3848006845b1bac001421b8dd2000a10bc6e70005084e370800a841f1b7c005420b8dba002a104c6db0015081e2e58006840b172400342018b8e001a0fbc5c5000d07c62e1800683df170400341e38b7e001a0efc5bd000d07762dd8006839f163400141cb8b16000a0e3c5870005070e2778006838313b400341bf89d6001a0c2c4e9000d05fe273800682fb1394003416989c6001a0b3c4e1000d059626f800682c31374003415f895a000a0aec4a9000d056e25380068293129400341478946001a0a2c4a1000d050e24f800682831274003413f8936001a09ec499000d04ee24b80068273115c001412188aa000a08fc4530005044600384510009043e003844f000903f6003844d000903ee003844b000903e60038449000903de0038447000903d600184430001039e001844100010396001843f0001038e001843d00010386001843b0001037e21b800881bb0f9400440d586520022069c3270011033611a8004818b08cc00240c384620012058c22f000902b611680048123082c000408f840e0022046c2050011022e0a4800481130514002408782860012042c1410009020e088800080ef043c000407381220012038c08f000901be046800480db022c002406981120012033c08700090196042800480c701cc000406180de000202fc06900090176031800480b70184002405580be0012027c05d0009011e02d8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x238a0a5c2a90295064e0c988d682f305e446a417382e62352035c00300d505be0b788d482eb05d446a417782ee23522d7c135119e16ba2c7c2950b1d075e0eb88da83b3076446d41d583aa236a0edc1db11b517562ea88d48baf175c46a45d18ba22352353c7cb11c112c63e288e088ab224c47244498c8e23621fbc3f711c910e614584b086db1a9c46e4009801210e216fc8d510ea175204cc45501322a2c5468a8315020b5416f809915162a04541856885bf23440798a6b14e2296c1b68a3f013e290204cc7ab089229ac16f844914d61efc3d5809906da297452184470e1e0eb4221839d0e6211044ea890713ad1efe2248a6b0f56234452b8a5b01320db216fca5514b60b7c1b64099947e026452045e598ce1794634417182e223523dec0a30142099a3ddc8d10d5e130c264430386061fc4172419b8c3a12aa093c8d7024e067c0cd45ff960a17fc583445b85121c8c244845a8e631cc44f44449889229d2206c40d1a3d1ece2068d1c8f57112453b43ad875a2852387c70f14491ea601c805f04e51e9e46f86fd10021eaa3d2c8d909821e8e46c86810c951e86610829f18451e7e5ac868516b51e7663387d918d102c613880b104e51e6630681b704da1e5e002826a8f172e5c1948b948f132d9c5b48b5916b62d3449c8b448f0f30843b98c228ce319c446d478585c2246c17540b791a202e448c80b687a30f44471477b82660dfa3acc279120a09d23aac4af08011d2646d81db03a60dfc03483488e8f1d941be870711c106660cc88d68daf04c409788db0a1b1b2446b44b585ce251417044758faa1f44478444f91c21f34383831888971e443ca8445896a23921cfc21907120d8a1cdc21d08160d7a1c1c3d302a20ec21bdc8b908e90ca646e86d6862b0c4c18a832789ae154a18cc37b11c50bbe144845a826f2364327897f0c95031e2cb864680170c643a382ef026e0ce4559832908961114005832707060e6c5498a81152a28fc1cf80c7148228fc5418a811422284c052850d11a1031e50c8a2d018e29045418a230a69031e51d8a291472293c53180c714f111162228a49089e0b5452f444b889e0b542258a6314f6002c54a474795a22b6a18ccaef15da1d1c56e831915bd1d1e19c8aaf091e125c22bcad115b10ce622b8747089229ec19c844b14c91d1e548844914ea29ac5478a83124a2a02224c33914c2297c1cf836d85ee291219cc2f7088a292a17bc4490e8e1d2419c836d0e620bda3a4c3ad142d1d1e3878a268e63279424689e68e4f2e8c0038ba48e372f740028bde8e332fac1248bec8b0f324c2c38c948a5b33c41e08cf2881b14b468d840d1a3114b629688e48e2f34dc1698d38889b34fc0048d4088971114527844d0e1e0e0c515444588961c5c1d684448e2f1c3c51443ad9422236450983ad00fa234238ac8e1179e1c1c5e841d383a6236a389c8d9112a1c462cf86468e1f288419b8a228e1b306c6168c2f1842308c60a894918191c2e23085288e1309b4153826a8deb119c2ec46eb8ffa1fdc47846e9881a22341ff46e78d0219fc26c46d38002090436946e58eba1d9c24086dd04da1ddc47846e18ece1d8411a86df890209b236ec7750d711b6e43c886b10c91b4e10a820c8d7b193446c46b98ef609b2358c87110c91a7e17e838e89eb13d4230845a8d371c844378864871f1cb439882e28383335c1c78cd882bb235c2f6868902ba09b20b4c16903821552346c6870d1a1402348c7a911bd191632288d8837306e4477468991ae186c0ee85ec8d0f1a4434a84d88cf70a94150826a8cf3235c36c85ab0c3519b65ac8b5b0d3223621fdc3fb11c919ae36785528cd3208c41282688ba7174c46a46678aae194c331c56304d9021e13c83e306ce0d7c066808704d5198635786ad0d66234446a803b0175196609881d28caf1cac397826886930e241c5826a868f0d241a382668cab237c3d789890f61194e2ab81650aa5190e25182728c771eac46f463588160cd4200461f8fca1fa413644eb823613aa30dc5eb11ad18661c5811b06c5185e1c5811b06c9184e1c0892d06f5161646d812b03ca07522c1c5830b0a23c22f0c8dd0d6a1782296cd191a3614b444c88de8bcb1f8c3ef826c8bc3237427b86cf0a25177e3e488e08b972c2c59045c9899619d22e3c9670ab9171635388dc8b871ecc46f4581865e16022e0c7cf12e61f322dfc8d1037e05fc293419591ae066c49681948b7b34141648d068b7709b437c87b28b73261444945b785ca252c17045b1987e31422d6cc9f055632822c4cd250b11164619f83f48b1b25341fe458b8cf2236a1efc33507ed08ae1ef822a859f0b3c6974589859e34b22c3c81b11c1160620583fe8aff15644b2855a8afb235435a88d50ba607bc2e844f389e612c22bdc7030f9915e638287cc8a871b142fc85f08a6317e42fe88f08a5f335c1c68cd88a5b34642088d1a8a471d9c4b48764859f34a41678d2a8a33253c174451790ea174a287c48b0a1d144e4c286a68a23154c4ba85548a1f1b3c27b85528a17071c2e8419b8336235a284c1bf03e209b2280c76d0ede23c2277c5d111a913b6382875c89d70d8c49f836489d31d7c4c6875c895b12b446f44e787f22392272c8d508da21d42e8423f847e08e413344c784da1364381876480fb01f426388de89c70d7c1b380870712) (ReplayFast.packedGroup 6 0x1e043be88f08f4f237c45087a6921f1ab42e2477f8136027413346b98d721a4c34b877e8d731a3c34b86990d261ae4478477f8efe09b2037c07300de02fa486c3b7007609c2483c1d712560762482c09b013a2332480c2ef04d123fe0de81bb105105e60cf82a4821b23540b9892702f1042e086810b11dd23f623182ee91f7054c13346f18de21bfc376482b8eba1d84118815c86671194177433186660cc41334345905623941a288e291f3053419548f784e624f413b48f58b3a1922479c8df0982192c0e187ae91db054446a86ad06d90dce1b988d09177091404e88ba91d707cc0fd88ee91d300bc04e814f0f5516062c088e491cf06f4469c1bb04cd233e01988c6825b04b419548cd86860d0413348cb82de24c40b848c9833e068c13548c7843a0efc138440188161002309c61311c5231646a8039034605d245dc03102b21eaa400c50308710c2e185880111bd20a6129825504cd209e413882904d11fd638286ec8183234406089110f7d126e6578c8b09351fc66358c7a8fdb311c62e47e9988e31623f3cc2518711f962218c108fbf2ff4608472797fa305a38cc7270e311e665af8b748f172d7c5bd471b96662d2238bcb33169d11462288b20809b013457e471595c62bf2384c04d15ed16f65718af6893311cc3c58c2688e7110c38d8c12888716f4221847309322f1a2dec71517fd110e2da84430fea2e322dac52d0fe22dda296c4910fda2d82248c48f0fd22d2a247c48f0fce2cd2247c4510fca2c8a228c3e50fbe2c321f2c04d09222be211fc28b00260ad41f2404d88b21144572402b801e0034144804d047e00aa18ec0bb06390a9615287790f060a8438443238c0a06bc3cc4203917616d202cc20300b10c86191832085ef0bdc24743ad85ee29c41d687171511116617b84590b7a29ca206c52d08191fde3fb840c902f14b440b48c38fee205a460ccd319c522fe66a8ce0917b334c67048b9996a3312457ccb5198522b6641849e9133319463b489398c631da448cc6518e9223e6318c74911b30fc629488b983a30c2444cc1f1861221e60f8c32910b125460443e997020fa243dcb8307d121a65ab8b6a90a72d545b5483796ae2db240fcb29167d20765958b408017002c58c449780162c5a247ca7108b10bde24782f7148d123e5218a5c889b34c422644579a6234d204cc0991601110604c8afe801702640058b02867311045734099903a115c24b848f01320ce4558481d88822baa40dc44115d11136699844c859f349c167440d9a2e103240bcd1508191ece68987b2901334443d9452d99de14b23fbcced0a591cc667587308e1f33a439845ad99ce1c3a24fcc91093d1276647849c8b0f32342d68587193116b62d68ca48f17303c38dc71517f512565e6849489272f2c249447b979211ea38ccbc508e51c5624c87190e362f0c38a8bd28e371c6c5f047198e322fba1f4cb9307d1114e5c88452888f2e3c22347279716110a24cc7f509321c9c5c4878b17311c9e3938ba68feb2dcc3f8cb5d0fdb2d1c3f4cb310fcf2c7c3f2cb090fbf2bd4248c45115c1116654383ac88a31c5c3ef849108b22aa454284508fbf2b44569471794de16f65218a58873b275c1ce44a193aa0e72226c4a1089a1c5c69e444d889a3512250c4a10b7a1c5c69d45bd889a350a296c5bd1a0614b467c45bd8b7a3432398c7311a0214b467b47318b7a342a387c70f19fe14b467a470f8b7a342224fc49f0b0e327224fc5ad1951127624e8587193512762d68ca68937126c2c38c96893716b46514495892a126c38a8bda89371c6c5f444958e322fda249c493092a1c545ec44958e362f9a249c71917e911ee23d84930e2a2f5a249c71b17c911ee38c8bf288e711cc23d871517a911ee38d8be288e71c645f843e987d211cc3c58ba088e71c9c5d74453893e114c3c58b9e88a71c9c5d64447893a111c3c58b9c888f1c9c5d544438936110c3c58b9a88871c9c5d444418882125404c8aad08f511065688ad6875b0eb4249847308a62aaa1d6cad115a90e76223870f075a110c1ce84410e61168e2d188d888df11bc01e88d08f9f322417f8c868177205c47040b991a200ec05d80b904de243c33d44f58cae09a424384f482270a540ab812d02251bd614a83330232044a34ac8d50bf61bd203ac28b0126020403a464f851213d2275c38b09d50836000821506620832279c28b09e5109e21388d4898b1314472464d8c0a06bc5418a810ade15a43cc810311a114ae468852b12da12a2278c8d90c9e25bc32643fd89820a9c34a87e709e10fe647283fd129e0fe2285c50b11a9150e2a188d68a27144c46e45ed8bda235a2f9c5f311ad1c761fe88e487eb0fd447243ff87fe23921bbc37711c519de33b88da8ce719cc46d464b8c962362324c64911b11b8e32788d88ceb19d446d4007800e1b8a2f7c5ef11ad17c62f888d68bb3176446a42c5858a237a376c0010dd910d6002871c85a70b4c21a40bd817a2342294c52911a1149e29388d08f9b14ac46847cb854e13c23d8c7b111bd1f263e688e08f8f1f1c47047c58f9e23823d6c7ad11bd1f0e000820c8f5f1ebc46f432b852a044a163c2c711bd0aae155832a8183030446847c1817223423dfc0bb11a102fe05f88d08f570a240154197832e235a1bcc37911c50e061c088e286ff0dfc471437d86fa))) (q (q (ReplayFast.packedGroup 6 0x1f41b94a3391aa0edc5194a35879e235a519c03b02e1190e11e86429463000c136491591b6076c48a81d69217235c0cb890b033128be42284348e271c4c46c4a2d83f20642515c8d5023a05d2359c6ad0d6605ca389c62d0e2528a608d838b06d1289e6068c2918561e1c5fc87de80db1f0403687be835f2c1458381af036e09aa331c5610cc5289610e83b304e1280e09a831881e3122c2ab40ef81de03c447749b391aa167c43885d087bf239420583de932b0b5422c8a0314d526362828487066525b619486c903b5201e154826c8ff71fec40388f090fb21f43b789ba915b237c4b687ac87cf13dc1b6433987ce2bcc46b88d515be069c19c8afb161d128625089b2903712844c647f789421fda3e7c7cf1159126e4ca87cf093516b625085ac8b0f1f3c2c3471987ce206a221c9b10e310e761f389b1073a110c60b447b936211ea296c3e7073a14b45bd44939362124a442c9b1110911061f3844094470f9c19c404d873a0f9c026409987ce0262239c3e713620e7423947e5873a0f9c4d887e489230f9c1ce849089330e741f389b1093230e2384c39d07ce1c222dac3e7073a16d2510c39d07ce14b45ba445187ce0e7422843e587ce0e741f2445987ce0e7422c42d587ce0e7416a448f87ce0e742478b4e903f002c40f481d80162072461c4a111851036250840c902f128440b473189421cc2387c4a10e1d22e64ca88b8915f2654457449d8f9e127224fc7cf190a127a50fc995196110b64ca8cb2884313ec27e826883fb10841e5831703fa10b40044a1d82620caa50dc13303b525f63c48b2d166d21b6433886d11e1199e07d847f0ccd1a5646a869508ce17ec4be4a198d2e1a4c13642ab85360aac47740bd817e240c05e49878f5a261c3d7497d92fa174a50bcc21054a308a50ac03111ed01f603e88d89427090412382668d4f2a0c2b48a8082cb23843eb81650d4d284646a84610d761742507c39d07ce0f942e584510bfe2bca14dc299053623ba4e5c9cb11c11c7e38f872304d128361758947049a1dfa504c43111ca22d446e44978d5a2362005c3e7092e28345788a0b1412002a506c4410015282e0d38adc932b32ac1a28cac87cf2a94553899507ce23624cac11d11a912864718cfd132a27b21ceca0b073a11bc2504a0b91aa128401f839c94130ce404c49239246237a503c3cd076108de2ff8ade846308c412b87c8845f08dc11787c8940b213c426826c94072a0c0798a8082bf057c0908268928b251446d4a01914e22ac1ff42278f86201411388810eb927fe46a82690b2a21ca4fec02f0f5527ee09f81490aa927e6090811f0aa527de2ac813d0aa5098611a826084cb2394453826492b3236c26589588acb15942b388f093eb237c10f84c30c7525b64b685c292d727ac4b588f493e709b4240866693e3235c440848b1055010e01680430f5527be1e783b093db220446b48f591b219fc47a49eb91b219fc2ce86bc93d32204245875c83e311240f8864a92af236435d8956900b08943e14307860e201446f49e78902278a4f2c0330f55278e26b85108bd717ac46b49e18ada15ac47849df87a21d824b1c8d50bee166421389630bb1059e0b381bf0aa927762fb826c93b70cdc0e949d9852a09a20bec6ef0dd905860be81610aa9275e6658cda93ab2c140d68b0692f717fc57985bc8dcf236434084c107591ade46c86b70cfa13c2207c40f05a517266248c5b18d90eb646c864912f6192a17bc8db09b21b9c2e442d585ee0b541d649d39802305230acb050c2a2c1a4e8ccd7109e33620d3cb05034e2c1a4e7c77112bd2506471831912820dfa4e6c8d70916238440a882b13971f5c26686a6939332ec66549c788ae11324e2cb050c1a2c1a4e1cb2f166d17c646b88db0b5217c4100858a8c3f235c46d85a90cee08042f841c398ce187c634417f838605fc3d749c18cea077c33841858b86061431d43d987b2235a4dfc251049a099a4dec06104cd26ee3b0898b0ec526e62408760936f2c143028b06936b01140c949b391c6332429788bd199e33744c649a1934223824d8cbbf043e2f024c4c387131126ae37e884293272d643498b5a84cb264c22a420b8cfa26aa084c20b04ca23c2081ca831502040c084826a935f163c13441f783ee1af24d6c6690d3526ae34188f09353317c63849a798e231fa0a0c0fb01ee05040ae49a580a223a24d1c143027615524d0c99b09561a9a4cfc4d904da26763818766933723844b984cf0f89266617c82e290e717440a285d690d721ac43988f085bf0b7c4bd85d2932f333c66e499599f60f6467e498d91861c3c167880908ae16242264989870a23ba4c2c14102b615524bfc68104d925a609a83769297252c471494785ce251c1714965966e2d324afc95d1316120c440876292bb120c440876092b712ec21c426184c21f224acc6810ce9255e2cc844892a31194134494b870a0f241bf49458d02133c33a493f902a24fa3e2c8e1095609b438187c4927f135c2458552896f12dc21c493b88be0bba495c8db0b5219fc33b4929840e078c33b49258aba25c42ab45bb91be12b425584c10b75248e255826d0df21ec2490c561099a156248ec3b50705246646f86fd114218ea48bc8d10ffe11b446884c30d7614a2451c8df04da12ac26087b08823228c20888de922711240bf86bc9223) (ReplayFast.packedGroup 6 0x236c5a28b5112f92c06472840b055e0fda28ec5570a3a0bba57fc0e309122b824a9c8e512a60fd257ec2fd05d12be625a82e3128e02ec124852295ef29146674af590ea219247dc15511f52bbe3ef8aed8f32110a0dac26b006e06d2575c21d15d500fe237803f11a92bae205836695d31fa424d4ae796b207945ad4ae583ce2cb45ad8b3714952b8e189809705c90ba6189809705d12b8632b89ba94830af41704995947e29ac35383e488b328fc22c8994947f28fc04f8a4095b72ce45a68ab0950f2a1c46e4ad9891620543b44ad78d7e306256ac8df0ffe130c34843df88160cd41ef893707fd2b4e17c809705cd1c96392872904d1254e4a983fa95a318a4315826888b311643534acf854a148a566c15702b212ba186c30d05e60b920a9c15502a612ba17dc2f105f519ee610867b18452b2e616870d1842308c5598c010ef21684564c44716c62de2563cc210722308a044c08904d52b162c38cba87370cbc1cd49838f46260a536c11906bd01c61628071058d277e46f84c313bd114e09886f4888f220c22343e991061d245a983e916ce22145be888b08a616c435f888f18321f3c61688bd187a29b440d44439106110a561c88308a521ee441887a9583220c1f44473910611ca3f2c8830fc91266441849893bf237c44b863a8beb0f344ef45a58c961124293813d0a110e3e15782f5071d012e051804b0f5507be2d2858f03de17d255fc81110552af620482d2945716545154abb91ae122c30d49c3904a2982469cb670f121e7c4e1406388360ffc38e806311a5187e50c88d88be3236c2f889730c3d1876582861d160d2ae647087030fa6170255bc99311b12ad646b848b0d9e1a22559cc210f06308a558cb65165a1c6a529c87314a6175a49fc93f0db125e64bc8800955f120c3c1875e955b0d7c08ec11d11b12aae4e587c49553120c2fd85ec8e8b1d140ae4a3d947a237a549c5f711be17ec54989dc954f00141364aa593ba167c1dc4aa3866e075a550c4d30aa528f651e84ac915f237c3e988ae9477238c0998a3a953f2a640494a9d8282257a54dc8e307ae024a441cb8703da2e1204cc883013224d457d409981322c4a49acb05160e2bcc49a8af095330f6447148fd89fa23f254bc42f152b0abc4cc4a93897e12b2548c56f0aea09b2547c705090e09a2546c4d713ed18be11087c28b231884316862f11b6239420d82af085e1642545c8d50d5a26ca544c3b3042a09c226fc707044a1d72049c8e30836137a006c09300192a1e31788d88973140c2828268834b06940d088ee887312e421c4a8591e21a0c44e864a8963238425889910f8d29fe05d880f05d51fbe3f7824905c529f6009800f11c6233420d8131063129ee17a821d07c529e658785ff13c529b66268cdd14d3317c6678c7114e229124f1cadf0e2a23545878b11034e2bc42de49b185fe1eba434c23b10d1260e0f8826c92731b2c27b85588b3723542fb859b0bad1c1e38388e0917300fc177479b8f362382457c6fb115922ae32b8a4885f70bec477486985ea0baa41bc81513c51d26434883716b22d6c5a88b4512722d0a289c513086223922d1c8a111b105e62cf88d50b4616740bc8174893f1d24471442d893e10b223dc49f115d111e223847a88831104589488381322c52216c42d117112562168cc08927124c4d8849518151b062498c068d7f124c602449d99021272211c8e11156108c46d43d991060f620f6c6bf11b21b040f688d08d7f235435f88d892d719a453646ed802a29a207ac0f50dd9039e073898291e723cc46c43e791ba1b3c1f3466781f2199a487c96b11b1200648788dc8ef718ac25d8800847f238c20d877a801b003411f409580960252403c4850c9d0e463bc867b0f06201a0e0ccd719b207041c84987930e237a53bc6290b2a163a38ac7190e2929d63e18266864b0d1c3e1405980b20c92539c595089117062e088e094e331fc24e4a6f8916186a536c2690b56188c5304a69919a2012132c26511c9299e46b86c91055189e244882a84cb1e4444b862704c92996236846f04e1298e3c888e488c3235423089b294c3165c2c7429b853609e2279c4b909e5297e19d833d04cd041e46c810708910bb622e82ee813f027c17688d08f9f1f3c4574a5d97f2300204ac095029e27f252dc3e508a2172c0d38af085a30b44470879d11bd287e6368587943e31f42c34907920e236a4eec5fb13b9066e5828b070c2a066a52cc6330c6209a2529c20504d90b4663382d118d1269e010801f02062344353499d98be269c24e49498a5e238a376c6690dee1bb2151cc23054630823f8cc211292308a24dc7f10935260624587608ceb203c4ce46738cea2604339441188222362528c8e3071604ac4a046258c4a135425b40bd817a23424c1c4a512b5041e4c186448203262408081070691293e062826a949b236c5a1879f14972d345b1499591a2295c4ca40ad86ee02b41bf40a9815202bc05880ea8f132da43c48b4316992926244864388c20bba1c8c39111dd16865ac8a1916b506d61d98642836306c40da88ee823b04742d088d48127024c04a82668f5302c43d4826a948f31c466e8c7f199e1274522c42d197d290e0988940947b12fc1364a3b91c60f3c1bb4a3991c60f3c1bf43938726238a05fc07d017d28de365867086e71abc261852880fb)) (q (ReplayFast.packedGroup 6 0x2cfe26180c79142031a599c63b0dee1082594c4fd0842129458c4b278b56270a592c7f30a5110e626a843893e7171c4f94b21860e1fcc17247f58dee208c3fa4b198dee1fd209cc4c302712236447888d0f9e22f258bc68504d52c0e45a88dc93e7169411b881a92e303ec4f9488d981a300c3868c1502f6289c626888c8ccf22bc51e460d826a2d2a302c6050c1a09b22aec6cf124111fe331866708fe25c42ae41cb91ae122c36788150c3620ac0e5865685db11f41768268911b317c2868c711892223251fc657147d2ab65ac8b62829304f40a485ec94f323942628a1d095d296e153826c947f235c24588150ca627c2020c28305c900b601680408b97172c3724a3591ae122c33c47638ec6259c3b34a218822129c1b58366941f1de413640b381662372201c8e50806104c1ff49c78d0219fc105877704d9246632b89f0911b316c5388c6d148a161c6678cbb19ba332c40b8cdb059e1cc44e3880990121562441c2fb11de0354172441591ca100c20a871c903f100c20388ee903b1044450835e816722d405944a196321254250481b960628fc52d43e9962e2c641f447e7960628fc50747e596321282384cb1910351b9658b87e6873b2c0c51f8883073914b651f8b030a591a3658b888c8b632c5c2d8404d947e01322e5ca3f16061f92248ca3f1606124224cca3f162e2c0c24c45c7947e1c222daca3f160616d22dfca3f16062882228ca3f160611421f2ca3f07c90b5651f82d48b4b2c0c2e5448f960628fc24745899606207a005cb0300162ca45a042cf96320b3a2accb190b11143658b8c3a88e32c0c593445b96062c920bdcb17187905c603f81d4816702cc1e388e282731ffc48c41238b8e1562059c8e502460e941d083a9074e2a64470878d0166236c34688d90d5e130c31081390cfe1a040bd872102e2027c52080bb133e273c51a88e282f70e841d288e10166236c34688d90d5e130c31081390d0619f4340867f07522c8c1d083a91532205459f870310c622cc45886e482e3238c1b683cf0a1902d640a8481133d02ce09188e10f1e1e4c3c6899111ca0af41d283a107520eac1d38a9907be22e420884070806236435784c3103a29e409c81f108922ab43ff8b090e422c8448f80b5013e108452080df061e23bc04680b308e216fc2d28a2a816b1ffc08e86af0a121e1405a80b305e6037c0bd8171034a165423688d708b609a2590c3a507420ea41d583a712421b3c59088d6955b0e9c1d288e502460af445c841111b2130c3578a7903e220741d48b2311c20e841d48b3f0e062ab41d283a107520eac1d389ef11c52ab646b8863165528ae26c89ba811b165408e808d145529e647283a702460af454384c511c5248e40a84870eb920761d483a507420e9c1d58a0711c502360468170827304dc556412391c22ccc091881d11c6236c472868d11b2188426186af0e421ffc1d283a107520e9c54c83cf11ae273c36481390be22ab43408b55124520764718b03162e238446d88d90d1a30345fc83a91646295422c8719013220745a1879f10a62c9c5968b3b16a22d9c43d88850c421abc3ce8c5511ca0e941d083ab074e2a641e788d715e21b2457d85f114f22c9459b8a4d16fe2b0c35f8c19110e04e465b8619142e30b461e888d111e218c45b8c790f9e2d5c5a384af052a10841b64b5796322c5c63c8cb70a5e303468788e51492102c6218c4d18be332463888bd14e229146678cdd102e0b3c4e3858910121cc466d8ccb1976161c6368c5b189230ec6148c151802111c5b78b7896ab102c1578a48968f00cc138827505ae0a944f2848d137529261b3836b07fd1d3e241874d0e9e1eae25585c08273236431084c30d5e228409b84490cfa1a0c2cb84210c4a25ac32b8139116622c44888afe8d1b0e941d083a907560e9c50388e289b71a3426d8500808301043d548b991ca0ffc49b83f68bdf13dc33185328247218c4708b3311ca2d1c46c86af0246238c1e788d707cd0e0e0f884ac82470e941d083a907560e9c54c8a870c5618a4568842107060a242578b0b02320cac46b813502462bfc09c848914920a9445c85ef0c0a05d25a7c2b116192d2e46b86cf090a186a5a3cb4711c5247e171891f05d50e0e1c182870272235a5a4c2b10a112d1e1d383a5079e111446b88d9150e1abc1f3429b85f60a6a4bfc67f12fd2cfe26186af09ee198c25487bb007e0c1c138402b8066028c0154b33874a0e841d483ab074e2ccc4f788e2955b192c27884111559012e019804a966b04742244b3391ae238c47083cd0e561c145954b31823a1912595c81513d1248627b8815124227ca09cc2690842122409c890096470bf4486447396062c5c51f84730fce2c6c24c4b2193de238a55fcad1100124ee46b848b110217b223cc47912751e2e3c584469023235401d88d502320efc0b843d9894623da092c3d9079a0f3c46b881109161cb43678653157d0456092811506552c7e1df826e963b0d141bb4b1b8fe2303258cc8e31a42108c6914b17986a2c5c61a88e10f2a30da58bc8df056630da40ecb03164e207258acb530f112c4e09a8423128125862648961095107de10381f68d0b1a140f388da8a1318fc3dd852902861422586c4490a12192a09cc4630272047c45c83bf04e92c2e08c812c9613237c37c8ad496072c6c5438b1c92fb) (ReplayFast.packedGroup 6 0x1724250467591ae1b644b640dd81ba09ba002c5a5000a2b940d7464d8b4a1934583456f95062a0433a810286cf0d9c493836089332fe437284991842308c5418a81134e15bc1c846c78d8e0db25abc411081618ea169c3bd080e0c040f582d2968f00ec1df82fd142609ea58bc6af06d92c3e45a88e49617225c4724a85950a2362577c79f1689193656f864d11a92b3e0028a9083cb2d645ad81e5162d2aee52a88d115be235453586a710352a4e0a68b0a8b9314342e48586938b2d145b18ab1138a16820f3cb5916b616840f381e50f2d29f65ac8b5b03ce079425141a183da20420b9c1a102e5125624a8cce94f330843be8c22944f297c5804a0f9842308c5598a0e938b27142d24997968e14a24c5cadf11aa235c57981a70be91fc628687f1144d25e660a86d692db16ac55d4105820a0402326c5a510361934582495d98e23124486ca7118b610b450f84a092132df45614859807622aa02fc05f149d1ece587845a8c0b1814138479986462c1a3c1c24911551b5e614850c8ceb0aa4548460584fa09ba2fac5bd0b49018e0318cd8865730b4447817b0f9e313445e8c5f065517562d28b388b6b1b3c53745598b4a1c6a237c7b30ab1113e57786e4874f1e6422183998fbe2b1c3724397980630521b7cc5b06c730a42868c4886bf2c1458381af054e1812195ca470e110a6e5bc8446845f169459c8b4c824b08ec14d411784f2242413b40cd8b6a110a042c8bd148a265c3844063872e0e64135405d8956267c13684d913161be421a4031804a23441d4803116462352018c8e3079e235c46e802511a20e841d48b57010a2c8c08b88d90d5a0494018822f007a22aa018c8e3079a0f3c46b802511a20e841d487590e5a2384407835111ba1b2446d8a990cea0e941d583a704da23643ac88ab006201741958a870c5a033403184ae86a31e0c4ae432b91b20a9c26083490875045e01288d111ba238c1e788d7010a1cb4470880f11b204943568a9915522d5c1d083a90eb20e941d583a7115611bc018822f022e18b44bc41178656236435688e1101e045c5438978822f23641e788d7079a288403188db0c422ae408b432b895e03345438978822f1e941364063802e018c53c8351022e2b3c3838a7c824b0e841d482fd121a09c42378a8a819b0fd426284231342236a042cb5711c2049447183cf11ae237401288d107420ea43ac83a507560e9c59188ab05fa025c237805d05ca2a4c05d832b06521b1436886c90dae236c20d81bb143a25b40e9811d010a0cdc03f826b000a033422787d70faa1f444ee886b0ba90cae1d383a9074200944688b57024a025c54982fd123e22ac2378b2311c623741d283ab06be216446c86ad1516174408e832a86bf2a6447183cf079a235c46e8aa9004a234417e83a9074e049404b82e501760e845ab8a93123e22ac2378b2311c21d641d283ab11b21ab4545822f0656047408b8077054a2b3c51085f50e061c14244826d15a2244a195c35f06c60fac1b7832a96af237445a88e4824b009446883a90742238c46e8125079e0f3454c83a711c22d84431881511ae122c36789e910561c145ab865296c3237445a88e496af027c25c829515250496283812495532aa446b46758ef219d20b9c1e902e52d5625c8269090e0bba4a6c6fd10de253259ac095095d2c2e0dd8b0a8d0f2b4427844db8d0e136a555c59909e12a8e03b835e9543227c44e88f0952722ac01884b2947f09a43bdc4d30ef5255e14a83e191ae28fc245881515410c8619083e0929b167442149118fbe1b920afc5d102be041a479c7d7130d22ae17e82708b6f0b942db89b0804b009446e84f68ddf1bbc45643df91ca0abc1ef471191b22284388488d85fa0b92441cb590d0a2d6a3d7c8d90d76255c479826c8dff238462a879d11190096012868b916a23720bec6ff02f914ae61089111845119e23385630a551896134828909e917de46a88710b3502ce47088151555009605988d5004a1ad446e443b86ce0d8c2088b34804b009421d88d7150e0f9a21dc3a507420ea41d583a713de238a1b5c7790ebd056e07088aa804b238c46c84c311ca02cc46a83a507420ea41d583a7079a0f3c46b802516ae28845808107023a16642ca836307160dbc1b5832b07ea12bc15e828911c2056c31283070ffe20541348657087609e2012c0b3079e235c1e688d911ca0e941d083a9074e236c20d84c50e3a129c15e894d11c2056c18387ff04f200942fd878310b2257a012c0b311b20f3c46b83a907422d541d388db098a23941d2841b094e0af438e894d11c2056c5b083ab10ae009221dc705159d08be46a85f70b321762012c7ff060e0f8c13c827111aa299447288db08361c742038415098a23844a682bd094e0f3c46b83cb078e109c2e984ef09560474456836314f20dbc1a48815004a0a9c44189dd03c22a8c117415b816623541e788d7079a236426182b10f5e2a4c3e887d502b6235446b88d9084e166432281df0d1610ec43586d111b9056e25684670bf614cc42c815b12bd2d8646a84c310e2166c34a89b3095626c453246338dfa1a4221cc63308712d7e45d84ae96bb22dc46e4b5791b222842cf810696ab22dc46e45fb91aa17ec23385d2857f0afc16088b89697223c3e749f395e227cc46b4b4782861322178c30f05e20b925a0c4ab0f91)))) (q (q (ReplayFast.packedGroup 6 0x10c44708a99025a237446c89e711b6106c26186af114222dc45a850f16660d141ba800d057612bc509828910b20f04432872b0cae1084568895b13b60db2006c8d711b62bf404b82fd00761a7c17182e70fea21945948a1301760f14145841d010209bc1348329001a0d442448689145d2cce46d84450576284c1df885892bf286435c895e94eb0efc42c4a2f9202149425649e7916222cc31081888b270b542de414195fa235c364814105fa025c15d84af14260a2442c82e50cd20f0405d88650cae16ac2c7861b0b261d343d547b585ce11141fa80bb0be2107c4d044f3985a11c2096ca9911c62384468812d150e23743da88db037606f45c588d909861abc2878a2f07ae13cc32b87f5141a09a43838289119a279a517c8d1025a236454388dd0d5e235c1f349e7895e29d24e2cc550fd11ed646e88b1116604b454388d111c2062621c88d91142130c357818882870abc17a891e825b234447088e3086223540a1812d0f6a236c46c84c311ba22d427b86af0ef6143c5bd86570fea09a4144832f10d3106c52f83f48f6b238409688d111b2130c45084d7102a237436589390d5e18844f38ab9161918f62578444825b238c197814311a22a6447188e119ca10c446a812d11a2238446e88b3116210e446c88a109861abc3108188825b236c20d88dd0b4622dc45988b5116231e46878445055e0ae462188af18aa236426186af0a1e2dbc31e88d511b6237446888d90d5e130c28785a308361ed4578892d030e245458b812d023a1124322862b0d72187c32b895e8f6b2fe456f8a230132002c5968b3b0e92115c46c8b45181a295422c87150f3a23542de845b12fa2cdc4848b4d0d7e271460c829b110e2b2c60085b108e230544478c5f18e229c421682831892316c6368587094118f646b892d122a2c5c16bc14d025a047422486450c561ae430f865715c21fd423e8ad0850730345fc86d712ba3084611871b05422db20c4c9eb0a1e192c32b867d0fea09a4070898309561c0c37d87b50ff22a144e38a2e8283120c0a0861b0b562b820a1c8dd11aa10c416b828311c60f5c0a188d111ae23840c4814311c60f5c46b88dd0d9e234427b88d508620b5c14188e111b2228426186af0c4214b4487847f1305062646d841b0b4622bc0c44283847621a417a828285af22dc46e414391c6238421888d51692237419788b504762a640a183d711ae234436482d7013e2bfc46c42d7862621a41eb88d7047618f459988d88287236c222814305ae0a1c08b414391a20c4c43485a3115e08ec1eb863d11b2130c357863b0a1e1bdc21083730f76050c51e83830d422de45684b338d922284261862316662bfa5a4c8b711b9243660c8c2d02f6223c4864b35812e2cd417147c180760bf43e0410b9506042c540450f91b218a40634189902a2a64287855d066e2ad40c6818903a52c9e41286310b26169c2c7495d8dae143455987df0b422bb224ec49d085920de24586d9106d243660a84710dae317c4ae440598e22432161c58709410b0646882c10586101407780bc946707a45194b1998c231c20d9cb0503662c1a4edc32913b52c5e46d804b04ce1a160de8ab082e31a140b888da92df25bc3d84ac18fae1f22558c8db03f21072002cb4511b627140028ab0887313ec21c47998f322c1243dc313100b12bc25a463d85fe0a0c59040418082045a141c283022d146615c880483432a1c0d042ed91be18f45a440e189fa038417640138fe61462006c013002a0032249c87b0925221656084928d1b21ec442445795822212167c2cf08ad05ee0bd868c962305ec627447182f63132220c44108e1026604c847095872dfc561445b9622116a3d7c2b10f5d142631e8508944f289c47242b5856a23923c1c7210f052bfe58b88dc88cf119c4684a938f1e2c620adc0e302b526360708afe81eb039407a40e781c2039a376c0110dd925861968151076a27ba214c33d15250b4e21482d28c47188c59341398272237a481c96111a11c8e391898c80af123402b42298e0e08a2221c90308851e9e17c87a69733235c40a848b15b22ad432984d8972f284c2594b95855e2b4a506c923147d09f613e82830f090a3604d809d12361dfc4df84af0f860a345064b938956261a567ca8315022b3c0814b91855e0be44a34b8f8d960db251bc80b11e105be46d84d7146d02e662183e880db235458f82a1077e01b405c88c9023605ba5c6ca5f0097091c02540c7818e23625c5c1bb037a284a5c4c6cb13ed2e1e0a7814d04cd16fe2df844295fb08ec17e8afd129e2b8a025c14f0095018e0318cd6970b2dbc14d4a5f8576297a5c1c1d300d2076a28cc2ff0a322c8252fc4af14be2a4a5c0cb630f152da65b48ada96fb315462d4b7b91ae1b3c1f04b79823e1a2223fc0fb08fd10f6157843c8a5b228445744478a5a111a1b9c37311a12c5e3108b16856b102c15a88b88ccb199432f813696ef13343e544f389a613ca5baca5f11712dce2d2871696e31c6c5b6c35f0b49240e59685be90d30abc43447d98fb2261a0bbc177120605d219cc33908b5278e4f1845a8a1b30ac286460d95320f5c30689408343027c3bf836d010606825b5c35307f120fe41f883510c91f9652287e496d32bbc5b14b6185fa09ea572c8d715e6069c239496d94262792493cc71182a17265388c29085a) (q (ReplayFast.packedGroup 6 0x2a6422282bb1426045c17280d501be0c7419083dc85af236431486af167d050646a812d02820b5c47188dd116a10c41438247065e21a216bc00d11ba238446a812d00760bf454c828b077e1812145c8d70cea24fc281807482832b7c0068a6b05aa1c5446e88b51a1e22dc63c88b111662fe4470879d11c633942188a230132002c46a8b4302820f5c0d38c0d0f66205459e874916a2234c34688d9165a18843cf877b166e06245268a5715861afc60c888703022bcc4c5871b0f1630043868c1502f62dbc5768c5515721f7c447895d09322c446258c5f08090a1e1df8858830324fc31185050972195c3348a9282eb23a42594141801a237409682fd11c2235446b88d90ef6188c03a823b050e045a03acb7b0cae1fd425c406d90462a4a020c23b0081003646a812d001a0a2c00688dd116e04b417e8a9911c210c446a806d03762e2c59a814080db238c1978bf90862238c46e88b5001a235403688d90f3e2d0c56f8a2301322cb459d8b5116ce069c4708a87116622c409688b715fa062452b84590e2a1ecc59b8a4d15861afc00588530d1a303460c888707aa0bf462a8097007603746878c790f3a339416b8bf90862238c46e88b5001a2354036804b11b21e7c5a18adf144602645968b3b16a22d9c0d388e1150e22cc458812d116e2bf40c48a5708b21c543d98b37149a2b0c35f800b10a61a346068c19110e0bf404b803b030e060403a84af00ee0efc0ba40758d9206040c38afd181a23641ea8a8718aa00ec06e8d0f18f22fe43ce8ce50d3e0b8c1738b6f01760a6c55c8c0100ea243462182c1140224ac4d08351163d0b5e4c5871b0f1630043868c1502f6223c16b82af188611c45b78c5f15da31c43ef8a710a1a10b46248c5b18da161c25042d78f3a31543cf8b4315be288c04c8b3b16a22d9c52b84590e2a1ecc59b8a4d15861afc00588530d1a2bf46068c19110e1e2c600870d02f6223c60a8a871a1e31e467288d505ce2dbc05d8aed15721f7c4ae8b1118be31c4538842d0942161c6368c5b1892312c62186e505822acc1ff84d70d9625fc076428b91b62e2c1df88588507116452b81798d5e0f9a03ac8d91842308c559825902f225fc35984f080db003409688dd116222d445988b711c623842188adf1446026400588d511ae2bc43648afb00da2a1c0c4406d94ae11642de845b167a1d24036834506860f12036cbf916862d44469868d150e2a642f882fd18aa2bf404b803b01ba343c63c879d19ca23645968b37149a0b5c124808109562dbc1ba82af15a602ec06f89a105822802006c43111ba235445a88e300da236c006892d00962ac44668a5f08890036471832f17f22b7c51180990016003452b84590e2a2bc42de845b167a1d24036897d0d1a235c47188db08362d1421888dd116e04b462a8afd181a22d46878c7911aa23843ce8ce5088a0abc15d8c4316de242435f8c19110e16c444788d9165a2cdc5a68acb08e2317c6388a71085a29d45098131122a001414d8c01181a3054250890d0b0e30846118c6d0ef2316c1418c4880db238c19788d500ea012c471843111ba22d40368a5f08890596079866080db235403a804b11c624b403684af029a1bd2036c8d90f3e2cb456f800d14ae116438a88d500ea069c3d98b37149a2d0c2188ce511c2238c09688dd00760bf406e88b715fa1e7445a8d0f051609243fa83bb13161c6c3c58bf91446026459d8b530f122b0c35f83d50c42228462a8c0d012e31e417383f507ee02ec20f82c1188601b43eb84c10d02133c0b287ca80db2fe46008adf144602640058b2d16761d2452b84590e2a23540d387b3166e2d4c3c4868d1832221c4868c23141e27ac0f6806c8777236431082fd012e1b24311881509ae122c25c855f01e619841b642c188120b02145c8d5077e216203ac8dd11b21884450812d116e2bf421882fd012e2a6447188e111aa235c36483bb068a0d0c1e281410492091c50987f5010212bc145807505ce25ac03e80bb091223d420e89a087772fe456f8a230132002c5968b3b0e92003452b84590e2a2bc42de845b166e2d4c3c4868d11b2235c31188dd086222dc0968afd116a238454c88e311aa0eec20d844507f20aec53a824914261fd4098835306321c1c50643bb91ae1b2446c8621116e0bf462a8afd012e22d46878c79116222cc3ce8a9919ca17c452682d7049202043da84ab055e2dbc1ba414191b2188445b82fd012e0b8c172814101762ae41dd43c591ae1b2446c8621114222dc57e82fd012e22cc01d8a990be20b5c124824714261fd40408865095e0a2c25583c510ce0b9c4b5826f017612244c68ab913362684415877d12fe229426087a302121f2a20ec66f0c350eee46b86c911b2188445084bb09aa256c34e89830cca120c30d437598862fe456186bf181a306444388d911420a6c600890d184629e450789c70982192442087ac85af0efc42c40dd87760372040ca9d11ad003609688dd116e2bf445888b511662a6447188e10862235446c88a10d5e130c4f388db08360034496804b1562245428788cd088a0abc257852d05ad003647188d50862238409688dd11b2279c46d841b09861abc45088b715fa22c445a88b311ae003414a83430262111448a82af0a5a29d412487f512be04dc322859d084218ac56880e1091228ba006c8e311aa) (ReplayFast.packedGroup 6 0x2362085c1bb08a501de03b88e2819b104444b88b880ef0b3c46e80cd012e23841e688d711aa003419a83b511b20f44218810b02a60aec390835f0822227c44e8a21103a0d9c03b8829095e27f4016848d069226ec153876b08f205721afc10b055e0f3439088e111b20f442268438859f0094468416991b61b243108374821710c406683a905fa247a066c8dd15be288c04c88d5001a0cd45968b3b15e22bec53582d50b7a116c59b8b530f1223841e688d709160f4440a84e90e0a1c0c3838cc905a61e1c606852f07960f1c63c800b0e92236465b84310d9e2ad42708921026a295c326871716d22b0c249888b074a236c5a2841b06320e1c1c4810b06be111c3608c19185a05ec16782af18861c8421c80f702d2168444b80cd1a1e1bfa167c8d7079a122c1e8881509d21b3c3828335074a236c20d83b511b20b3c20e88d7091620542748705074a236c367824911fe10e431a8168883b107423143a591ae122c49f867909710b3e20888971491003600682cf079e238a167c00d074a0b3a22fc4d10aa50b3e00682cf004a2342167c2cf11c50fde450844c878b1e2c5778446859f10c400683f7078a237447088d7059e168c22f82fd08fe168c470841b11fe120c15784008907113446c447f89060abc54a891f14fe027c367847e8907113446c445f801a0f3446e88e1059e0f4422f447f8916194a02cc03b16c1015e02b8059063911e636886c50a01118e46e845f8e4210e646b86cf102a122c4154405891223f21fbc8e3080a0f14167800d08620fdc46c441d82d2194c04f8a9487ef22841e688db11ae0f4447083f705760abc22688dd0d9218841ba84d9083a0924414835113760a5440588130912120c2dd805d095609b43fe88451092261c10588f109761aa413484f1105a2a4a20ec8a111c2113446b88db0d9218841ba84d9083a1c8421c43f791c20f3446d88d707a20fdc20e83a915290fde1fb88dc88730d444dd80bb09060c0c2dd43f791c2228422688d711b61b24470862106ea0fdc124843887ef235c46d86c911c218841ba841d0f0a0b8c05d87a706a212ec1fb444d898223ca21cc351102905a60b48161130d107604f8409812e24fa202c00d004a23421ffc0f908fd0fde46d88d70d92238438f86310b56186c2f8874e87bb1b0460c43c989861abc0f843c5916e23721ddc1eb15790dd646d85a90cfe0dd21a8c4d9133e120c4dd432192e6162a167c03100190b0e310897f09e10b0638b8b68816f27ac47a81ed00fa02da15fc1ed01810a2e0dd84c4850f06f42624189848a2c8a0a0c62112fe1942077c2cf089900ae3de802b10f5030646e86210d920db2006c43119ca23844718a99001a21bc46e88b7116622d445880c111b6106c0778865104620940c4843111c2238c00688dd116e22d406080ef153221bc432834511b2236c14382af057e251c222809f0376050406e877b0cd10a1e1eb88d7068a208c41288d911b6168c20d86fd15321dec25c86cf04d211e4242860d0d1224042dd84ab0e6e1eb4260826d140a1c0c21a418983120abc2c0418995be236409c8a5708b21c546218787181a2d146878c790f3a2a645118099001623540c488d915321dec2458b550e7626ea0c4c8d71316069c3d98b6f167a25f456d8b2d12120a6c3a4871b09261b04445818915da2d645ad899309b61a5c05a877b15c106266018c55121906066388c6d14e20b0a002c005155905260a4826c81df1c8400640c1801a237443788e115320a1c4328823104a0eec006818111aa10c447088e310de237445988b5116222dc1438a9910ca0d1441188250516025c46c862106a20f241ea8321055e2e54187818905820ffc20982d301de23bc01d80c0864323544708a99001a2374143886f10ca208c412828b11b21884450809702720c8447a89eb00fa07b43e0432191421dec5aa826908be0c821ddc4d70d9612e440a8553090e19a43bd88d8818307a406043758b1625cc495435191ae1b2426b89cd0972122c40a893b114a26ec2af82130a01060647088e3001a21bc46e828715322194411882505160f5c46b88d9030222dc57e41818ef60602190c73f0b750b76526829a851b2a0c5488a808517234421c842104d2037446c42878e4200320a0c905051904b6300860311e1037e26b881513f22d5206ec8d10ffe118c1b940758982133c3e5404192aa0fda006c8d5025a01d406e8075150e003446e812d1532238446a804111b21dec04d809f0d96135c40a89f70aa6121c33480df0492284c3fa89d881bf21641e088650e9a195c4e185a70f55037646d8b8b077e2162020c075025a23540208b8b050d010656f8a230132002c0068a6b05aa1c5446a88e115322374218812d05fa22dc020828b034e1ecc59e8749181a01d454388b51a1e31e445888b317f21e746728b4316a2234c34688d9165a06245b7879f0ef62cdc52b89090302293435f8af313160a6c60c871b18021c344438aed182a05ec3ef850d09322c44625889118c231c4538842d0942161c6368c5518b501d646a812d11ba22d447184310282236c03a8905088a0b741df885880eb238c197814111aa01d446e812d11b610c445a88e301ba091c43440dd91aa0efc42c407591c2003446a8431025a0bf446e88b70082050446d803b01ba22d447188d90ef601d414a832f0082))) (q (q (ReplayFast.packedGroup 6 0x23645968438938b2a1c31684449373236c2d586c912fe0c824d7c8e10e0612c24d2c8d711022aa2094c8b511b90226044812904d522ee47084ab0e061e3445d4991876e08f4503497b928a267a03dc2f900f525de43c887f041525ce53b85950cba13c2416c245105924ce1db82431265257635086a50aa525363b889b889cf2394205832f09cd148e40a852283af0cdc26b81d6921b238c20d832f14a111f623e82ee8ed324bc50b47099892318444c87cf117a2434384429f80ce241a080c75d0ed20bbc14f81008e571b5c4ae877918410fee4e28c6e80db1cac036404191ca01041fd4671826a04cc33848cb8d92171227fc8df11a213fc3f986af0986232c3dd407b91a203ac03d826a90670914419419f91aa046c0cf8176926705444f7419988b206623f3c7e710362352487c3cb1311108e21188e2920326c410f827091db043c07e828c8f9b11b435a85328b7709a4242890088831104582809914462b7c56e8933160d10fe468803d087d123e3e688e485db190417643c5878a23621d4c8df0ffe0ea2228c5bb11bd02de48780b682571144247408b91c6236c0958915011625023a2c45111d903ee07c80fa8403080446a447988f223722f8c1110be11d0e3a1874485870b0c46c4713813e2e3a280c8a11299038607280e0892f125c389420783c6081a1ddc50111a105e60bc88dc86130c241dd4287850e2392145c28b11c9113622688de86eb0dd446f43f787ee237a33bc8b711b919ce1a181bb14391636472858d07e916e633988da84af16e447242398472095a1dec1eb07790c8646d83210ced094612889a487930d041e4477b8f261dea332c66513c5233e17a88ce828710bc1228142803b007400c81a8925f008c00f81a88fcb238c197823e81bf037c13444eb8ca6059c34e86a50c95074e19486cb03a50aa665b87e4830b0aa4275861704da10440c248cb932e2d3a374c8cb11a9107e20f86e88beb0ecc1f1419993e617d2044c199009e02221c0c8e3070224bc1be491d866a24722bec8d510ea11b42be472584d21c9425c83328cd7198c13684cd0ab5041624285050cd5040601f827281ff040408280ff069125be46a86bb1365257e4408a2a91fb237c17c807905891ca639488fc8a33146446e49299252238a027c199009e0642498c9310325256e19788e2912b154c079855e8e1b1c344f1469591aa1ad434a44558c5a225422a4325864a099a389c07d0e25095e112820c846708cc12b875e927308b446e492d91c62334494c2231535243666e8ccf148a29c43f0cb7d18e51d363a688d88beb2bc446b88d515ba17fc2fa47dd8fba1f8447848f591c6106c52148f3883e229c1fa481391c6204c13544e384d6086427148ed891e0a6a45dc8e1101e170244fc07d092e112244bc05504d501ee03d80bc88a723ec229487b80f202f2043c071010d21a618c8135135d219e48981f704d9139e27388e4877b0c241de470d8e32235c5798afb0e19212659b897d16a6234a422c65716a9123e22c871915f61ecc59c848f16d223620b9c17311a9210666e883b8e1e06ba2b2c8d7033202b446444918aca24e2234c71f152503ee07d84690bdd0f1624883c482ef05dc46a430f862e0c3c0d241af902e202411680ee83532c1458381af11aa17fc46b89d5035120ce17a8a24881f02ec3ae43bd877a103a07ac72501ea09a2416c8fb076e0ec2003c6c3000d139e20d84e690270d2411183808a4f23443ff846d0a4d202e23685d28feb0c1c48f47cd91c608fc20d834b0e39107e20f88e08f8316c4447419d91920672103c207064224a23dfc77f05c51d3625d87108c1b1ab42cf85d68c1713040a044758d8611d21e9c3d3116a23921e9c8b707a518163fc853087a722d419a824f045a0f4c302860b11a213dc1d983b1159a23643a688db0c1a238a305c24f045a0f4c302860b07660ec40ab84b30efe0f24471420191b216642eb820109e11ed62cc82c28f57316c3988c6d158a1df2306c6ed050e18323d3c4c30e211e8e50882688f17156c4bb85548f13238c0998a38835306a413546058c0a22d4472436f8b0e0dbc6364605849e0cd421786048efb238c664852f13ad181645b88d907a624f410a8605076218344688acd09ee1a2c3a688db050e238a3a7c62914e516ee2dd84ab12dd1d3631086cb11d91d062528a3e8c1b0564306473791b607e437c470d8cca1bfe50587b286230c4417246f991b6106c09981d28dcb236c20d8a1a8da32cdc362ca4b0535199638a87b312f6116a326c6cb064d18d6471812907162502306c15704cd182e02888ba8c0b10bc19a893d076205640ab82150efe12ca160cb2d166e0b0446c422d886222d4472421b845a086c432460396c62b0a300c38f188517c607c859d0281169e437872110c914b646884690ac61f3206ec8d109fa037228cc4f715fd037e36580de8a0300ec17e87be89c31cec17744d593222b52268cc2d02f5060662d818089971e1c5fc44998dfa1d02241c775138d11fe17e891e88f3108457f42f385e60c3c1734463906620ec4324447853610e659b8a4c883b1c1459543a9875228f21e8c4ab0c1611d21e4c24d0a310ea637c88ac86eb1ffc4ef43678996162a03bca6b0c9900c601883cf11c500c603b803085070a0c46e407791ba22dc03b435f950e18b41fa42cf8792) (ReplayFast.packedGroup 6 0x319a014c8e304460e241c04017910e222458d8c18802323640088a6b05aa278c1608abb13162b7c543810d002229ac16a89e30582262c46e8abb15be23540618a5700ee16f457880ad04a202b40088a6b05aa278c00b8a1d002a26fc0088a6b05aa278c50e80af0572004453582d513c60b0455d8adf11aa23744c580c314ae206c54080ab005102be56f88d5058223744c58abb0186295c40d80ad015e2a0433b8431128e029c014410d91b61b4455b8ae702f22b3c50d40af802229ac16a89e305722872014c01114d60b544f182c11316237446a8abb015e0afc0568adf0186295c03b85bd15e2206c01486ed11c502be056801114d60b5456f89e30582262c46a88dd002e2aec0618a5700ee16f4578881b1502027c2838251143a12bc126810d015602bc01486ed11c5043621889468053269c46a82110206232408d810d0dd2060c1a68b6f029600a414d40ad8862004453582d513c60b044c5888109162b7c46a8a2511ba005c55d80c314ae01dc2de8af110362a0c3678a87038a027c28385350a720724440848b126e07345c584b30466053c4f2856f031e02b20e4c23315062a042ba828d12fe16a42c541c5802229ac16a89e30582262c49f88e081871b3c28c40458ee601aa015cb2d1091004647188d50056004446d81bd11ba072400888db16de0a6c59688d9138e289456f88d5150e0a0c4f182c10da22cdc19181c50b4a16f4578888111b2106c54381790186011446841c991ae0ce40a782c11316116452a88b7147100460088a5508b2278c54388d10582262c0bc88d88053072421c4011938e00ac46a835114ae11644f182c111ba262c4408677012e23640088289029e00a451e44df88b216f2008c35114ae11644f182c1131600ac5b7829b0022020c5128a21086212bc04b869f0872137c40a88e089bf122c44084df145d0d4646c802b11aa2a1c1a8814f11ae05e21a8c5f10056020c04b8a21002a0d420c3c81d0f61004654c89c700562b7c46a8a87147e00ac46e8805030e0ce4160898b116e0042402c02b0106235c33b88d90482201251fca210512053c013802911ae2bc446e867711b205e414188d113c616f416085a506461b4451ec43111ae2a544708a3d11bd004622c8a550022005451cc0970056020c2188b96938f271c45b88dc938f2bf446c8a8711a2295422c89e30582262c0bc45f1916e2372015c02b11b1157e26b82e1902a157a015c2e10055159609989da85c322dc46e402b8aca00ac22c82e111b606ec52a88d508620bf404b84b305ca03644fe456585c22e2c46d42e18056116452b8a8705c2237427b87fa85c300ac22c8a570d5e237204ac6af098622842f8402b93c60b044c58adf012a2bc42de85a511aa15944e3802b048e090450e402b91ba236419186d1002e201450e84310512238417082af11be00ac51e42e18f7a28e4170481d843e207251ec77b091619d43ae4a3981b22792402ca87002210c4402817911a1201604b84b28f871dec3aec65709d9005e0078017143902564f1809516de10e414d436b80962012119c8e10e0608cc3ae85c1057a1a7a1a8ca13086212ca110c72106a102564f182c113162a1c46c809502f10756364862308f1025646a88d10cee10c404a81bd0376284a04ac0970376025425940c38096236444181bb037a239c25788e104421c0c18c81d50186284c3e1422191a2025c59584310d3d011646c888315ce1c1c02588e7044a088447081d501d623241358815091600d4022836b00d5159651e8a3911b6236420d8a99144a23542b288d9150e0a0a2b2c8d7067204cc0fc86d11106159251ec9e3058222044c54a3991ba220419c82c11316116452b84f70d962bfc46c4a2f883607341bb41d188460742516c2af0b0128ae46b813314590cae35f888b183216c41954a25865e238a368cb45165a2dbc3684005800a0a6a510ca87143a23644f18283067128765c288e7087127de57d87b2838b236c5a281c513ed117e25c845f04d1286e52b87e69423284c506c2fd0f7d281e5b7890893ef2d6452542c185822dbc14d49cd964a23424b8c2fd1511240e3c48381063204d454c890289db205427687409017237436785c48ff72374365836c8cc72d445b3460f90ea202a193c6d9064d18265828b070c12183c478455b9102240a2abc61d139914b607b852c8a67130c299452d81f225c225ec6630979074e3fd852c8113155c2ad833703a501a608e86e8809f236c099804f0dca1be40348088897b1abc25e41d1826a07440b749db93b6235a4f9c8b511c9270646d86cb09ae27024edc3d7032118f603e86e28b1b239420d858c897f18f447243db897e276a004c3db00110f1659683c48fbb1f7463449ef95ce2b3a3cbcae70f2e1682481ca6f11ad12f625e890293cf0ecc4f748c7860a00ec46349df876600941d849db8ac21f5c5bb474f8e9e23624c8c8db0266127a3a6c33f13211a5e46c86ad0e99052655a8148880b09a438f840486472c1c5828b5916b6220c34b832293b33054395c6d70e56308a4ebc88303a9210666788bf1081275640a864c9313055412589e492eb0cbc4c48364922f0abc200452791a2245c35d84c312ea149a0eac79f0b42236c0018ae704d501d64bf84ab00ea09b2033c06700e607524e6c61514b606a24e3c8b711b90c4611d83108873)) (q (ReplayFast.packedGroup 6 0x247a234c4230836115216ac46904d106665fc84f308e2285c60a892f15ce30042ea86c4818322dc06040d785aa1ecc22d89350b25030640e8805126a210447280d715fa29ac43d884111ca035c57e880515e61b3c578819916de29ac40d870d0e92221448487f1045a238417e85e117f22b7456f803b034e1ab43d988b3116221d40608251013e297c4a340c1818220045a2866316b619b44c98a7d15ce18dc567804d14ae11b41ff85db03ce06dc2f185fd009201ac2c1892490f70b543d948059082239406b8afd14d6206c57d8805103a1ecc22d81a715ba164a40ecb6f03322cb43ee480583322dbc42088e501ae2bf453587e7165a1f723f3c81b15f6116c0e28adf0b25066642088e501ae2bf4535881b165a026209cc13911bd035e06b81988a7318c42ea8adf0bfe14e456e41398dfa228426a81388fbf169427ac79b14ad06665b7819909ea1c5c59687dd8b12201227ac5a514ae206c5358a2315be2b7457984f515e1066638687150e9206623e6c70d0e2a1d244be881c8f4f2644471404d90360132238cc2f08e11d866178b1082f730bc0bd46c1985a2c4200bc6c1002d1c7e3608c1a8d7f1afc00b471b8d7e306a38ccb6515850a6e5b2829a8883110459d471788822cf2005c4410015026604c8b3a8e2b026459e470d8132002a376c7e70e2d18fe3f3871a8c631f9c59c445988b21c522d2c4590e310b5616a8714878b18c44b9404f809e235a095c12b078913ae0b084ea85db18fc1764015802a1692086c10d11c907560ea88dc8ccb0cb44f344ff89fe2362329cabf11b918f631489b88b7712e42dd45bf8f4e23622dec5bf11bd094e12989708b1b22dc46e4541822222ea22ac45511c9038607180e087ab22d44724359829a1bb218dc8b511b90b06267858c82372a6408d4207840e236a10bc0f90581035e32988410bc22fe42a080d70e1a278c391831b0c5618a4568871f0e46122c47288b711020d6410b8b2b11c10d6657a8245152e238427688de8637035c3328add0e1a278c38c81c50e461ab436782fd11ca05e42e285bd0e4222041ea88810e42122c36782fd045a2184122831b152e0b8c4f4894d13020d6447088df057a1c0c39a84ed03de228a1eacaf511c60b4c20d813311c2238c1a288810e421ab42458b2b13761c1c382847d163a184c25c83d501fe165431e80bc8a83236c365854108b2146452b454196de1c6404c8761110a24243f88b2d167510164728a5f0219035e22c8a570d5e13dc47080d70d9e0db431586290e3e10143828b2a81af239411682d514d6238440a845914ae0bf446b83390e461504543862115a21c1445b88e30e6e1f7419b80d7055e0af43e482e511be1f4c1238a5f10f5150611682fd0a82116452b86cb0a31150647188b708b2295c27b86af05aa29ac3ee82af11be130c3ff836d0a821f323eec2e305ce2e2c06b87368ca72dbc04f809714d60b5438c80990ca6025c53582d50e32027c42088e50bc22fe43ee870d13c619943678723038a2b7455f800108521dfa3eec09714d60b5438c809916de1f7c59e888512122cb4424465391b62d0c3b086210d96221448487dd1002278a0a4c65302911c0647087d30e02170239fc46b0e7e1cf42284887953208fa43dc7ff11aa15f42368464908322d446e483d965a2592402c749100906664428b2d033120764848884900b066444247eb91021a6a2f0c5e115be288c04c87eb16de115a2f0c80501321104511871915e62bc456e82d508b229ac52b85e111b213d646e84f70d6a1b3c470881500960db4315862909ea195c38289e88c9f1cbc327455b8ab6235a40dc2d50e31193e243864e900b2dbc3f584568bc3237404c844114461c645798adf05aa11645358a570bc2239445b8afc8fe3236c5a1879f0cc51e5e441801d0c3a1e5a3f5c00b0e922cb459d47df80162cf43a447dd967a2d4446947cb85ca0c5447047b191ba1e6e36585188ec32d0c46d800b10a61d243cf8b2f16751cce3c888e08ddb04bc37a42a9996e22443e7899d055115ee2bd88e08cb30ed447d83b08c6720f42da431b81761fac0ffc2fd048a0b92043c8df043a0abc043400983fe0c6c00445f189722e222f7ca9f13d906b646b81ad0bdd0e2646b83d702660e240fc8053126117be46b81f9136916fe450863284af23943c888a704ad16f6283880a8b6b00f401d85d085270a4c47245a995da16fc55b89ee87f731143f683fa8b4b23443bf887a8b1b130434087d70f9514e60d388d68a6b1fc436b450d8d96236a23ec8b31162136a23ac79b11c9119635784c30bdd117641188d90cd210e6568869687731b5c2868b1b0fbd0e2646b805307ae28aa112c8e3044a2a6a166cad111b90b2e16682cb03490e06122842f07610d6639987390ec10d4622e847c869b2a1c0bc88d885c3235443b84650ba10b06088861e855b0efc46f821d14da0bd446782ad010d0ac646a887107710646498819085270cfc2c64283948a2102108c8db08361962018c8df042200c2126c8450cae1072111c48b05c1084610f863a839b0bf411d8ae2839300ec1db82fd048a02c20e2c8d715e217fc4fb4199909224220bfc2b102fe27720c1c35906ba22aa0a5c5b511ad046e246829309d1043647384448187236c19086cd08e902be1e383cb11dd02b619686188157066438d40778fba) (ReplayFast.packedGroup 6 0x29ec5278116801f08b400743a3984625e2007c00f0d950e665fc8c4518921f8462d8a71085a12842c38c6d07f60b441cc439f913614aa05ccc5511c221e43a58077184631c42e4400f96ba31e405c800f19ca2fe462a88e10bce2bcc0058a2510362bec42087170e920ca4357848d11b62d140f0868d116a343c5b789090d7e0e7c46f8c430f3a16c444788e30b7e235456f81a71436164c2ea8c0d169a16b460089ef18be31c4538842d0942161c6368c5b189227645968558873f22d446d82af11c6106c2c0439b968a2d344f3871880e30874205807081731b2c05c832f11c501e646f830500f20eb205cc8db0172237c20582af063622e21b0c3dd13550d6e56487970b590826208811d06c102e636580b9065e238a05cc5e715e6002c512881b15f6210438b874917f207843468b4511b6238445b8c7901721e740078ce518aa153c2a4835b034e05340a788b516de0ad452f8d0f1212310c1048b2d0d7e2b7c59b85b10b262d342d68c0113de0aa21adc5490a9e179c579800b144a206c57d88410e2e1d245fc81e10d1a236c47088b718f21e740078ce518aa235456e859304120abc6218b6f0d16242435f85b10347343c5a281a311b50826470877b09861abc0668481090e2384167874f09562a3c25287c8835f2fe41ad41a385522cb459b8b4d13ca049e60089ee81731b2c24686af0bce2894579881b15f6210462a800f19ca130c470879d035e236c5a288b3116a22c445b8c7916de0784484800b0e2e1d245fc868d0d7e343c1948127077e32dc5fc8af30e2e002c4718cc9032a1594197852f034630345968ad7166e2d341cd811d089213c4208889d019a082427182af0a56220c05c439b91c60cbc5fc839b073e310c0f285b115920aa46008930835f06bc365435b86b6276430a8558835f123419485e7144a2bcc40d8afb108231545fc800f19ca23843ce88d515ba164c46d8b45116e31e445a8b6f03c2242400587170e921a3435f81ae86b72fe460a89d90dae1da42ac41af9a1e238c2b2841b181a2cb456b8b37169a279460086c7182a0aa42388a2d18850566243874082af11bc259400f885e22d41ad800f02ae0544254415791be0f7c286400f8d960d6c1d788b7010e0f4c60688e10f3a130c65b86af02a2179c5798a2515ba164c46a8acd02b20e8c0ab8bf90016206c57d88410e2e1d245b78457116a343c63c86a318aa236c5a281e1056a003c0668909188610ec35f8ad7165a0b3c2d88b370332223c5a68c5f0f9e27946388c0114e2305452288e3199214bc1c588bd199e285c66e86d7035e31243d54665827e04ec2e944a9938e23521adc2450cca238a007c215043a087c26183350d5e033445c835b0e9e0b3c007837d095212ac45684a5090d021e19a83b3010d28be1838372810f091404342cb91be087420582c700e20b2a4cec5d5133928ae2ea8b72895304f42544a258aa229aa510c06d0e81286e09983d7032125e6606897893c700043a0412b93c604aa4f7c71f126114ce3ff85328e1330042798c150dae1c224f6cb45169a236c30187190f2e279e596855893cb16b44f1c7971591271e35784c30e211c266228708937f04f409d8532907722f4279883a8d8b0cf453646498d962e0a254c13b0951090e12183b0858f237c10e840b058d0eb646f821d08160b12034c8d9114204dc1d680690c9103c636780f081cb038c07286c49373234452a86a7009912764708c550f3a316c6388c6d093926d64888ae7110619ea4d5c7a109e520ee62f8a47107526765a685ac8507317c4488c710f9e29c4141429f882e104c47740738f3a315c62d406b80e60a7a024c1a3009201aa446c23b11191c6e600871a8a671abc2994993881622e24c8c6ad0e461d3c134496391aa1ab44b1411391ba18b40bc408791be102c17a8086801f003c4738112897b12f4468495598061c9a125c24b02b219921bec24505fa26421bcc8e306f225541be4991885e1efa4c5c6cb15190526245814901e12606122847e92e70edc1c046c789a2016c0bd46ab89ee1aac363487b84d6128c43d41c588b2071456f487b85fa21ea4b8c32f093d24f62c98558926b24441fd85868fcf2bc43f345578aae1562498c4f308e2016e58d8c14808f016c023819291fb236446f88d108ce130c3d7445b966e116622c87b308b624d426f48d391c2135c24148cf865e238a464ca0908dd185e30b84e28323064446b45ad965a16b446c48bb8d9e122c27548a391b218843d2816505811dd634e850f097116b6564829b0f3e2d142ac446f91ba238c20d8247095e2e2c45a895285970b2c464406983da01a2206c8e30a5e110466480d70b26212459b89090d7e2b5c2d884f311221f3c45e8c5f18e229c45228ccf19ba1c3c20680ef08de16b43be8cbb0b0e31b462d8c490dae30546008b4d15920a6c3cb85588d3323640368ad104d2165c278468f94321a3c34c877511e1056e210815a9113237c10e840b11f92216144845c90f700dc47b487794d61a9c2e348418f66282c06b481d8ab2282c31f480591c21334560472d90ee26aa385c8df11421eb21e8c7d5025a0f42108c1bb04211b1621086b50e15183630688d483c31c544be41d983ea078403f81d88c6f01f4322448391c220542584365890625fa1b0c365127a0d822f0cb4d0c05160e12482fd0e5a))))) (q (q (q (ReplayFast.packedGroup 6 0x18a426e81dd0b5d0e664b388d50d5a26cc08f859f10e221cc470877b02b2135c33483038d5a0e64161425985fa12bc3b44069916e238c0a888d1091a01a446d88e102b20a54464817511d2241445a84be80d3295c2d288d1000e054445b830314d6122c5798afb10821c544b384870902238c07a8ce50076069c63c80c117f212343cf86210d9623843ce877b02b2135c45a8669052a2c9c6878c5507ea08ec6068b2d166e01a412c85930b8e2b7c14686ad07310966237884911162dcc5a1860304b10fd60ba88e9120a12bc1fa88f306b90e661e289ae80d3285c00f806886bb03b44d7897e84b308ec6068ad7165a13442ac888f1702300460a86d70d82317c6388a71085a12842c38c6d18b6312c206891080d33084563825909821a0403443038aa2151c470806d090e056456882950606025c17e836b05aa0db2181c8d50d5a0db216ac0d10cc10a064978ace849f295c26f88d10ab216a2105c03b060a08744638943163d078e67288db16861e7c2ac8aed073222d4687415191c6237c197831b160104f61a083430ed103d61e7833f02a1001e00388e2818717245a6400d8c421c4a003c8d111c2001c46d841b01862284006832f027a236c20d832f122e112c1fb86fd114221bc07a872102b218a42cb8a611086078c1c68887016904f646a859f0e5a0e343c4823f1532169a07ac359065e094445a84be801b030c00388db083623841a2882108960fd41fc883506a60d74103823f001a221452f40c3800e236c20d88df065e245a003c8e110de2344310832f027a228437e88b51602082c15d82bd07ee001c19788e1027a22d458088a110de20d4061820b05720aec468848d06b22e1c257877f12d9030e46a86ad0cca093a003c0f5057a0fdc197848d06b212bc14085a7000e2a64280884f047e030a07ac8d50d5a167c39686650e26175c1708a53040a1f4c11a84510276170407a80bb052a0c0c4148006849f0b8433484bb02761f4c0a0420b865e238409e88a10c4221bc479820b05aa082c19788e1027a22d422288f30dfa2284437824f0e4215045938597108612622a0c8e1027a056216ac8d50d5a167c39686970cca1c4c35e886705c208d42a082d514c2196c25880bb0969126631086cb11a6259c4ac82f70ea61b82127c24f0eb6169a105c8e1027a20940ac420791aa1ab4170845c827b0cbc46f88b51601030e0f1884b108e19fc37e88a10c42081c36186cd0dd6170c45880c2827712ec3c98986800f21bc39084d910ca21e443f87530eae17043e887d5095604f409f813b09321ff4375820b0d52001a206cb6f15d90a8e29b8a8282b301b40ac415182a225ca140c25511d109d61978acd0a95078625384cf01d9068e27b81a3001e2bfa0c8c48d153217a40c841a389ee068c39e86af001e236c2a488e303c21ffc4df87ff098618b420d832f12a60fe447082bd16ae1c64379828915a1078639e862d11b6238c20d88df055e16020d1c8e3065e1eac39e862911c2068c036815883471eac46d873d0c5a1abc007854911c21e74471841b07ea0af415c82bb18aa0fe445b8c790f7e310c5fc8d0f0c5618a40998cc9091a32dc297894b082a101c13a8c0d0346069c2148933162e297c5c38ce514d625b404e8967151e201440d89b916de1ecc151832a8347238c46d86af001e152439e862d0f5609d4606841b165a1624470879d07ea315425388b718f21efc62186290c56130c5fc813311aa2b7451180990e92068c46d841b165a162456e8a2301321d2446a83f9080e1054099894b196e23843ce83f5057a31542538c7909862fe45a28acd19ca2dbc22b84810916259c547880515e60a0453582a30819068e2a58ce50902122c4b38a8f15e60a0453580d70b26078459b89ed0d1a1afc2d88b6f0345152e1e783b307010a8e1518ac711d62e0a140c2bd11c2152c3498b4084eb106c1fc813307ae08ec4a08a9b091e0d3c140827504f21d6401f8a2e8f7f1cf431688db11c6106c1578580833b2e0c0ce47ab8e7a18b446d88e30836237c15785808ed311bc3df473d8d5e003c1b647198ffe106c261832f1602254c52f844b094e15f425646a391aa2b7430a893c8d27236c5c6891511aa166634985990c891a2e52f895281d32dcc2d6407f80fe03a21dcc3b9189118de57d88408c6b2a1c3168b00897b043c25e45e784160c822f1cb45133917263188a0b0ba9153e40d81e109aa069c46a8add0c6227b2195c1e10f9a24241954549950e0db21d1c74b0eb60e8a299c711002114ae50c863689c7178c2eb44d58baa0e6a264c8e5067e10bc25f424f849e10bc48e422d969a0d6a007c6a1045a003a165c8df05ea0b2a236c40b055e087417a83ad048e090453689bc83e3237c3ff821f09aa27d2007c8e303e20cbc00786ca83e322d4472400f8a562384007846d11b610a40f882bb095e284c236852b001e237c3ff84c30d5e1a8c26441f191be033435181f08993123447484c90a7d07c635788df098607c43ff89bf09562b54584873d09c514ae45a88e512b622d447282af081622e446d86ca8a1b1b5c3b0446d801e11b428682af0816256c34588b911b61b2a286c8b511c911b646a88df08da1a8c299853e89c72c3429944a98efe2e42238c8e508162dd2007c00f116a239221dc63510250ebe5968848822f0bd410e8071058e) (q (ReplayFast.packedGroup 6 0x239415788d508160cbc58083ad00e201845098b870232094c1b443ed91b62d0c3cf85e081cf13ec07343df8d1623921e4c8e5055e045c5c584e68787014450d4117855e0efc205821d065e28a408b43a393761d9438385ee801310ac20c8008873b23941578992804300845c04063996e1a3435f8ad70b622d2c65b867b00c620ea1ccc38d10850dfe48481e486cf002c3a48b2d08810a0e2ab8aec845b207c4ba41598b4a2bec0ac85c70b9208b207ec6fb0d2102965738a1680f7185430e80a480b7234427b80fd097900861f2881c803f1b0402d87608033008400f801911a2025c03d41e5802e0cb42d882828037006c01181e5159104561a1811486bb12e43fd411184820c0a07cc6ad01f204443da42a3802e0a8c196cc0d07ba06ba181c03b077e085445542d58d96117a162cb4d0c620a042ea42b59806305429a42a38b620aa212bc4cb0b95094e4628348842f2d6c10b8b588047008c010867a840703dc07c8a0e83c7043c0888a0e8037006400d867a800f001c0d041d183a2238a09dc8df095604ea0e8c72d071a0cb43c441af89e6132c09341a9904e095a0d2c007034322d447241598dfe1162052caa7035101de1f684970589001e03b83d300ee029446a8a8b023e001c4688159037622dc43887510eb621941a2845d044a12a446f415980ee234405288d50d5a236c45b800d1722237c46a86ad1516047c438859f10e606944704077814a235443886ad000e2a1c468848d00ee06ec0ac8967063622dc45888b310c6217443081a1035e0f7c46f41a196be06820acc8e1000e029403b893711aa1ab42cf887109c62a2c08f88b502b2238c0e88a2d11bd0746471859f11421dec22e872d065e0fd44d6415991aa22dc0de88d11516047c43886ad0b3e21cc543843f171611dc10181d111aa21c4356859f02b2080427889c30cbe16ba0e8c8df055e266404e8470835f23542cf88a1040213c4396891309b61b820d0ca8b007a0bf4129876880ef029446a8a8b10e21ab42cf887311b622dc470807711a21ab4006811f048a2a5c0d288de80ef238446d80a511aa1ab445b8a570b4a2b7422c87150fe21c343a48007140e124c5a18c0d0b3e21c42718af309be2a2c08f85d710e62a1c67288b51a1e06bc3908787116222cc62a81e303a219a436d8077150e151c3fd407794d601dc46d8b6f0ff60a8c0d041af91aa21c445a8d0f19ca2344356800d18f21e7c6068a8b023e167c4398a5715ba11645438bf90d7e315459681a511be311454a838f0b6209041238a1d16de1fec16a8c01024e140c29b8a6b035e317c3348a8318922264432863f0fc21d2c5768a71184610b449a84a080ef1794308807683c7238c39088db11aa2a2c08f859f11421dec0ac832f0cd226b44e18b270e5a04d41c6837e83a31ab454385030ff5069626b89670b3e056422e83028343295c2d284590e2a1fc438687490926222c62285b10c6231e446d879f16860b741ee84f318be22644938a5718062bb4596863e80571c540158a0681a72dbc52b85a515f61ecc46886d10bc602e65738ab7159e171a052c8d1116e0d7446f82f9055e238c003848d014a06ec1d1813d013a22d415a40a5800e069c52b85a509162bcc57d87b30e2a22dc1ae88e3165a21245038b3711a2237c5b780f519ca03044b38481188a238463c8a87091a236c5a182dd0f3e005c2d882d514d60e642ac8aed1806034c4f7800d116a1ab46878adf034a1c8446888db001a1ab456f8a87116a343c35488b31162238c4828a570b4a122c5798afb0f662cdc16e8c450e2a212450389ef0182005c2d886cb0f3e2d0c4b3848111be0be415783ad081608740d080a514020f2462a8a8102a2317c1ce88990171069662288df11a22fe43938535189231843f0889914e210b4250858707f60d9c1058c0c81a7069c57988e3165a234407a88df05f20abc63c8b91152a0e3c1738c0d048222d40f188db0d96237c18482f9055e0cbc16388890816160420180d3170e280420b81d1034a065c54c815083c7311446880c114ae169457d87b3166e0b7400b85b116862fe46008127182a0a846248c611132237c5a18bf914ae169457d87b3166e0b746008c150542236c36588e311a20cbc1df840b043a28045148c551382251456785c703c50e662c985c715be2a0c35685370ff50b5617c8547012e2e5416a87fa86130f0c184435d800e23840ac88250b2e1dec24388e306ba06ec45088b711a2123417e80f5073204f4237886f0dfa10344d6446f9716234401d88b5030622e2206c84307eb2a641d3c38d047d0e8e0dd8b8b02e90dfe46d8a990eb60dfc211849886bb238446d88b718f2238c0d3800714ae234424680c101ea12042438967091605643bd86cb09ae19a4579829507322dbc62a85a515f61ecc46d879f0e2a00ac503859719ca22d46878b430f3a238c5438b2d06062b7c00884df002e15645768c030e3e1b1c44783a30302310c197840b145a28041ae418198aa27bc6248c5f093a06021d1c53507461c9c34d8bf887330aec2578a1311d10d9e5798a5709be2b942ac89a711da0e9a150ca5711a21b5c3958c211846156415087790ade171a0a8c9c112f50216340836680d329c46878084800f0544003806911aa1ab42cf8871136621cc27185d7023e10fc23b8203073223843bd81590cd2) (ReplayFast.packedGroup 6 0x108c51640e3834228240308821068a038a0e8c39d11b5038e071859f10620ada0d4c8e306820892030c0610283068446f82af05f228240a08947000e236a030c1a10862018208bc1a1055e0be448f8241116a065a071c8df022e238a062cadf0672116436480e280c301840d088b511c6106c51688de80c3031446d800700c1065e15782f9048e04f4086418389ea137a003c00711c101860d088df055e238c45a80611331038e28c8a56800f025c04f800d13aa1abc00340c591be238c01488b501c60f240718077116a21c42cf86ad0342237c15782f911b61884389869f10ca2a6444081830342237c15786210e26266447180290822237c184803b055e0be41978a2d077e01e41638071043a105c137814d025e28a416580c5112e065a0c1c89f0759038e45a81a111be238c071841b145904fe352833315a1048e26b878a81c701dc0d0869b15321c8436d87eb116622c42cf88e3065e0adc47181a1065e237c17c82af0d5a236c310871305ce02ec4cc872110e2167c07180030ee211ac03c80710bb604bc1a4813f0e8d038e44d88db11c2068446f840b055e238c1978a0105f21ab4310871305ce02ec3908123116a238c46f81a1055e0cbc20188db00520b4c35686210e26266417c82e7061e038c03c41238d96135c4e0894509221062071c14d025e242a014c1a1086222dc47181dd11c2068420d81a901c62a2c01e88b5040a0ae4014834510462094103823b0e820a2447381830e3900a647081a9116a08143ca88e303ba04cc0d0841b03a2048c07183d711aa2a2c01e88710d5a167c4398afd046a08ec1308a870d4a1a84492851f005224140c1871c80532a1c11d82fd11c6106c17280bb12ba075c037832f14a200a443d426181c6238403b81a111aa21c4356859f10e6238c1eb81a9024607741028795046a08ec17e82b9151600f413082e5120a1dfc14a83ce840f23542cf820684c3238c1eb832f11ee09fc04942359142167c3f283f7140a1cb2102c1a111c6077407183d7065e1f941a988b883bb22dc0d488db01c6238c47082e10f2a0fd445988b111aa1ab4438859f10e6228446d810f0c4218340d0832f0d96077446d86cb09ae23543568873071a08141318a5304c212ac11a880d06f6177a0eec8430df609b44bf81dd06410fd646a86ad0c421c4c54581a11046209417e8afd04760b9426b86cb0e8202ec4fc437b9626113a170c8d50d5a188438982fd128d06a60d088df0862048e0d080e30246236c0a0c2af116a22dc5c888e3013a2414112810c8247068407188d50d5a188438988b71721038e07181a1065e238a071c07711c2068445a81410352238c071841b150e0fe4314862b0cae01b4568812310b6248c38383530c25048e46a887110ca2a641a9823e81c7238403b81410352068450481d105c22354438860d0b3e048c07188250b1e07742ee85af0b660dec45088e311aa21c4356859f10e62a2c0d085bf087e1a6c1fa872c8247238403b814103520f3c42d885f11aa21c445086ad0b3e1174091870312450f3e45088e311aa21c42cf86ad03421a5c09186570df6103443242e1916622c446a88710d5a167c439862105c2167c42d885f13760d9427842e185c2163c32f84f085c3235435688710b3e21cc310869709e21adc32b868304e21b6c51b41a9828222d446f8a090739050646d862111aa21c4356859f10e6238450488b1116606a4450806d0ef6205426b83cf098611843d18651028219a4170858e879f238440a877b11aa1ab4438859f10e6228408781a504b6195c13842e18cba26ba12dc815104a2c9c13686fb0e06210c12d82b3131e1d7a138c621058613c438183650ec906a645b88b31162282446a86ad11b6188438988e310e2167c43988e10342237c17c82af071e0b9c05d81a90846135c36580ed12fe0d9438187630f8e1f6c4bb407991be0abc1208079142106a650481a1116a28b203bc077085e068204ac94d133d01de03b8335034101de03b88e312c201dc04a81a104aa238c1e7841b047e23fc21483530ea903f640a84e880ef03f404a807711c21dec46a86ad0b3e0b840d488e3079e23843bd88a111aa1ab42cf82e10fca0e34334872c8353239441381a880ef235404a88e3079e068446f839d11c60be4157841b047e10041ab807681fb09c407e88e284e309c40d041bf8982133432881bf0f1509c612288d510e2167c35682fd012a238c1e7823f0b6a0ecc1ab8270856f237c15782fd0c6a227c1d642b3902a1d920e8c1a3034906a647188e10f22167c450846903a1048e4398913040209b207ec0f50341025647188b70866236c22f809508be0aca04ac8df012a0bf412288e10ef62284219809f0a0a0b8c13a81a911c9025646f88a10d96238426b881513aa262c09181a50a36147c290809508ca12ac07e42b391b6238445b8433048a115404f85030a0a0adc54a82b288ab27540d286af034209143108713152d0ace15988e5114e209c22a410f821e182a22fc8e3116e10cc4c082750341113e46d86210bcd10ae2278c4a8833069426343fb914a25120cec05311b607e4471819d06d3236c0998684833b24b446d88e304ce04cc20d83d7029a06ec0ce426791c623341128266809f236c2b2804f00a2239a129c4810ac6157a08bc8e511aa045c030c24111be23541df821d05ea))) (q (q (ReplayFast.packedGroup 6 0x238400388b700da238c03781330342106c26186af114200a404b80910096055c102814d037619cc225811d115e1124083864515a224540708a1881131dec40a80b90112090418140b985ae09a2044c4f705120bbc473808881270bf403bc13d05c62e2c222401f80ee01bc47081a1000e068c39480610ef628843348597003e169a048c8b700de045c471406f800e236c3cd406b86521922032c06b00de02f40328906800f001c471802904a2068450488b5116e02440d48205080902460038a09116e069411d88e1034200a412888db0d96024404d809f001a0c540f686ad0f0a0ae42578b871021024647080071412236c0d288b7047606840e686cb0c42018445988b105fa00a412888a111c6251c188830d09660b943e58795052a04bc1a180bb0d3a12e4275812313d61c04548826d077602f42b9857103d207ac03e8a8505920a7c47783871281007e54c885b0dfa21bc45088e307321f92003c8e100c21dec03b81a10052001c46d8a09034a238c065801f1102024405c809d013e241404982490cae0a54181877e81271b3c47088150aa60cdc47188db03422cac3838093031a1be41088b8b11ce12bc10640b9803e1b3c44080cb14d62384030877b0052001c46d8b6f168a28240d2806d14ae069c59680d30e5e217c32b8ad103de050462a890911c201843ce80770342238c50488b5116e236c0a88c4301821dec440809117f21afc2d8888f181a2b5c36782fd102a04cc20d8c791a1e01b4450802919ca22ec069824910aa1cbc42f87ef0cae2b4415d82b9052a165c2c781ef170e055c0ba85dd141e010c0c5818f09e6317c6388a71085a12842c38c6d18b6312436b8c15180225c42cb8881005200ec17e8061034202e400887070d5a176c3af80c7086e051c0b6826d0ef209ca0a0c5a50132198c4248ae70f6604fe567804c81a71b3c44088e1102a01843bd88db116e2824471802903422cac4dd87070e0602e4069818d119e024a069c8db026623840d0841b116622c437c81db066e1ae42a981050d3a1a6205cc2fd03762e2c171817507e2063c0494091902a1c8419789ad07461414270401f819629ac47080770052001c5b78061034e3394579801f11c22054030877b000e236c50481a500ee01b4471802903421c8405c809b013e24141d1873b0ee621141778295135a1dfc2f78091168d02e603088e100ee0684014800711b62dbc52b85a5034e2bec3d9871512fa242406588e302662d1450481a5116e22d40a88c4318aa30340608787111616c43ce888f0e42295c2d28afb0f6629ac40a877b116e31e445a8d0f00da228447181a119ca2cb459b8b4d01720cb462f8c7114e210b4250858718da316c62482b5049e2b7c356859f0e4a1c8c09f81bf104a075c0fb872c803f295c2d28afb0f661c544be8909181a2fe456b80c10d7e068447188db08362d1445b8c79116a28243ce8b2d01a630043638c150542007c0a040b9959202e42d64151952a09040cb40cb85fa238440a80610ef6238c00388db0266068420d8a09034a22dc03688a10052025c1b481f9009623340ab8295029a06ec3398211108a195c48a844b023a0cdc06583a30462198405e81470a5505064488d0f11c606045168c42800f28240d2806111c201b401480070d96135c40a81410c4612e415f889507750506470881500c228240038621034a01b4450802905fa07740308151188600a401d80c105fa238403b81a102822dbc52b85a5034e2bcc57d87b30e2a205450480070c4222dc63c88b51a1e06940368c0d0f3a22844718ce500962cb445180b718aa212459b8a0f1212222c2d8888f040a081c5fc8ad709e6317c6388a71085a12842c38c6d18b6312436b8c15180203a426f8adf0d5a167c1ae86bd104a197c2c741dd8c9a048c34e84b90b2e06fc0ee42078e4213641d1420586820d0c12c414195e601840a88c4311c2205450480070c420694030806d114200a417e8205005200ec06082fd14ae16940d38afb0f661c543f88a09000e188403b88b718f222d468781a5181a2384030879d114233945b78909165a228c05b814100ee22dc47081a105fa282462a80610f3a30340608787111616c444787210b4a00a40d38afb0f661c543f88b6f121200ec5a1881509ae1b2c3bd80070c421e7c63c88b51a1e01b445088e319ca2cb445180b7166e131c26c82dd129a0acc1968a9910b61c1c62f8c7114e210b4250858718da316c62482b515da156426f8adf0d5a167c39283c50e5a19c41c6837882832cdc5078bf905ba222c0a0832d03a1081632681230d3a12e42cb81bf03bb01b425c85970d3a14143bd88b311421dd434c807d0d0619f405e85750aee21b412d41d78cd2228443786fd0e4226b419784d910862a641c6874683a316c444841519412001c47081a1071e0be440a86cb0ef618840d288b3116201b4014815100520be450488b703420abc17380d1017a198403e877506d9054632680df02461dd434e859700fa09c42ba80bc828330343ce8b2d11462cdc50782dd1802305436b818081c707a41dd40898a3e0222030c8b700c20d1441088df01c628241ce40e391b6038c0d08431000d038e0308821068a237c50481d101c6237c504806110420d141ce88e10d96050446f82f903420abc50482e70176018442f885b129a188441088e302a2) (ReplayFast.packedGroup 6 0x123459687950746026455c89850e6a1dcc39c805908a2061410c80f902062b7c062863107ca2124074837e805702f43108815065e235435688b510ea1c8c04982010f2a2ae439f85d10b2a1d0438288050dbe081a010c88115b10056471802111b61884003801500560084128823b000e0efc17e88e3065e0b4c46d86ad0862003418682e3062212cc08c8359025e0fbc1f5879b128225d407f80e2805710c4128823b077e00ec17e82d3005609441df803b01361c4c0f686e9023212bc11c8a1080570c444a384b3061a053408c835902e60fac4ba4015886201844708015116a00ac56f8007165a3154471802101ea3394060852f199231e465b806f102a315446d84d70d9618843ce842301da26bc4bf8481131626142aa809f0ae622d445889771a1e26ec300807880df2b7c0038b2d11c6008407a8ce5018214bc66488e100c21e7463c8cb71a1e28b46218078802b00ac62a806f11b600ac4708c5509ae018421184830e0a10c400a406f886200840038b2d15be238c07a8ce5018214bc66488e100c21e7463c8cb7116a343c5168c4300f1005604b8b2d15be00841df803b05fa00540f686610dd2034408c836a802b238403088db00421e6c04b88e301ea339406082fd000e14bc66486210f3a31e465b835d116a0a54687836b166a01e40688a13002a310a015c8e3004203d40d388e111b60184003802b11c2018446d88b51a1e1ab40068431181a3154471802101ea339406080070a5e332416981a70d9618843ce8c79196e2dbc3cd87df06da151c29d8b2d01f20b0404c8a0f0fe2222c484806f11b6135c211841302de120c38284b9052a16ac1b580d901a2036c18783bb02c60652037ca2d188616c40f282a905ba13cc59b8ad70f662fe457d872112be2bca015c0f911b622d447184310d5a00340448a2d188629ac40d8815181a3154672832f0d9618843ce8c7900de236c45a88e308621ab40068089145a29ac40a8c5509ae1b2c3bd879d10ea1c84015879515721cfc05c881511b61b2c310877b13962014160844d010a22a4382856b0ada2a8406f81cf0db502e626c826d090227ec15985db0e0a165406f402b90360efc06082fd11c60cbc171802b04ba1ecc3cd861914ae04fa037cbf901a61e5455c8921051a295c02687b300de283c26080b881a7206c62a80c105fa00ac3d9879b15f6295c579804d09162204119828c81131ab440a88db09ae1b2c310842301da27044a28483135e19f4341870504da12044d189fb0be215542ca88b30ae621ac2ed406f9a1e236c3cf8b430e1a214c38a87f10d1a222c2d882a909e62b5c1f68b2d166d008617e88db11aa10c4356800d004208ec172894711c20184044806f09ae1b2c31088e307ae0cbc05d879511aa236c55c8285051e0ddc09a812f064212bc4bf8a15134627ec28b4021811201bc03088db11aa22d4356800d0862001c4718a2d1886238440a8add144629ac06b87150fe2030417e8d0f11b61e7463c8c5500561e5413a8ab919ca2cb40108b3707da0a8a010cadd14d6035c46a88db0d961e7c5a188e1165a03e459b8921051a2d3452b80208057238c5168c430a5e33246878c79196e0b8c4a98245048e09040158a1d19ca0792044c06f11c2018446d86cb0c42108c4e08945102a235435684d70d96120c4d7870504da268c2f889fb0b2a1762037c8e100c222d457e843111c6001c0378a2d18860224672852f199231540608d0f15ba1e7463c8cb7165a01e651180990fe2034c46d406f800e236c218806115fa238c0448ce5065e238440a807917f2315460680c1116a343c56e8a2309ae1b2c310879d18f2108c07689c1128a26bc4bf8a0f022e2bf426b881511aa10c421189af11c6188436580ed12fe1204341867d0d5a1dec1f7858306da22cc282806f10a221ac36e89ba822f222c5808c430b620aa42798ad7022e295c22c87150fe22dbc48441178d9613dc129407995ba288c59680990fe2236c03088d501f22bf447080070862238c04488b51a1e33942978cc918aa03043ce8c79196e045c57e8721102a235435688db0d961884211894505ee01e41b64117945a310c069406f884603b425889af00de25fa069cb6f0f36242452b81e508b2111a065c0b90982283a00dc90911c614bc6648c0d196e0cac00d82a2817b106c1978a951716245a05cc20303c6285c161898307160822048c0970096055a044c2751301021e47183d70875018645a8a09000e237c20582af11c60cbc020808700c20ab41df846c80c3001c50488e3116a237c51682af08160104043832f11be102c15783bf043a018457586c506e2083450640879412237c45a88e3065e0e7446d879b1412237c00388b511c60cbc1ce88db0c6a23543568713172230343cf8b4315ba288c3868853152a28b421182af081601042978cc91a1e311463c8cb711c2295c22c8715075e00ac24986cb13822514507888b0b62021c0038a0911c60cbc45a88df055e102c020839d11b618d446a86ad0e26018454a408797f2021c123824115ae339450e870880f3235439188750d5a140c2a382b3098e01be38289fe80c3237c205821d04be2a8c03c4029809a1eca00fc42906061dfa003c1a108622384030877b003e001c470806d0e5e02e200fc01f00de23840d08007034600a4471813308360184036808900c2)) (q (ReplayFast.packedGroup 6 0x2c407740e198b6080c1b1402981ae282c0144069911e26a43e7806881bf02e466e80ef0e1e02c206dcc0d1116132c35f40d3948a22fa068cc6118e5032e62f8892818b317c639400b8016214a05ec70d0e9102e668788c2816b343c40b40b19a1e2022027c3d7009d029e0a488d6812703dc0874091950e14ca044c7d107a1021631580e680f7060c46e4079916a2372038c8cb11b901be51688e480d701c446f40658b322362031c2bb1111018627e864280b322dc46e404d81ca2342021c1d911b500de35588dc8057006c376401f8e5e038200ec3610659006e22c8630800f001c45a88e4802b183c46a400d80f61d12003c01511c6001c0d4801b0862003200dc8d504a210c446a832f116a1012006c6ad11c6001c1eb8015035204cc197841b1282018447082fd0476007404e800d0636239c086839d0896129c1fc848f05b6101c1a7801b0eb209ec43a809f0d5a238c0998941070e0f5c4a588e1006e029c2da80870f4e01ac0f981fb06da0aac31c87d8803b001c11d82fd002a238c1978a9b051e0b9200dc8e3026625041c383d712960a6414e88eb0f4d001e00e800708622354470801508521dfc04e8a5f05a6246c40a88e302660cbc20d894b00760efc46482150da60bac00f878300b21c1c3b980d507461d8c54c8191047e0e1c47540078862030400e86ad001a0c6c04b8a6b013e027462a801511c6106c003832f00c231e4470839d1886006c471832f06360e7462a841b18f223840158a87138a112c1ef827519ca0212015c8e3065e0c6c1ce881b165a02645a286ad16de3154470880b06da2bcc57d884112fa2424015879514be01e2015c7230e42238c197839d1886343c35688e1102a1dec3ce8c79019a043400086d313221d0438384c30b2a295c278847d07461d8c29f885d150633940ac82a280372fe400d8a87138a112c1ef827515ba3394031401b97f2005400388e3065e0c6c1ce8c4301822cb468786ad10362dbc20d88e100c21e7463c880b15e62bec420801b19ca03d43c48a3b048a0ecc13a828b10ba0df4431885704020e2c3838763042a0a943ac401d886200ac62a801511c62384030879d18f2001c06080bd188601945fc808900ca2fe400388e3002a02f462180c10056106c19788e100c21dec63c806f0f2a0aec15c827519ca0074543862d0c520fe432b806315ba10a41df8a5f170e2324144896d10b212341a7888709d90076471800700de09d467282b905761ab40328bf9002a02f462180c10056315419788e100c21e7463c801d034e10a45c68a5f170e2dbc18d88c914d625b40218d0f10362cb400d87b315f62bcc1f3818f14ae08fc02689a70691007656e831b11c6001c037827519ca1ab40328bf9002a02f462180c10056315447080610f3a31e46878b2d003a18545118b6f003611643d98a5715f60f9c579401d91c600540038b2d1a1e01bc13a8ce511c201843ca806517f202f462180c1005631e400e408991aa2b7c21480f514462cb45b7809119ca29ac06b801b116a343a031c62d165a23846878c550f3a288c03188e10ef618a432b88e308360cbc54384a70d5a2054099845901ae295c53584c30346193c0fc89150e6e16641d18ad109da0cdc11887051532201451887a680c72dbc00d401d94461c3404c87490d5a2d1440a8c0d18aa33243ce8b6f0036116406b8a5714d613dc1f3836d15e6153457d87b3003a24bc30e819b0f2e198c48480630af6296a00dc099168a25f459b8b4d003501be00a88e30636024a032c00711c6005405e80c10056238440a8c5508360cbc0308c790e420194391808900de2a1c3168ad10f2a0aec15c827507f21c14672808508520efc52f8b87119225b4246811b074608fc3b9834f00b1022639088e3002a02f44708815065e0184356806f0f2a0aec15c80790852297c5c3896d091a0e8c39a87710e7211f4555845080cb1c8400388e3002a02f462180c105fa2d144708815083614bc1978cc900c21e7463c8cb711aa2b7c21480f500760efc5118b2d16de0244464815719ca026453582e302ea053c02180d70f2a12340cf897d166e0e8c4848b4d0ed61cd43b887730b420164564821903ca09ac68783f306ea0192042c8e3083618b45438b2d0e4220543918ad10e0a27a457984411a1e0cbc25386ad18862d143ce8add14462bec04282170c2a15f433187b314ae2cdc26f8b4d13da15645c082a2810b113443a88150e7e081c2e884810c722e4a03cc72310ea1ab439088e1102a238c19782010e7e17442ca87410de61c14402820709b2120405a826d09562a641d3843480df22d4049402b88621e7c4708815181a315400388e30a5e0cbc664801500c21e7463c8cb705fa030405e8c4300562fe403c81a7085200ec1df80f516de1e6c3ef88b5012223246728a570e1a343c0498a6b01622cb43ca8099157215bc02687b310922cdc48483e905462b243768adf0d5a03e4037407980562fe400388e3002a02f462188e1181a3154297832f199201843ce8c79196e235456e86ad116a343c0498b2d01f209d4672806f14460264386879f16de1e6c1f48a5708b501be31080ca8057001c4718015017a310c06088e109ae1b2c40a8c550a5e0cbc66480610f3a31e465b87210056069c21483bf01ea2dbc3cd87df116a0244464817519ca295c687809314d6) (ReplayFast.packedGroup 6 0xcdc0428031116a1abc261832f08360fe4208874f0cae01841348705165500c646a88e3004a236c0ed804b083622d421883de804b234446b834d0012009446a804711a2237c46c84c30d5e076c47188db08360cbc253874f11ae1dec3678147102a2462012c8d111ae236435783e70012236446888d70c5218ac32b802500a61c145954025804a076c468800911be22dc471832f11b6106c46c862d07f2101c0238c5506be0ae415d84150c5618a4253844b077e32dc46b888109862b7c032824502a620b40c782f113be042c01880af043e07c4264830700861eb4019848b04e61f5c1c88ae080cb310c52a812f15e2048c1b388d711c623643168b2d166e137c0c6849301b616c45a28b4d11be22dc2978c790f3a33246728069065a2dbc002402591a2236401288d70d5e23441f34025804a002446c88d111be01b402388d71102130c35781db11c6236c20d86290c560b3432b801f131a122445988b10d42186c344813509562454076832f11be228446d844b0e16118c322402591be01b446c88d111ae130c357802500a61c42012c04711c6236c46f81db067e112c1db88d10012091446c813900da228446b888109861abc01288df067e01b420d862d06be0b340a98289099204c437a4025916a13140a983b1004a00c410f83070e16143c0cb8449084212ac08e801f0ce609a425f84b700661edc3dc8aaf04e5014e314815b0599011e21881da807f234446f84c30d5e1e74621850f084200fc399878d18f203da01fc8d10d5e237c261864b089213fc3fa82ec802b235446f887111420762004c8d1023e235435a81db11c6236c20d823b062600fc1eb813303f206a40298009008e0054468834d11c623440ed811f0476236c01f813307ae237c02388d9065e08fc20d81f9122a1e9c253800311be112c26188d50d6a019c1e0887516060fe4032834f0956021a033c00311be130c46a86b5084e07642558149060e1eb410f8b0307c60d2c1fc401583260cbc4a58015047e06ec1c3858d0f7a0b9403381ab05f5011e21881da802b238c0ed83d711b60cbc11f83870266106c4a5890d03f2014c0c980090476234448a8b830f4e023c2518047035a0bec00a88f6807f235c468834d1886295408f8add08b2235446b85ff0b4a1c544be8af109be135405e849311b62d142ea8b4d16de16b400b85b103b6238c01f817f0a5e236465b88df0f3a33240508ce5116a22dc06e8c7918aa0462050c17f11c6236c46f81db065e112c20d88d9094e047c46a88d7062608ec46886b5079a07f41d988b510ae131438e80dd082a109c2fd81d90572101c255830716421ef445688f50262087c1c285f5024a07d424f408b91be168c2258666807f047c46b88d10d2a05fc46a831304761ad446f81db11c6236c20d88d9098604e4450819d0bee22dc4d984ab02ea16dc01f87ad136222bc05080a3043e09b44668277054e022c251419d950e1c420bfc43103b5047e0ed819d11c6236c1c488d1069a2d1452a812f11b6238c0ed81b9116a22dc08f8b2d166e2d3446888df11b2130c197852f196e2bc40918b6f121216943e68313047631e445888b307121e7420d8c431992129c06e81dd02ea2fe46728c550d7e16c40348127159200145ad866d09be2b7c367817f12750676025819c823f238c46d838911a20d3446d81b903b6238c45a88b70626236446f88d1047622c44598389083605d408f83071642247c05080a3095e233447a835307f105d622581751481047e46886af11be130c28788a10caa18ec3ea87d10dee108429489970cce0e0c2ce812d0d420b34322811f03be17ca0eec74d02a613120dcc43103b506ce5828b07036606e20bfc8df0c0a05fa0edcb0f11b906be46a88d109861aec42b8245076617ec0d781d8827f303422189b5027d076646f84c3084e17ec25641d799ae33644e8884d0cd507160368624837f121419341af89561fe40d28531007e174a0d2c9010f59021e4d883e280ff235435d846080cf238c0998053010e019c03f41a3878229920d0c2a515c100a6014812e81f3303407c419f865213dc2a4419b8e421dbc43c89ba832f2284167419595ce2b220c8c8d711c60f0c133418f8142114c3de418d968a2d3430183230735062e26189cc830b006c5a640e994aa234441b89950bc500ae07485ff06462b7c01541838dae156421540fb91b6133c34085b881bb106c197806f094e037446886af0ffe130c225863b0de62b441c180fa83032df406841758142028c466411997f204620b9ca5514d6056440e416f91a213dc35a84668093236c1348a590b560c8201cc039009105b604c80bc82c70ecc11e8219052e09e20a8ca5502a223420acca5510ee23420abc02316e1054653586a70155053e606890915ae06bc2798ac9042e285a0a6c2b51891052625583a8828f13dc3678141899a1584111413f981a095c239413d8a5e238a030c48900c104be2d281c482471c5c4be4095902a025207cc3dd01f1046e4eb828281bf339406f4119824e01a208bca0f122100ae0158ac8821f109413640e581ca1162081cce50e1d038e39880b501c503de66488e318aa00744d48a71085a312462d80f681ff23843e9857a81f31344363878714b903de50f84950a5e22f406f40ed8d1e1ddc50c40e7877e185a003c8b7000d039650589f681c7)))) (q (q (q (ReplayFast.packedGroup 6 0x11c28884d311b60d3446f806d110223740bc84f70c522b4429686570512147420d832f07be1a2404540478d9e237201bc0310026040c0ed88e311a2236c157834d09cd00c645a88dc804f000400988d911a2235435d88710b3601fc44088dd02f21574314862b15a2195c334821b0de1007640c88f0802f23544388aa4802723840ed843114aa169446880010d4e29ac0148715020625f405e88d715e6056401888d9009a124c0ed88e30a5e32dc08c8c79168a030c46d8cc900b6237c621879d01222cb402388dd16de0a6c00b80c7150e2e2c01b811f11ae23440ed86af0206236c00084f70a92003c36a819f037a06ec543881511be238c19781a912522a6c1338191009e0a3c01388d5003a004c0b787bb11fa159c29e889d01fe21ac100866a823f0cb40e887cf117a023c07780b101322bdc5388c551351031e52a85a511a200043538a6b00521c54081897d017a235c5798159006223640268493168a236c471811901222cb402380c300b62dbc14d801711ba237c3ce8c430a5e32dc63c81db199231543e087cf117a023c07780b101322bdc53889a9024e03745fc4091916a237202dc1db11c6040c46d841b055e01e42c0403191c2046463c8a55000229ac46886a711ae040c5a28af302b2030c2d280290e2a25f446d81db1992237427b8b6f12121f3446c86af00f200c454381bb037a067c2a48037165a1b5400780470536005c02d81db0862040c0ed88db00f2238c20d806e80b7237c62181390f3a1dec2618711018e2fe446a8adf024e069c0c881d10886016c09f881500da195c1dc87ed0e822c6450f843106a229c424a81d7010b10b4048405b902a303446886af09ee0e5c4e98aed17f2085c336805b0e42066c0e984c680a3040c46d81db1716234446b86af033e06f40dd88e30266099c2188051023e10f2018c07911ba234446c86af020613dc46b88e311b6076c20d8031010a0ca41b681290206236c03c88e303b60abc273412991be01b4568851305120f7a042c1db0862076c08188e311ae1be419b88db08362344018807911ba2364042810311b6076c4718079083601ba042c8df010a01b416b826905120f7a092cc4506c500c603c88dd11a2236435784f703b6238c46a812506520db428986290c56071446f82af0061049646a807911b22374471810311ae076c46886f9066e10c409282af0061049646f808505ae071208fc02713b5046645b88dc818700a4061410391a223643d840a399b6028a07cc18b11a103de596884881c713cc07140919182037a034c09109e626a4538842d072e0d8c62d8a1f092a230404780f701dd00362d280290e2a02f400d868d12121afc3e0806918ce31a416881270fc6003207bc0b1027a0262076cae9001103960bc88d081c722f44d4808f14e203bc065caf7013202c205cc185025502d62d280e5025d02ae3f3881b0c6d028e66f87308143337405a409999ba040a048cc030e3d023e67280b8810f33943fb40698b62032a033c4d1111d01960bd888e8037006c58a403f8baa2c52015c03f0055013e02788d680c30bf43b44053930e0692026c0290a9d012e0b181b4808f05cc0a84043903a02aa01fc0290a7100ce24980da803f24243ee80da8003000445a88dc800300040ed88e3003e0cbc019839d11b500ce46888d90f6100c62058040804b23ec3a6401f8862076a00ec78d148100266648cbd1996337c3be80e2800720e441888648003234446c87b111ba238446c8a550b4a236c0ed801f165a05b404c8b6f03762a1c46888df09861abc01288e306d20024606879d188622dc000806d027206740488bf911aa2b7c22b80f500961164672897d140e036c07c801d112210c401f400183b610c40ed88db0012009400f88e30376234446f88b7065e00c445a852f196e31e452a85a5165a02645b78a870d5e1e745a28c43199231540008add08b225f43e68b37140e2d3406d85b10006033413a8ce500d20cb43688b5b15ce1904021814e8007310c00488db03b6007c5b78a550b4a237c0128a870376000456e84590f9a2cb404c897d140e036c2d88b45166e2d344718c550a5e0da45098c7911a2130c35781f902661e7420d8cc90c961d3c0b8804703b6238c197841b11be23443c482750692247c00182ff00661eba023cce500d20cb41ad84df15e60f9a01fc1db095e234409c8bf91802305435788df0986143c21088a1089204dc509803f123e1b5c17f81e30a11010e2728bf880670134252400183b6238c19783691426234426186af11b604cc58b8b8d0002033448f874f08920bfc21085cf06e500c60ed88e30a5e32dc012801f0012237c45b8c7914aa1694596809916de30343ce8c431992235456f801101ea11646728c5512fa1f3450380db01f2007445a843100d1007e46888df09861abc01888a100da010c46881db11c6236c01281f90dca237c37c8337010a00c4094806d1142130c3578369009623342878269003e10c4019404391aa01fc2cf8ad10c8d00ce09988df089612fc45788f90c3e2cc2018c8b703b632dc0188033116a10c45a2802514aa169457980e511b6238c5968b37169a076c197812306ce14bc63c8c550012237c3ce8c431992111413a8b8d19ca2b7426f89ed0926036c2d88069065a2dbc1ad403391b6238c468800911be076c01281f90df2) (ReplayFast.packedGroup 6 0x48406b405f916e2372001c1290262091463c88df188a237400388d71102092466488e3181a01dc46d86c90c4203045fc8af116de01bc0988129048e091463c88df060a311446e800711ae22041248cc911c601dc46d86c901822fe45788b6f127222d447288e118aa2cb40b48081088217943f889090d7e1f04034803b00c608741df883f0006289c19782c708160eb40358a13163e28a403e808300be1acc083406f996e2cb422087f112121afc56b8939116a01bc4708c55084605a404080fb0bca03c2034cb6f165a11043f8890911ba22cc45888b51272236c3118881181a1b24310879f1686235456e85ff0d5a2004438859f0d62288c03d89f700ca1564306882315da17e40af839f00d104c645b88dc8253237400388d700ee236c364888102520bf4098867512720b8c04f83e111c104c649c847e8237237431086ad0e26046a094c8b711b901de46e8077116a239203bc8e311ba04a417e8077127222d409888d5026e0b8c04e890502220432098c41b11ba1ab400388d70d9e15244a9407791c604a417e809f026224e403b4137971623241a184448267220424587c2826322d446e412b917a2bdc04780990255032e3e089650f9e022c45e89a9011e29c406580ee817f014c45680be825702c4077c93901dd04a645b88dc824b07a40b5822c823f025c66b8cd9072a03ac1dd81eb03d2070208dc93905c503c63e080f082330bf401d823b07b1044e46b8881083a0e92087c8d510ea0b7a081c8e301f20a1450a833081f3235c4408291051e25a40a540ed91022b7446a84df14ae122c07640f5889a0882078c7cf018d037605d880f03fd036e46b848b01ba02ca009cc431212124c06d87c1065a26a42ac8aed002604f401440158a4a0052076c4c30d76193c3a787c281d322d447240e591be13043eb86908127167c356809281c7237c34081e1089903863d6863300a5037e4f0810e81bb235c36c866f0bd502ae5768b2d0155035e21c826880872d1446d8af111aa2b74061859306b5007609e805b143e316c00e8aed165a010a048c36303c60242062cc43024e274c62188df1352031407081c281a3236c3cc83fb0c1100fe0978af111ae171c068401b807e006c49789b7159d03460c28237045d02e605c89b7045d031e65b8a0f1292038a061c7e715e2235c46a8add0bfe164c1174073963201cc06840ab94d62b742c986a3015502f6535859314ae093c30a879701562bb205cca6b01ae0b12055ca6b0ab20a040214023981a0d6c4e98022808f30341ee80468047004c1b1802303c6046a045c90901150246009836302ae2bb2045c32d032a053a044c0b50e2d0216055871680ff285c1b74065945616b202dca71092a0212028c9a903021e74092404f91be1f4c377404d902a029a023cc0d00ca019c26589d280730c9c242896a805329c462d842d143e22f424a80de803b25541dc401791be12b42558186802730340a6400f8162049c5348098801b0cbc25340018026076c21788d10026076c08188e3067e003446e84f711b6106c46b8a3b0e0e000417a82af048a03d446c88d50d760d7c18d836d16ba0a4c007885d10c60bac028840e801b0004471801311b223742c880e48003076c009842f14aa169446880010d4e29ac0148715020625f45b7890911ba0c6c62188df11c6076c009833f11b6106c5a28cc9003a0f4c46b8af1069a111438e82bd0822077400688d10002040c46e88e303b6004c19f801d07a6235c46d841b06360d3438e8411088a0af40ee88e1115e005c46c400d91aa2b744708c55196e23642ff86b50f3a14bc06e80590172110c5968bf910ae22cc4588c7912aa0ee4093800d084e06bc58c8c5b0f9e19b45388a1f117a11cc57b80ec803b237418d88df11c6076c009833f0206236c46888d909861abc470877b003a237447181db00260cfc08188db0836234444080e5028e0d7c13a81ca803b235c07a824b04ea235408680cd0c9e1d3c4f1401791aa237c35d859f002e25bc00a82b1099a15841ed88030ff2145410785fd07fa00742bf403791022ad2018c4ab0c0e0222009c01311c1009e50f89550772316a009c1db0862234447181db0206236c00988d90062237c1a688810916106c01b804711ba05e40a3877b0c52195c02688d10002237427b8013102a03c42b486cf0a5a236402c8c79020629543538a6b005216945b787cd0e2a25f44848b4511b6009c4718047165a25940ed834d18aa00dc01888df0f3a310c2978cb7199203745fc86bf0f821f3c45e808f01de02c404c8af714e226a4093829b1592054453e803903cd01360e584ed05120f7a023c8d10026044c46c403791a2238c0ed80010206236c00988d90062237c3ce8c4314aa16943538a6b00521c544be80bd11aa2b742ff852707ca13545fc84930d7e011c62a87c1009a08ec01b8b6f01d2049a026c10311b6238c46888d50c9e236435d81db0836004c1a6803111be0cbc25384c31102122c46e877b0e9e1d72023c01311b22344089403791b2234446a86bb03b6238c013832f0206236c009834d08360fe4208803111be1e742978cb71992254c2258c55135211ec45e808f01de02c404c8af714e231e427c87f301f20b640ec89f5034500c61a682af0226139a013c1db0862000446880130916205447181db0206009c01888d9006e)) (q (ReplayFast.packedGroup 6 0x1b2404b80090c4601b424584d7102a12e415f88950775001600188dd055e237c470800711ae220400286cf02f21dec27b8141039500762208b4517f2048c00f80ca800b000c46e88b7055e237c470879d1886315415e8c79116a3324471801301822fe40038af116de295c097812312121afc3e0800517f22dbc46e800715e204bc0918b4500060abc621808b165a2592002c9a914e210b400a8c551886237c470879d17f223740608b6f000e2bc452b812f0246242435f87c1116e31e445a89391992004c00488d7110201b409e805b165a287c62d8005003a18a431586a112761734422401d91ba001c47088d70d5a1c4426086cf1276205440589dd0a8a03fa00accb70a5e04aa002cb45025e25946068af111ae2b7c26f8005156a274c1b180a50121004e46e83d50026238400a88e28027237400388d70026236c4408003146a006445a88e480330abc47088df127e141409940158006005446f82bd067e237400388d70026236c364862100120edc01d888102d224e445b886301020bf40a98189048a025c1c084ab043e0bc406e83c707962ae42e089a1133618f4136897f00ea1c1c38284230b1611e415384c101e6280c38583bb07160d5416981250f5205da00ac8dd116e050a009c8dd002622d44724013802600241db803b11ba001c46b800300320bf44a782b902a607240c4824504e6238400e8003003223841228009076e00ec17e827302a60ae44a788e3002a237c46e800711ae220404b81ff156a122c3bd80d9131212cc4738295022a068200ec6cf003a238c19f83b707020f2c20d80d5063a0c7c115822905a6240c1aa8a33121d00760ff809f12ae1dfa00cc8b711b9005615780028027238400988df11ba00241db803b000e235c00186cf00b224ec3bd80e90b9a0bf44a782bb0572054c122824d11c609cc14a833f095e1dfc121898903fe0f2c02a80d901aa015a009c009007620ca004c8dd000e235c440800301822dbc46a86ad00b20c6c2458c7911ca253c15e82af11c2237c00c88dd000e235c46a831b11ca000c47082af11be122c3568881003a237400388d700b231e400188d50636239415788df11c21e7462a8c4317f22bc456e8a230bfe27dc4408ab5057a1b3c4d280db02462dbc4a780b308462cb45a28965011626a45388cc9066a00540118c5b143e125438b801f0f8210b41d9824509561ab460688e30a5e22f400480a1093603bc3f480b10146272465b8a8b0b3e228400580e10026130405e8116803b236c3108071146a218c28284ec8033006446b88d511c2237c47188810d9e269455a80b31992108c3ce8c4318aa23945788add144617fc4fb8c0d17f2036c5a2812312121afc56b87c1065e14bc59680151456008c0cc80730051006646d862100e228d428287c2802b2b7407684df094e0d3452b400f91c6332429788bd165a023c032800f01dd004e47084ab007a01b4450809705fa237400388d711020ecc0ff824501ba22ac02988f7043e130421b80bf04da1f1406780c90152238c55c8779084616144c686868017237400388d7151623543568014800723740248b6f00ee23740038af100160bf4001823b05d229ac04287f112122fe446d879f11ae2d0c08d8adf0f62295c26f87e701722b2438d80c10d7e31e43d0801311c231540b4801911c633243ce8067003a01dc00582fd000608ec46d811b0416235200ecc43024e26a4538842d00a23154470879d0f3e2dbc5648bf9024e26a446e877b15e21ec452b84df14d608ec63c88d70c4622d449c894705d6027c05d81bf00721294380828d0039014665b852f15ee22f404c808701de22d40584049916a239200cc00311be002c03b88db04760bf408d820b11a9004e03b88db0006002c11d82fd0236235401d83b7085e09cc4a3827d013602741a381111059002e45b88dc8007237403b88db000e04a4124801911c201dc47181290492000c02f82450016004c6218cc9181a236c132832f009222d446e404992721e7403b88dd000e235c0b48cb7012e0bf463c88db0d9218840608bf915e22dbc62a8b2d08821fc448486bf15ae1f043e780c70982251434082c1083e0594325401982262382009c09705fa237400388d71102236c3648621127222d445888b3096a160447080bb084605a404080fb134220ac136878f0f261224381804906ca2be2005c05f012e04a41228c790006092466488e300ee236c46e80c117f2001c57888d716de24e417984b511c2315405d831702d21e7403681d514ae02243f889090d7e002c6068bf916de01dc46e800715e2236c46b800300be04a412282491272238403681d514ae02243f8890915ae030435f812f0d922204040879d02d2025c25a83170176315445a88e505e622cc450862318f2332447186210f3e2d0c59689651592274c0238063003201ac56f807b00de004c46d8c211846078c53c8ac70f0201d44a287a5114a0422009c50d00a2016c50f83bd065e100c62d81b30305002e62187c100d201bc6218b6f15e2236c46b81d514ae02243f88909025e237445a89390c462204606879f1686002c5fc8b2d00d6259456f8ac900f6274c062801300b624bc03f406991ba001c46b88e10f3a3154578806880df335c66c8393023d01ae45088d70d921884373862701ad018e31188dd0d92188446a8a8b1002) (ReplayFast.packedGroup 6 0xfc160876d04262a82009c8e3009e106c19f801d11be000c00388d70e4223844e784ab11020004002809705e6006c02880cd004623fc0248013123e267c180830b054e130401f80410d221e3c10f83b5002a02b400f848d09d2089c38388e711f61964144802f005a02bc1348349011a2184434401f8002013c002801b11fe247c18088e10026008c00f809705e607f419f80030e42001c46b8881001a009c192862f0e0e03ac1358767006a06c4022404f961e2372014c8dd000e19e416a401d91ba27cc49c8003003a238a012c00711ae000c44089ac80431f3c012401d855e102c197801d11b6238439088dd000e235c0108112801f24e4007402594d200a2007c05511be102c1578001001e236c00e800506760cf4030402191ba1b244408001012e102c15780050c422b4c5c888e10176008419788e280430074500892b128a0882007c0530e42015446f840b055e237400082f90d96003c00388d8801f235c01b88810916238c197802511c200745008a87102a19dc46c8945009e299c01089470e06027c04b800e80ab27cc46e405380062362028c9c511b900de01b88d6809f0bdc001400b8016298a025c73f0005012609d8002801b09540064043821e000a020c5bd000500fe2268002807b0fdc0014015865e0054201403b92c6000a015c001012e238404f893f11ae001c46c4029917a00a404c802b01dd00e615e84748007000c000402b802a02c2014c015011d009e00a810c804b00540204023802a0a1a00fc0150515007600a88b880370054262401991c2258c07a4015916a2372009c0bb101e1e12007c8d70d9e029a006c155013a27f2005c2bd0f1a251a004c9510b75001e000800711b9001645b88dc8007237400188b511c9000e66488e3000a000c46e80c117f2001c57888d716de253c15e82bb05720abc4708c5511be310c3ce800914d601640428c790016236c5a187f102d21e7c3d8890914ae1afc3e08013004a003c46f88dd000e0032007ccb70a5e1f3c45e800f011e03bc058809915ee29c44d48127159200fc40a8ab90519004e0018c55055e310c47088df0f3a2fe446e80c116de001c578800914d6021400587f112121afc3e088db0f62295c310879f11ae05a45a1805918f21b3c15e894f000a08ec17e8cc911c6235406186ad0636171456487130a0a049c17289a9017629c4216801311aa238426b877b0d9e2a2c450896b1346024c380826c802732dc2978af701a6028407780b1014627240558026801f22d446e400d91ae220403683a480172374003800911ae1b3c00188e1055e237c15e894f000a08ec471841b002613dc1a684c3116222cc1ff800d001600ec1df80530faa1f44255812d1275002e0018c55055e310c47088df0f3a2fe446e80c116de001c0048a6b0fce2bc400987b10246242435f87c1129e238c20d88d7069a003436784f707fe05e403c86af00b231e415e82fd000a235456e800b0bfe164c65b890d0f9e003c42b88630096109c40382a715a2013c136401391ba001c46b800900b231e45788a6b010a1f9c00188e1055e237c3ce8c4318aa0ae415d894f1992238c00280c117f22dbc52b8013004a22d400a88dd11c6001452b80130836001c46b823b1102052c09a83bf065e21641ab8940802b32dc48680f70232242459682a7134e1afc2e387c100561f3c38d800f136e031a009c8dd000e235c0048af114d602143f38b6f15ba164c00d8909000631541578c4311c2237c3ce8bf911ba030435f87c1000e2bc40048a6b15ba164c46a831b11ae17fc471841b00b231e43f386cf057a2dbc4408ab5134a036c0218127135229c4216801311ba001c46b86cf1102052c09a800311c220542458059055e237c15c82bd129e001411d82fd11c60f3419f886110c60ddc07c870703fe0084402809f0efe057414a817d0e820ecc0804013802a000c15788df11ba001c46b8881156a0af446a86cf134a02cc0a5831b0d5a238c20d80590576253c002823b05fa004c172809f120a15245b58b12802b32dc0074013800a2374003810280132374001894f000a22dc0e64005803e237400380050006002446b8881146a0062004c8db002a000c46e800511c2001c02c82af11be1e746218c551992238c63c8a6b0fce004c5788b6f003a000c46e8005000e235c15788e111be238c20d881505fa22040a5813509161b3c004803b11420efc19788bb13e209243c188f706ae0c64383875f0ef21d0a00eccb70a5e2cb400e401f91ba22d44724015916a2372002c8dd000a22d44724005800623744718cc9116e22d445888b318f20abc4708c55002a00143d880050006237445b82af11be23843ce8c4318aa0af463c88b51992238c009800711ae22046068bf915e22dbc52b812f0112007c46e8007000a188400182af11be238415e82fd001200ec46b8623114201b405b88d70d922384440814b12761dec422866f028a02ca00fccb70a5e03dc5968909003e2b5c3e087cf117a023c07780b101322bdc53889a909e6080c55a80da802b236c3d888df0f3a310c00988dd01822fe40038af116de295c04487f112121afc3e08015181a2dbc46e800715e202243f8890915ae235c46d86c90c4205a446f879d188626a42798c211846080c0f18a0f0f0201d44a288a501bd0056538842d002a237400388d711b6))) (q (q (ReplayFast.packedGroup 4 0x1c140a38a5709be2b7c57a81cf0011006646e8007006d005e5b78b2d00c900560038af106cd004e4f988dc801b000c390800d000e007446f88d711c2237436788151616298c01f89f0801b004c00388d711ba0034367848b003a237c00088e1102a27c42668881022624ec595855b11c60414153816711b61c1c3828135067e106c56884ed12060ddc0e383ab07420d242788035036e1aca009c00d0026000c46e88d50e461ab400388d700761b3c245801d11be238440a895f026605840b386290dc5004e47088d50006237439185950026001c46b803b003a237c3828815094a148c40284d88027001c46b88dd0d9e12e4329400d809e237400688d5000e235c00988810a86005401c801d11be235419a800310ea001c46b872111c2273c44088dd0d5a00ec40a804b0766267c00c804309de130444e85fd023a005c45986ea802b00040028980802700040028981001a00e4470800311aa21d400388d711022374356803b003a237c24587230096142c3e1400d91ba001c01b8001000a0054027801300720aec0a988e3067e0074001800711ae1c844708001012e042c2578829001a00b4246895f054e00fc01e841101cd00564c088e111ba236c459800711ae1b2400187211102007446f8039002a001c46b848a802b21f44af89bb0bda) (ReplayFast.packedGroup 3 0xac3e54009927223740038af111ae000c440872111c2002405a8a57006e051c04a40098012003446e800711ae000c3f5882f006e007446f80030dfa228400388d7001a1c8447089cf1102012402e802501ca1ce44c640098012001c57887171992238c62a801d11be23843ce800d002a001463c8c4316de32dc07b852f121200cc1968047004100265b7800711ae002400b85ff11aa0c8c5648013002226dc44088dd0006238c19788e1003a237c458872109161b3c04a89bb054e1db400c86211166038c22580d080332d1441e40098006001c46b800d0e42238446e8881003a237c57880190916052c3bd80fd012a)) (q (ReplayFast.packedGroup 2 0x235c36788b1006e24ec2458881102a00440188029001615e2001c0091272238c002800115fa001c197800311ad002600488d88023027c204400391b2001c00488dd0006141c04f88db0836000407c888c8007000c46e801111b1000e00188d880231c8444086cf000e23840268703173100363648505090a) (ReplayFast.packedGroup 1 0x23744f988d9001e2374004823b000a000457e800705fa24e4459800311ae003447084d7000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800084000008000000004008000000000000020084020000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800084000008000000004008000000000000020084020000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800084000008000000004008000000000000020084020000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 77, 86, 91, 101, 159, 170, 207, 230, 235, 251] 0x800084000008000000004008000000000000020084020000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
