import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba35469855)) (.fork (leaf 0x1b61742d853) (leaf 0x1378be))) (.fork (.fork (leaf 0x1620c416811) (leaf 0xb1d5c2b6)) (leaf 0x1b22844c889))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021c437851) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1298a2)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd1d9c244)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x18624c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x103e00260)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xc2d7e23c)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x6604c)) (.fork (leaf 0x1ea1d432835) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf85e925a)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239454869)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xdedb624c)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xda1ac32863)) (.fork (leaf 0x340580a012223846010) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x134838)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 0 4 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 5 3 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 13 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1742a84d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb9d6c236)) (leaf 0x1b627c4d88b))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xf21d439855) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf05d9256)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d2394718a5)) (.fork (leaf 0x1d21e434867) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xd8daa248)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x720dc1a833)) (.fork (leaf 0x15a2744888d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x109e0c416)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xea1b432845) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc9d8c240)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1322240c809)) (.fork (leaf 0x1021e43a839) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xfedf625e)) (leaf 0x1141b9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f63cc718b3)) (.fork (leaf 0xe21bc35867) (leaf 0x144858))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe3dc024e)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f636c5d89b)) (.fork (leaf 0x16e27c4c897) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x114621440)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 7 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 22 4 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 14 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba35462855)) (.fork (leaf 0xba16c2a84d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xb5d64234)) (leaf 0x1b62744d893))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xecdd2254)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be36c6b85f)) (.fork (leaf 0xd219c32849) (leaf 0x1408d0))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xd55a3246)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xea1941a825)) (.fork (leaf 0x11e23445883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x106e06262)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f63746d8cb)) (.fork (leaf 0xe61ac33863) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xc658523e)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x640a813024043084)) (.fork (leaf 0xee1cc33837) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfbdf025c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1b43584d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xe0dba372)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16a2744c895) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x11161b434)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 10 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 24 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 6 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 13 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 27 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xbe16c2781f) (leaf 0x125643484))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11d88a)) (leaf 0x17a2744d895))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x85)) (.fork (leaf 0xf21d432855) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xce12423843) (leaf 0xf45e1258)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xde1b43582b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdc5b124a)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xba15426845)) (.fork (leaf 0x15e27c4788b) (leaf 0x151872))) (.fork (.fork (leaf 0xe214426849) (leaf 0x10ce12266)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xcdd94242)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xde13c1780f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14c868))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1308b0)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfe1bc3582f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe65c5388)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11762726c)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 19 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 5 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 26 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235462855)) (.fork (leaf 0x1b616c2581b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11a804)) (leaf 0x17627c4e89b))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e61d439853) (leaf 0x14d693524))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xeadce252)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x123816)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1422741081d)) (.fork (leaf 0x19224444809) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x105603262)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0xce19431823) (leaf 0x13c848))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xc4581300)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x79072)) (.fork (leaf 0xf21dc39837) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12e8ac)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0xfa1b435865) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdfdb836e)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023e440879)) (.fork (leaf 0x16a2744a893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x110619430)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 16 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 13 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 27 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1742681d) (leaf 0x13a844))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xbcd722e2)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x110a1f)) (.fork (leaf 0xea1cc32835) (leaf 0x148860))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xf25dd256)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1d21a432849) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x12589a)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1722d41c835)) (.fork (leaf 0x11718d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc214427811) (leaf 0x10ae0e41a)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f636c6585b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xcbd9031e)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xba1340e80d)) (.fork (leaf 0x104a07) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xffdf825e)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e638c59873)) (.fork (leaf 0xde1ac3384f) (leaf 0x148689510))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x128820)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x115623444)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 18 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 25 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 7 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 22 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1742d81d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xb7d68236)) (leaf 0x1b62744d81b))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xee5d53a8)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e6394718c3)) (.fork (leaf 0xe21a433829) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x124818)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1962ac45883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x108e0a264)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f63746d85b)) (.fork (leaf 0xe619c31843) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc7d8830e)) (leaf 0x14227c4781f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x12620c09803)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xfcdf23e2)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63dc79873)) (.fork (leaf 0xe21b43284d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe2dbe24e)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1aa2744a815) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11361f26a)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 6 6 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 14 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1be17c2781f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc0d7a2f2)) (leaf 0x1422744a88d))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x4f01e)) (.fork (leaf 0xfa1d432835) (leaf 0x1498e2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12d82a)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1428d4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xdd5b324a)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xda1ac2684b)) (.fork (leaf 0x16224447889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10de14266)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xd219c31827) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x122814)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x16a2541a815)) (.fork (leaf 0x12622c41803) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x102dfe260)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23d4798e5)) (.fork (leaf 0xde19c2782f) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xe75c738c)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1422644a889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x118629450)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 12 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [10, 26, 74, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 29 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1b617c2d81b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb2d5e2ba)) (leaf 0x13e2744d893))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xe9dcc252)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xd259d338)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13224444809) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x131832)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23646b899)) (.fork (leaf 0xe619c32863) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xc357f2fc)) (leaf 0x13a2544681d))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x6a054)) (.fork (leaf 0x108175) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf95eb25a)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xe21b435865) (leaf 0x14267d284))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdf5b736c)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xee1cc33863)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x153876))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10fe18268)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 16 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 20 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 27 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ba1742a84d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xbbd702de)) (leaf 0x17627c4d81b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe3ec798db)) (.fork (leaf 0xfa1d439835) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf15db256)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1d21a433829) (leaf 0x141852))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xd9dac248)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xea1cc1a833)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10a60d418)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ca1d432845) (leaf 0x13e84c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xcad8e240)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19222424809)) (.fork (leaf 0x1021e42c839) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xff5f725e)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f63cc59873)) (.fork (leaf 0xe21bc3582f) (leaf 0x147e88288))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe45c124e)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x114e22442)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 7 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 22 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1742d84d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe60d419823) (leaf 0xb6d66234)) (leaf 0x1b62744d88b))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xeddd4254)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d21a433865) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xd5da4346)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xee19c1b827)) (.fork (leaf 0x19623445883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10760740c)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xd619c31823) (leaf 0x12de54278))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xc758723e)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ee1dc39837) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xfc5f13e0)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63d479873)) (.fork (leaf 0xda1ac2682d) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x12789e)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15587a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x111e1c436)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 10 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 24 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 6 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 27 7 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xbfd782ee)) (leaf 0x13a26c4681d))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x87)) (.fork (leaf 0xf21d42a835) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf55e3258)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0xd618c2582b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdcdb224a)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xde19c27847)) (.fork (leaf 0x12223c46889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x10d613266)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xee1a433863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xced96242)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x13a2540e815)) (.fork (leaf 0x20220438861) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1025fd260)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1de1bc3584f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xe6dc638a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1422644b889) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x117e2826c)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 4 4 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 19 6 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 12 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 26 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 23 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 15 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b23544a855)) (.fork (leaf 0xc21742d84d) (leaf 0x138840))) (.fork (.fork (leaf 0x760d419823) (leaf 0xb4d62234)) (leaf 0x13e2744d81b))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e61dc39863) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12a824)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21a433865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xd45a1246)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7a0d416825)) (.fork (leaf 0x19226444809) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x105e04406)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b23544c859)) (.fork (leaf 0xd619431843) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x11f80e)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x610a212422843084)) (.fork (leaf 0xfe1dc39867) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xfb5ef25c)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x114a27)) (.fork (leaf 0xda1ac3282d) (leaf 0x143856))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xe05b9370)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x154878))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x110e1a432)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 21 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 27 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xc217c2781f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xbdd742e6)) (leaf 0x1422744d895))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023fc7d8bf)) (.fork (leaf 0xea1cc2a835) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12c8a8)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdbdb024a)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x15e2444788b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1338b6)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x121892)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xda1341680d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1005f93f0)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1de1bc35867) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe5dc4250)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1368bc)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 3 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 12 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 22 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 15 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xc21742a81d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xb8d6a236)) (leaf 0x1b627c4d893))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1478de))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12b826)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3a4728e3)) (.fork (leaf 0xf21a433849) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xd7da8248)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2444688b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10960b414)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xe61ac31843) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x120810)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x18620c21803)) (.fork (leaf 0x1021e43b839) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12f8ae)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee3cc71873)) (.fork (leaf 0xda1942682d) (leaf 0x146685286))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe35bf24e)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x111195) (leaf 0x185703604))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x113e2043e)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 2 4 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 14 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021842f821) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x11e80c)) (leaf 0x1ba2844e88d))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x5702e)) (.fork (leaf 0xea1942a835) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb212423809) (leaf 0xf75e725a)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23a472869)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x14167b284))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12681c)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xea1cc2a853)) (.fork (leaf 0x16224446889) (leaf 0x152874))) (.fork (.fork (leaf 0xe615429843) (leaf 0x10e615266)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee19c31847) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd0d9a244)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x13e25c0f817)) (.fork (leaf 0x18622c41803) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1035ff260)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x108a0f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x10613f) (leaf 0xe7dc838e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1b22644a889) (leaf 0x2bf))) (.fork (.fork (leaf 0x109159) (leaf 0x118e2a452)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 26 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 29 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1aa34c62895)) (.fork (leaf 0x1b617c2d853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb255d2b8)) (leaf 0x1b22e44c889))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021c436851) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xe95cb252)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xd1d9c336)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x18628c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x103e003fe)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c64859)) (.fork (leaf 0xd619c32863) (leaf 0x12964b276))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xc357f23c)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x6704e)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf8dea25a)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xdf5b724c)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xde1ac33863)) (.fork (leaf 0x16626c49883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1348b8)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 0 5 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 5 4 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 20 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235c698c7)) (.fork (leaf 0xba1542681d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xba56d236)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3ec798db)) (.fork (leaf 0xf21d439835) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf0dda256)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1d21a433849) (leaf 0x13be704de))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xd95ab248)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15a2744680d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x10a60d264)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f636c698cb)) (.fork (leaf 0x1ca1b432825) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xca58d240)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x15222414809)) (.fork (leaf 0x1021e434839) (leaf 0x160eba572))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xfedf63ea)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f63cc71873)) (.fork (leaf 0xe21bc3584f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe3dc037e)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da394568a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x114e2226a)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 7 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 22 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 14 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3746a855)) (.fork (leaf 0xba16c2a81d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb6565234)) (leaf 0x1762744d88b))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1e61cc29833) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xed5d3254)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xd219c32829) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xd5da4246)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7e0dc17827)) (.fork (leaf 0x13623445883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x107607262)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1ba36c6589b)) (.fork (leaf 0xd619c31843) (leaf 0x12d653278))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xc6d8623e)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ee1dc39867) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfbdf03de)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023c4768e9)) (.fork (leaf 0xfa1b43582d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12781e)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3544e895)) (.fork (leaf 0x1aa2744c895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x111e1c268)) (leaf 0x3943a8670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 1 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 6 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 27 7 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1be17c2d84f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xbf57723a)) (leaf 0x13a26c4a81d))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x7)) (.fork (leaf 0xf21d432835) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf4de2258)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xda1ac3182b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdc5b1360)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xda19426845)) (.fork (leaf 0x15e27c4780f) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc214426811) (leaf 0x10ce12422)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xce595242)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x7a0d40e815)) (.fork (leaf 0x2022043f861) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x101dfc260)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xde1ac2782f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe6dc6250)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x13225c4a889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11762744c)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 19 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 5 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 26 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 23 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb4561234)) (leaf 0x1b627c4e89b))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xee1cc31853) (leaf 0x14685c))) (.fork (.fork (leaf 0xa611421803) (leaf 0xeb5cf252)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x123896)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x14227c1081f)) (.fork (leaf 0x15226444809) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x105e04262)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235464859)) (.fork (leaf 0xe61ac32863) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xc4d82302)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2102202402803004)) (.fork (leaf 0xf21dc33837) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xd216424809) (leaf 0xfadee25c)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1131ef)) (.fork (leaf 0xda1ac3284d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xe05b924c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1aa2744a893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xea15429845) (leaf 0x110e1a268)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 21 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 13 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 27 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xc217c2d84f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xbd5732e4)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea1d439865) (leaf 0x1488e0))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x12c828)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1d21a432829) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xdb5af24a)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1722dc1c837)) (.fork (leaf 0x13e2444788b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x133836)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x121812)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x13a2340e80d)) (.fork (leaf 0x1021f43683d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xda14426845) (leaf 0xffdf83ee)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xde1ac3382f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1288a0)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13683c)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 12 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 22 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xc21742a84d) (leaf 0x139842))) (.fork (.fork (leaf 0x760dc19823) (leaf 0xb8569236)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14785e))) (.fork (.fork (leaf 0xca13422843) (leaf 0xeedd63aa)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d21c434867) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x124898)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xde1ac1782b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10960b264)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe619c31823) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc8589310)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x14620c11803)) (.fork (leaf 0x106a0b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12f82e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xfa1b43284d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xe2dbe37a)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x14227c4e89b)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x113e2026a)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 14 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235c6a899)) (.fork (leaf 0x10aa13) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc157b2f4)) (leaf 0x1422744a81d))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x5602c)) (.fork (leaf 0xfa1d42a835) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12d8aa)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdd5b3364)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xde1ac2784b)) (.fork (leaf 0x14224446889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10de14426)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee1bc34867) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x122894)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14622c41803) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x102dfe3fa)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xe7dc8250)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1722644a889) (leaf 0x2bd))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x118e2a26c)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 4 7 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 12 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 26 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3646a855)) (.fork (leaf 0x1b616c2981b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb355f2bc)) (leaf 0x13e2744d88b))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xea5cd252)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x398370680ce18823026) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x105139) (leaf 0xd2d9e33a)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15224444809) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1318b2)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b859)) (.fork (leaf 0xce19431843) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xc3d802fe)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x72064)) (.fork (leaf 0xf21dc39867) (leaf 0x14a864))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12e82c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1da3945686d)) (.fork (leaf 0xe21b43584d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdfdb824c)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023c440871)) (.fork (leaf 0x16a2644a893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x110619268)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 16 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 27 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1742a81d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xbc5712e0)) (leaf 0x1b627c4d81b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0xea1cc32855) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf1ddc256)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d2394628a5)) (.fork (leaf 0xe21a432849) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12581a)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x11218d) (leaf 0x150870))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10ae0e264)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f636c6589b)) (.fork (leaf 0x1ca19422825) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xcb58f240)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x7a0b40e80d)) (.fork (leaf 0x102a03) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xff5f73ec)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1bc35867) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe45c1380)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1622bc568ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x15787e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11562326a)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 25 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 7 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 22 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 14 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xba16c2681d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x11b806)) (leaf 0x1b62ec4e89b))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x15069928c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xee5d5254)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1be35c4f85f)) (.fork (leaf 0xe21a433849) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xd65a5348)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xda1ac1682b)) (.fork (leaf 0x19623c45883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1328b4)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63746d89b)) (.fork (leaf 0x1c61ac33863) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc758730c)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11620c05803)) (.fork (leaf 0xfe1dc33837) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd613425843) (leaf 0xfcdf225c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1da1b43584d) (leaf 0x145683504))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xe25bd24e)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1358ba)) (leaf 0x1181cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 10 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 6 5 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 14 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 28 1 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe17c2781f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc05792f0)) (leaf 0x17a2744d81d))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x4e01c)) (.fork (leaf 0xfa1d432855) (leaf 0x149862))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xf5de4258)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23a472869)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x142854))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdcdb2362)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xa213c2684b)) (.fork (leaf 0x14224447889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb615429843) (leaf 0x10d613424)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xd219c31847) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xcf597242)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xea1541a815)) (.fork (leaf 0x20220430841) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1025fd3f8)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14585a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xe75c7250)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1b22644b889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11862926c)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 4 5 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 19 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 12 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 26 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 23 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba35462895)) (.fork (leaf 0xc21742d81d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x760d419813) (leaf 0xb5563234)) (leaf 0x1762744d893))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e61dc39853) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12a8a4)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21a433865) (leaf 0x140850))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xd4da2246)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x15a29416825)) (.fork (leaf 0x1922a444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x106605262)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1be3746d8cb)) (.fork (leaf 0xd619431823) (leaf 0x12c651278))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x11f88e)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2402803004003004)) (.fork (leaf 0xfe1dc39837) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xfb5ef3dc)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1da1b435865) (leaf 0x144681286))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe0dba24c)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1aa25449815) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11161b268)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 10 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 13 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 27 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe17c2d84f) (leaf 0x125643274))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x11d80a)) (leaf 0x13a26c4a88d))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x5)) (.fork (leaf 0x1ea1d439835) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x109145) (leaf 0xf3de0258)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x104169) (leaf 0x13e675282))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdbdb035e)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x20230440841)) (.fork (leaf 0x15e27c4888f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc214426849) (leaf 0x10c611266)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xcd593242)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x130830)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfe1bc3584f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe65c5250)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x116e2626c)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 19 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 26 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 15 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xc21742681d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb956b236)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x112a23)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12b8a6)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21a433829) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xd85a9248)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1622bc1882f)) (.fork (leaf 0x15a2744688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x109e0c264)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f637c6d85b)) (.fork (leaf 0xe61ac31823) (leaf 0x13065927a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x120890)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x12222408809)) (.fork (leaf 0x1021e43a869) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xfe5f525e)) (leaf 0x3703005c8b61682a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1da1b42682d) (leaf 0x146685508))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xe35bf37c)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x13e2644b893) (leaf 0x15687c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11462126a)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 22 3 (by decide))⟩,(low h 92 [91, 90, 96, 84, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 14 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23646b859)) (.fork (leaf 0x1021842c851) (leaf 0x128649276))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x11e88c)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x5b036)) (.fork (leaf 0x1ea1d432855) (leaf 0x159eac556))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf7de825a)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d239464869)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12689c)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x20238440861)) (.fork (leaf 0x16228448889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x10e615428)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xce18c23827) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd159b244)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x4207c0e81b)) (.fork (leaf 0x14624c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1035ff3fc)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021c43786d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x10a13f) (leaf 0x129822)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb155b2b4)) (.fork (leaf 0x1722844c889) (leaf 0x63e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x13783e)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 26 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(finish h)⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe0e416834b088a147a1c0c651126d0dd6443888d12a90d2e48e893e868720dc1a1434990fe21f44aa434787820f0c1104345865e206c1a1c83b04550d0649e86e908a213b4260433f86ae088219ec5530e8d0cee097813104510ce648789030a350cc63ed87df04450cbe4a28817040e206a196c3bb076e0882195c3bf077a0882194c43108720c8e3ec8874862f0e641cf8228862708bc1ed83cd00e50c466f78dfe84c30984613430f84c23092186c26118450c2e1308c208613098460f424b84962cda183c24b16690c161258b328607092c598430184962cba127c24f16510be61278b2685ef093c59242f5849e2c8a179c24f164109461288b0a85d3094458442e784a22c1a172c25116090b8e1288b0285c3002c57d42df84c62a8a16cc26315410b461318a9e8597098c54e42bd82de2a0212ec25d14e10a9e12e8a6e84bf097c531426784be2982129ca5304ce094c522429b84ce290214ac9350f850a3649885da84e724c42d24189926606220b5c92f02d5013e499804e84e30ca43de894684df240c2eb872e84db0d4c260426b8de21a8436e42658cfa19fc4aa406f80de0882093c1271271098660d8001183907860f0893c84b701f4039425992761b744e786da84ab29e453d808b8bb2022c4a2425195fe08f4580424f963a2c7c0c2c1850d5e24fa0c2c18512790936586898f161d06e659c8b3b035b06b40dc893b0d9224f2125cb2b04822cb2084caeb15d22af44c48abe81f72b4c07d8ad48017002c5728ad315aa05c4005825704c62b940848a9315462ad4005826302de2b940848ae715962b3455e8abf15622a841358a9082e32a9c4c38aa882132b545698a8912fa2a2a005c26d0212098c5528257152e0984543825d14ee05c4126824f04a20954125800b1bfa37ec503400b80162852125c24b1445095612c8a2c84a3095451d424f84a2292a126c24d14b505c612d8a688213098c12b816f04ba097c55c8abb154e2aa45518a93152a2a245458a8314e2298c0848253049e290c5228a3f146605c4518410994a62934527810904c909b6131825702de2b3c5688abd157e09a455a8aa3152a09ae5408a7912ea29ea134cabf157a2a9c4c18aa884cf099c517822d1461099e1278a3284cb196c49c4263953208fc54d425782de0984542416f84c6099412b8253049e295452b8a4f1486291451f8a3302de28c2132c25f14c9098e12e8a7284c3098412f825b14cd098612e8a7484bf29740018a5e84bb29ac1178a6c84b7093412b8a58849b09441268a4884a309541288a3884ab096412a8a2a84b3096412d8dfb1bf2281212dc00b142509661258a2084af09341298a46849b09441268a3684a309541288a2884ab095412b8df91bee280a12bc00b142109561258a1e84a709341278a34849b09441268a2684a309441298df71bea2802129c00b141d09461258a1c849f0934512824f04a237cc6f889fc84a3002c505424f84962862126c24d049e37d46f989fe849f002c506424d9436092e4998a16801724bc50440098012273400542498012272c00542478012272400542458012271c0054243801226fc0054007801226bc0054005800a25940034241800a258c003423f800a25840034003800a257c003400180022574001423d8002256c001422f80022564001422d8002255c001422b926a24c44a84229926624bc4a74223926224d44a64221925e24cc4a5421f91a6002a10ec8d10015086e467800a84171f4400342098f9e001a103c7cd000d08163e5800683f31f2400341f18f8e001a0f7c7b1000507b63d7800283d71eb400141e98f52000a0f3c6bf000d078e35e800683bb1aec00341db8d72001a0eac6b7000d074e35a8006839f1a4c00141cd8d1e000a0e2c603000d07063008006835317fc003419f8bfa001a0cec5fb000d066e2fc8006833317dc00341978bea001a0cac5f3000d064e2e18002832316fc003418f8b7a001a0c6c5bb000d061e2dc8006830716dc00341818b6a001a0bec599000505ee2cb800282ef165400141718b26000a0b7c591000505b6003858f00090586003858d00090556003858b0009054e00385890009054600385870009053e00385850009053600185830001052e0018581000104ee001857f00010476001857d00010466001857b0001045600185790001044e2b78008822315ac004410f8aca0022086c5630011042e2b080088203157400440fd8a060022074c5010011039e21f800881cb0d1c00240e3868a001206ec3430009036e1a08004819b0c4c00040bd86220002056c30f000102ae185800081530c1c00440a786060022052c3010011028e0cf800481430674002409f8336001204ec1990009026e0cb8004812b0654002409383260012048c1910009023e0c7800480f30634002407182aa0002037c153000101b60a8800080d7053c0004067815a0012032c0ab0009018e054800480c3029c002405f814a001202ec0a30009016e050800480b3027c0024057813a001202ac09b000901460368000807b019c002403b80be0012013c05d0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x17f636b893a8bf722cc4a345f9849224aa1cac39512850e2e1c589428bef23bc4a445f591e625222f9c8eb129117c645489468bdf23d44a445df91e225222edc8ed1291049609289388247048c49c45178a2e25222ecc665127116fe11785c48ae319a449c449d8cbe24e224bc66112710b9e3318938801300242b8425f892e12744a94037806e25020b8c2e702e22bcc57a8aeb15d204242df817115e604245748aeb15ea19d449c8ad515b22b0c12f8aa701a22aa22dfc937026e24e45698ad91586097c168caa70c4e2aa20b8c5bf05a22b54569817105a22b4c2ed85bf0bb2097c5628aab0596165412a82a704ce16d414d8a3d12d628fa2edc2d115a616fc49b8abf1586176412f4171957a2b0c0b8825e8bb32a9c05c8aa88a8733842a18ce28397072c49d45d186be0d8c11045c796de1be45b841df84d216cc0ef86ee889f113c1104129825224e22dac5b514a10b461688adc88eb11d46e145c388ea37022dfc2d115bd095612a8a7c8b2b165454645bd846e264411d45bb991e0e8464845b997821d4c5e145b799c220f4671459b84d2224432e812481b725041bb80db06f113d637e8201045600141144495980209a45ff43f38e8224fa1bdc37b128103ae49b80ed12fe03aa1edc4f512850eb622a839189d60bc625f89b9096d0b864a18351086215f216cc839106a255207ac93701ea25a407842bd927e17b41ed426985e224fc3d1893884c70b141564257844e089411042518bda197a127c495129109360d582ac84970fcc41e894482df0e444a14169928e112c265846882cf08b42cd40fb82ce05a449d40f9991e0eb464840d990e627c4437400b849a16dc125824f04ba2c6c12882d9057a002c0b7825704c62bec5748afd154e09a407c8aa9154e2bac5748a7914f60364316893681f32a0454a80fb15522a9c5758ae915122a2c07c8657127103ee5518a9115422adc56580fb15c10af615e8ab105c2042456342d985c2042416c8acb15c6002c57e45b783722d12126cb5916ae16dc5a3824d169116de12e8b1705f20c1c174c1b91685097617485b705a22b8c12e82d9159916de57c82d115ba2b4c56a8af715d6262c57442d184ba2b24563826904bf094c556425d84a60af4559425385a216dc2dc825d04be16d412945b984aa29fa2dbc595151d16d64a185b70b6a24e452785b3149916de49e8a4f009a29322daca4d0096293a003cc0d000e303a2d2cc49000a312a297cc57069a3162295cd1d1122346a26fc94109be14ac4a38d93118e365226fc93b1b26137c6ca452b9b26133c6ca447588ea36fc2978dbc88eb251c23a8dbf0a5636f223ac475129116666ef82491bc10b7e6f380091bd10b6615e8ab705be165412b8a92857b0b642cc8255057916662ca8a9084ab29e412a8937011229ea2cbc943187a0cdc61d428397820a0c5e1459595121014545459395d22bac3448687045516464a488f311ea1ff42244473889a0c74239458f929223fc38888f28b1b1eec40f458b8b421b7a2c4c947040a07c445445878ba21cba2c2c6070b3e166a2c1c6050c0e088a24dcd71093635ca0e0c947115e27bc4584199927206640e086608b0320544a2426d89d209b2295c52b0aff14bc4a345198a3225222bec943062e08a401f840e8af71b6449d452f920214bc4a441979272198c0cb85798cde08aa2bbc4c709a2254a2bac653126d15ce19d8229006203da1d8c941098e0ec41bf456f928e133422684688ad702ec05f82208ad3117c22e82208acf250c1c8839512de225c49c436591fa15721a6c36512850436002810f021a0d322b2c945103627bc40e41979272198c0cb865e8ac7024405184868ac30c5c1bc455f855a0adc4d687768abb205c4a245599156251a26cc83109b2209a2abc77f0f0624dc211808701d9155643b89e110f1154e11a89730471154625f89bb0971153e17581a3055d012e02589428a971c1438489548a93246449f44759b7a36fc23a89051289151627484bc8a872124421822a871f0e3c4a1453f96ea2e2a095c12b127114e622884e9096d14ce40f89448a1b1144281c4eb096d140641889d9105d1196489846489ff1b2c27ec69d0d2d13ee25b89c109751236274848c89db369c1228da889cf06540cd866a89b30664215412d825a24e225accb3199112be69482431a5512a66e484a8895b26f428d44ab8e9624fa123c2471ba512a61238dd0894f24ec37186e50dbd125628e89a50a29123e247866489230abc4d182aa891f2744333448d888612da0edc93b0db2076c36b4489928613a41c844858c0a171223fc52d0a3111f630b892710e9079649e84f303c911e66b884951ae511d66de853f1b7d091e6e682471b9d119e2338938887f1fe421f446d927e1fc41ed891903f21d1c0e9822a88cf197c4ed866088cb245c4aa44498e461c8411144478c22193221fc7f7044510f60e0822a886b24ec36b89e70da910ce488891512a910ae105822a868b0d144a244198ffe1c8c30885c4881f250c1c989b5071d0e4e1c98942880f1c7c4a4416982d21a9c4a344058be224fa200c2eb05690ffe1aa834f04410fa64a3846908e202742488228867f0d6c19f41f9904e07e441643db927e24643a043d3926e0b0403d80f0876b0b0410882b083cb079449e43b3929223cc4fc88ee875f24dc04382c101e1)) (q (ReplayFast.packedGroup 6 0x175c3c486248e7b06dc25b4603836e13cc25b457f8efe1cda2a0c5410afd0c9e4a384d512761a94463860284e309c419389448e77250426a803506ed1cde36287768e6b1eec2f846d18bc219b433546cf8da21b3c111444f889e24f436984b8834f069c110472b926e174c33683808413180c10485588e53115c2218451128e23fc2ed408b811624da227c4b913361302226c44d089d1c9e4a4852d04321462392c79b127d1c6603d80ec88b7116c22c82208e2f021c1ef471392760b3c0ad81ca86d300ac0dd850486cf0d9c1b482208e13226444d8222842f085c0ad8232884b25044418425128909c613889408df7132c221826c8d6b0e844a046a989960d4c25e46a79a9a359a185cd3d1a220c2a34dcce719f51a6665e8cd68d2f32f46684695992a32aa349cc6b18fd14be6358c8486130c242974691978e2f6a347cbc717c11a361ff8bb08bbb2e6c5d845a597362eda180c301171506e60dc8b668b2f2d345b3449583722d8217acb4d16c10a9e15386a919d10a9e00386a719a5001e003869b197d001e00386991959001e00385a5192d001e00385971901001e24a82a705ea001c6184495892a31b2153c5a9054e1a5c5f945a98b321a545ee45998ab61a4c5e4455b87fe1a445d943ff87fe1a3c5ce43ff86021a345c6430185e60c045bb42f383720bcc5b1425b845e004c195825a83730b8c0dc8b4e804b003c006822d008a0ffc01244f58df607f427a44858ff2172411787190bd2121227fc23d11361c9427f44ed8f4e16a226fc91f0bb910ee49487c487fb10ec1fe409988760262143c55b050d062e2ad818a84a7094c35a426784a62b64133859915e10b8e12982e309da2b6a23ac4df08e916d62da84748d63137c35847058b6a1ac2377cd6f1b051bb66b68d828dd735bc6c046e99ada3602373cd451ab51b966a28d588dbf341c18746dd99be33d236dccdd19e91b6666f8cf28daf337467946d59966332a366cc8b19411b266468ca28d830c1463b426197ce098235fcbe904c11af65de8bd28d772efc5ea46b997262e9a005c00b17051ade0058b808d6b2b6417142538d6a094c55746b595562b1216fcdd705bd0c1e6ea82de85f3375c6ed42e99baa376a0b8c17116d50a6e0b88b68801705c40058b6c84bb0a6c5a841718d6a0ba418382f902e2097458c46b585362d52359c29b16a50b7e6ec82de848f372c12344759b7611d2358cdb908e9170e6db85c28d5f36d42e144df9b22137a2dacd8f09bd16566c585b48a57361c2ca430f9a320c3a186cd17061912be68a84af0a56348a257c4af1a611aa666786a799761a6e65486999926169663e8597892a31a2182cc3706090c0e61a830285ef30cc17b452f985e0bd224ac007092a14bc6168597187d14be2d28c4c892b14bc62d426197f60982172cbf705c90b2e5fa82ca86132fc415340078d2e0c240038bef092a300a003c00718211a5e5ec8695978a1a4e5d7869197321a3e5c4868d96e60c065af82f383722d2a171caef04cd06e62cc81b906020bcc5888aed05c506e60dc8b3c8b332b5c276caab1581095651f8254862328f412a42df86220b7c2cc8de485bf0b7c6f64311862213b42cc8de289db0b7c6f544df89da369426f8d9a89db13b46d745b58b6a368c26f8d988b6b13b46d645958b2a368426f8d968b2b13b46d5430f861e14ac693430f895e34d2186c30d0a563492186c4af1a650c2e185852b1a410c2e2578d2e860b0c141858597188d0c2e2d28c54860b14bc631430386060c142cb8c44860b169462943038a5e318217bc2f70606165c62143038b4a314217bc52f18bd0bd617a82f70b2e310217bc5a5189d0bd62978c5c84c3098417a849518150bd60038c1885cb0c3c172849518110b960038c1685970c341658495180d0b2e0038c14854f0c2c153849518090a9e0038c1285370a6c1828171162a0bda14dc1b91681099e133830305ea0b94589426783722cfa12ac2cb0b2a09541538267053616d22d1c5a3006e24da345cd9d07b6367a343c89b0d3e1c5c302467f9a1a342c33f8d0b084a343233fc883128910e644b89390872250a037c4bb098206fc03745cf8356098a2e2c22f0b9e1712039c22f00f601ca2c5c93b0dea162a2c2c22d0b0913f611e84fc8cfb08bc2424419845e1062135c26b127519a61a9894285f709a417d4667929223fc44c88ec8ccb21c44ef88788adb0ab44cc82b08493105412484d10ad902be11f80ae8cc71ba449e46618dde24f228dc51b1291145628a89488a3b14744a4465f8e9224fa32ec745127d196e3a3893e8cab1d0c49f46538dd624f2328c6ed1279193e36f893a87bf0f7c4a2464d80021eca31ec8ad128d18b6124856c81e303c449b46258c9a24da30fc64f126d186e40e89448c2720644a24189830a062204bc4051266025a18ac0010629170640d894488d3000c2e0444188d2251a0abc23d02ad0f761ee894487c30f844a243e387c625121f3c3e71289090e121844087cb0f944a2460f84821b02303c22f00e503b6076893681df03bc49b40f381e624da1bbc37712811416116802488e311c44a3446b88d6251a237c46f128d068612081a0848b09142824069800601a20e8c1d11275181611e8696871b0e344a1437f86fe25021bec37d12810de61bc89408c0722c44a346018db624ea2ffc6dd1275) (q (ReplayFast.packedGroup 6 0x254625089528b0b1f94440887086f71b1c2c2437992820dec4d88378929f25042658560929b02c405982209297107c4a94935836a3552499c4f303c124c6263857702b2107c2168242915726c41f148038ba608aa354c4f30d511f06315862904451d1607d85f08c7b1c7c48c88f684e309c44a043f38f360fca045c63d128d0226044808a8e87224400182288d97159c43a463d8c7a278c2fd456192820d4c2b0468582ba08ca0adc15b059e08ca341c42308c90eae1d5895281fb039c07e8952824f1f042454123806208a202bc12700ae048a05cc0b90c4e24e22d3c61d0e8915e6076805d01dd1316262874283fb2dbc5b881fd040208a226fc66d0af111964a0832509960dda146c233013608da0bac941063e0dfa0acc133026a254a0abc15902ea055a11ec8c709760d4c4a0404d809a250a0e7c18d09961a7c26a893b118e156410485a3064e26e411e813b023208ac0f188b503ce17fc36581cf035a1b0c397893d12f218e4275893704e60b042d384df051a200c39e850d08a625242ed83b30ad6248c42580f512721a143418465127d1c9e4a488ab08be1c9c2b448ab929214b428d851d042a0caa393c32b0e4d0cde19b8942909b0424171813715a51dae29683de8ddf251442686128d171a2c6b586ef11d21daa12ec31116ba24f449d8b490ff209745b28b788f7b1a2c3de46df8d161daa2dac68b0b6919fe33f86de861722ac33f830a8a571a2c29544af8cfe12ba359c3110d650c263d3830885ef1e9c17b4599862209542cc8be086071e9c18146c18f4e1b0214dc311053524be188825c8373095418881b882e30c440b8400784aa1e9c188800719a11a3618882550d19156e18882550ab5125612a8311092916a618882550b5124b612a83110b322f6a180c31104aa0c02179c31104aa0bca171c31104aa0b8a084c31104aa04221ffc31104aa0ffc5db46b980161ae2382c68b0e0911d634584748d631a2c35845958d161652373c8ab0dcd1b9645586e4861b19fc186430f8cfe3424187492b915635020dac8ab1a8500ee0e5803b03a106c60d881b5044124a62658359055a12e406980d5089924860de81bf0441065e49c81530b5e065a48bc93b0b16168437a8916923f1fac3f6822292370374114464f9276193c48bc9e30af5245627981bb096d243e01580ec90ab220442a490b97820a045e1490792820e7c018837c920b2514043853d07b924064a4871f123217ca47ac91911e71794415456d858215b2478caeb0cea2ba2477c0fb0d4a08ea476c93d0f3a1982475c7090d6e088a474cd7f1aba359246dc93b0b3e1e242fe48d39ae222446b943759ae235cc45b88bd06e9234612a831105e614fc18085c716b9233e440861510e1233626a81ab119712e44e184ba91930e6c1ce895291830c5c19983949173021c044855c81e724dc077897301e516ae2d5859d02cd136649d86010dea136411548b398f6250c64e8c9f116316ec6418c6518dd22be64c8c9b0b76319434948a981860b042b646b7928e23f43dc855880170c4435b88af16b622b4454800a915f0a6c00548ad8ff22d1a455cd3708ae34e2188cb0d01f62c3a12ac8ab04aa168c18848ab92762504188803904a91e9e3d389408cff19fc4a048a984ba05c22f3c61d0bce16fa0d1c0b505d6068a452c05700aa03c244bc1ab112b13a4261482f8b8e2d22103c4e9090100a649d8029099a05940e541f1840e07c44174891918222fc115454f816a153a446c6210b62059a09bcaeb026e2ba2443c047128521e6209840a90e71874310822289b321ac2c484d90be10646022819090d7081c0f888308eb3246448e851c832300a42824187830e064424b41838bb2060c24e45e1927e17843ac48558bae1572426c9d30a6519f62f3867c909706dc1758490899f133c4a34845866a0c52016c02d0a0919e649c85ed08cd19de33c867712a90b1616281ab055d210626684b8903f24f437886ab0cc102860508228874f0e9c114481d86b2250240dc6f104551ed63da864c9033066c0ca849683f72dbc0fd8b7089b72f043aa8bc284cf171c5ae82f484a7136c29b862c8213094c0848266902f326440acc6f190520465b7870316e109be350878904dd1ffe6b888c11ae5009e078802701d91fe65b781f316e11ece3d9893e8fef1e1416c47e99076178c41647df9aa235923edc75704551f4617483068f9f2dbc37e8b708f9b2ed43e5cb97173d1f26294851e838b2f043ab8bc2833b07140ce85c0828b051411447c782ca11ba0e9c65b03a60fca0cfc533033e15723e2c20d041e08820d1c2c503460aba3e1ccb919811ef66ae84790dd235a46be876a8f67179441681c50cb51ec648c85ed057a074c32d414395d62ba40a1814904511ebe30282228f5b3364677407580ea181a3d5ccef1a051ea61b086028f4f30a41388c2a8f4b0bac0db82aa8f4713a42604181831a060424b4797868620b20c7c5fd031e17fa3c5cd691af91e0e0db893c8ee7092c114476b8e0a165412386af05d212a4183454f858a153a3b0c75104551d7e36186c704451d765cf8bb48eb713ac39e443d927217b441681f9087a17623acc7510cb507762ac81dd0bf51d4e49f86ab0e9e197a173c57113ae0b9a3a5c9390cda178c2ec4749929208443a3c52d0a2d1d162f485be8e87138c2614741926e) (ReplayFast.packedGroup 6 0x138c0368353128101b61ea83c9096e01b44dc8992839f01c41e483d107ae0f544478939130a1f6402d806512fa10e444789431272049406380b50196034449b82af1102044448181cf037a06ac49085d112761d042d189a706fa12cc1c28314839f0acc493871512fe14e42ef4129911e250c49c812b008a04a410781cf041a17420e7c9b90f8904a621c8943111e24e409482ef05ba073c4a1825306a62502129c439111e250c49c812b0c0e04a417782dd0fb2094c49c82ef05ba0a2c14c425381e2250414c85770abe0e141bf41cf846e0a2c4a08353053104b601c837681fb131415d82c7099a254c27784c281ab168c23240c59206177a038c3d707f20fb41fa806100b6019411f807101fa25f406283c907ae0f443ec83d5025a0f241eb83d10fb20f5434f899904a60f241eb80d5055e240c06789390c1a1214061829d0542175c440840910420e1c25c861912761e241c087411282167c49489470e121ee40e7822284a726643ec82531102175c481882105120d341b381bd10f60ab2144c28f052a06fc15689270e2a1ca2129c94908a2145a096c93f0a02094c19b89390512261417782dd01e22204096834d0aaa0ab40de85d1128504b62af843a818b1f6403883d701fa0f541e883f900c2016c03283c9127e140419b80c513321d642f68939019e0adc0de892106ce114c18a40c58eb217b449c8289025a1f5405a80d1069a03123eac12d135a032c15789270566248422983148efb24642ef455f9102175c0df8921055e0c544818295104110ee4a085770c5a254c25d80e906fd094e2f68252870f114c22a8220852b115c4818569089a251c3dd8387035606dc259893b127a269c0d6878905290e1e15689270e2a176a14ac81b0c9d0a3e1478921062a0cd44a1428f855a186430b89270efa1c5449d855f0d8a06b4281893c8513031c303412d81e2220415b81bf056211f415740fd825a0f441e4838701fa033c4cd894281fb250c3ec83c900ca016c033806107ea0fb41fc83d700e204b407e838713160a444c089ad01960344063828f10a20abc088893f137a20c40f58337126e0f5c14485d7120626fc41087d510d610ec14a49bf8e8205dc3e94289846a138c25b806d051126f615f893a93171d644c585ed127d265622a828889c7138c27789ae8eb3094c49f438792860d4c4a0428f93020344062c0c5126d044648c893e81fb04b449f83c907f201c41f683f50fb21404030805b130a181c14582dd05de03f44a18353128103f619b828f08aa114c4e182210976044407e8943008a1222157c9490ad2145a14cc9410aee12ec1bf8387071204aa147c4b9096e044427089528513115c229844308a208844a38949045a23f422485f6825b0f5c1fc83c9025a24fc129c7d90eb104b649c85ed127d0316440887680e30f5c1fc83c9127e03142f6893900e20a24147893f00b601942f68129025a25bc4a140c58fb21d62038c93f07aa0f5c1fc83c90fb2094c3ac85ed1272031403889d0818b1f6428083370eb217b449c80cb05460a6406780b5126e2204062834d062a1f12129c3f9127e0f541e883d707da0fd41e489410fb2084c4ca81bf06b608444a48919135617b42f58939137a115c1d985f311fa249c4a38253055e13ec17782dd1392254a4dec949037e003c116800d042626fc47e89bd128d26fe4a485f70e1226fa4cac7d9132a1f6448c8831066e271a4cac949044e08942b48257067e26523acc9ab105a1d644a449d188a6264a4e6c8fd1291272e38485f68aff185c3cc871f0afd272627189428eb311443ac49c7841e08343e2833f08a60c524dfc9bd128d186625c84d51281031643b8555055e18640628936937b0cfc4ddc4cb097121ee30b892710f526e62298844936b340c18649b1808e14124d7c2c30572254a4d6c0cf016a0344191893688b7116c42249ab8fba246441649a981aa08824d3c5a306ed269606180f68d3f24dc06180f08c0b1a7c30249a384222686160823692d317344b4499b8862102a4ccc0d30c0d265618a8759066e20c2191c8810645264e06380cb0441264633f86e492130bcc180853f0ff22d6a2d9c9090b6e2512026c04d0b6624f24c7c7f506562514447888110e9263649c898b825225bc096405580aa016411b4989926e020407a498799d6260e4958cff095d22de45b8d7292ff0d4c4a0497d80c2019c11b405d80ba018c11b4381926e0e044e7857490371bd440d471d8f361dda38dc71d0e36088a0f1c1e3045525ee2f6893e921333841fc8ce28273008400f8aeb15d2050c09c893711e224e2474c8e90b2917e648485f88f571eac186469b8d360c2a499c93d036e24ca426c93f0bca1d5c32ec65b13ca197205cc0b90c322aa40848ad515a623c405a8abd05c502e649b8abf01722aa442649798c221724387896881cb039411449758466017c11c4973927e2eac2dc8bb5179525c649b8abf1099215642a8944926323244984559928e1a8c2ac496d927a1bc4355865092d724fc0c181d308791fce4b485cb058224da3f7c7ef0fe6088a4b4c7f30bd616fa4b3c3bd06320d3c422495d837e00341ad802b12b92596015837684bf04cc09a825f0675258e5e88bab1769258615989810555123e247893892bf250c19a848892bb08842b5850492b71b1c4acc59f02cd255e26d81c50455)))) (q (q (ReplayFast.packedGroup 6 0x251c47e893d111e1e7447682c110ea1bcc37a86f708660224273880f0e6a08ca0efc59b1271037e4a1806500961bec06680ad0a1e081c0c280bd0c4a135c26a84e9091614e449d81ad09b20ef44a2894701261e8c49e85090a261fd405582c10b3624e444780df1272223c4a2894711fa012c13481df0de61bd437b843301122064119822b11221b0a06fc3b5057615e447288d911c618143f483170dce070407d80df046515e600b8011068e0aec49c888f128602f406680ad0a1e024c103806500961e8c3fa80ab10ea1094483804f00a6062c0c4428f91ca2364471828f0fd215e4111473591221d12373c4a30e851b0e07d8734886725141a1888f11fa0d14309887f10fa1eec21987e90455171602e89888b370b044a18791016a0e6418b836f06da0cec040c08101ed13663d1893d12761bc43308269127e1e643cf84d880cb250c28780ad019a0194049c20709d2024c24544d9876a120605a893880cb250c05680bd00ca0c5c244429990060d12032c9430d86250c3d1893d0a12144c00b8011068e1fd41de8945015a02f406688fd0902154403284d90dce23942e2874112761e8c49e86c7077a251447e823f0a12144c00b8011068e1fd405680bd05321614191859f09de24e40bd843910360e2c32783db0542198c02e80550b351d0649b82c1127e01744c480b51272223c2d8879f12f61272373c0bd015a005c0088347077a25143fa85130a121e8c49e87af090203344a1855100ca136449d86c711fa08fc28786e711b2171430289370b3e13bc40d864f054225d407d8259118e1892373c3bd128a23f43fa88f7123224fa361c6fb128d13be4a2883709dd181604082c113460a0430280b5056209a43a0865e8c0b24fc49c888f0f3e1b9a2e2c93d047e143c2bc44fd8dea13f22bcc93b0d4a1b1c31286fb09d2135c12d82090916224440d84fd8b3a180226cc93b0d8e23f411f894311c6237431284e9071610e4191886f126e05dc26c82c10d4a03ec4ba4065819a154449d87a3127a143c28485130fea0ef44a280ad000215e427e85c500ca1c222e2c4fd00ca088c36186048af30004224893e8aa313540d5855080cb019449f879f0579019649c893f01961fcc2f58065126e01742e280b501e913f60c2820689030004240819309fa1c8449f44fd857621cc11189390c2a24dc160837c89030aec4a1850f015a02f406680010c4a13a429c895f119a0dbc1b68481035a24ec0c284fd0faa0aec3088937058215e23eac2230c2a24dc16085788e83061410344d99276135c26584d90de2180209dc11902761b0c34e86ad0e811ec626a893a8c0b088c3a084fd0c0a03ec49d82bf12e913f644d84fc8f5f250c28780ad017a033400087b10f82189427484d509021ebc49d47b1817a005c0088347077a25144938943015a1894274853912be0e2c1b7836d08720c8c14982a90af11ebe0c284fe8f4702f4066860312850a6600b80110c160a623c8c943072a25bc0b746a18d421d3c378860e8f1b250c27c804907151db6134879907691cae49b82c106fb24dc097898881c310a44a540df81c2037c1be44c5926e13144e7872a86d32fb41508bea82e30da40b8875916c905c60b88b7c8eb32dbc5b88b5d133e2d6a3a0c7090f5d18663cf86188e4b174c1a247178a8223f41f1467b8cf61a0411546e7927224fc48c86e58bda25aa35dc26909221c9234fc937058215e233fc5ed0305189e4a4832b0e8d189622887a2832306bc0c8461f92860124218838a8c33033c49c460d836e0ada2d3cb4901aa24ec5bc8b7b0ff22d6c17a4597930615d62db8cea8abf0b042b582ac809b24ec37886a30bfd012e026804b12711556043823289df1eec3774415882a254a271c2c101860ab2262c9370ba619b42ba44af88a611541694239847225dc11d44098fca1022232c0cf1095116e3f8888f10dd0f9e5e0827d17850f964a283e512ee0f9a21dc53b0c59106615689850565102647e838887db01ec49043d78d762ee45d543d590462094437419b8c3e066c31243d18582084415b43899292176c4f585ee870b249c156437b92722b4c1688108836b19fc0da430f861e06d217bc30f0dc90b2e16582f685370a6c5be436982e22dfa0dac1b50dcd0c360da8d56860b0c346738d0086070c0c3d3830518f10c9e1818c74862b0c0c639430d895e24aa16bcd0506190b4e06989a8858f247449f42bb81a2189c49c42a185a624ec16b8791126d0a7600a845a85330d1c4c7429585821f14158429191d6251a147c7d90b9a169a145c9450a7a1c5a0cbc151032d0646059819085131ec449f425b89960c9a129c35b06d108d649b8413075d073e006825a825b0d7c4dc412988b2259a092c5b106f504466b88d730936254207ec213035a1db415540d58d66165a065c5cb0bd61062038c8810c1621d2036c7b910410196387896880c301c421c83d507a20f5c1fc83ed07ea0184033805b00ca0f2411f812907ea0f5c1ea807108720f441fc83ed00c2019c02d806507921f6444789431272031c4c280b5019603440928937110201b406580c7041a1f142e889b880db0abc0e78111052201b42eb89030f1a189441080d506a6250206ac12d089a03f406a893a825b251c3dc8941025a0f541e885a306fa0e2449f8995096d04b649d84d5025901b614883d7046a) (q (ReplayFast.packedGroup 6 0x10244a447d3869a1f4a2e6c7e70b99234605988d08e0f084c38347638ec6251a0b5c0fb02d526a610c807b046526065758ae91302050a1f9c93f0bda0fca4d3c5290a2d22166778ccd19b121c615089748193032403bc08d00ed17e644285f8861321c4184499f8e161dda4cccbcb09b11eae66d87aa8f4f333466a45999272054c3d342cb8b320b2a4cac057062d263e308861504450ace15f8211056524b629f85a48d1724d46a88d691aca35f46bc85950a561a2a2f4c5e9091d097612e88508b4f169c428486b993621aa40bc817125915c62d78570827b2bac09e8ae8931716e45d64981800a19ea4bdc197045525de1868d688a9f319c4a0894318f616ec43f437b86f60b442a78abc92e715ac13149719906258a4b7c2dd0f8a0ada0e5c93b006a072a4b4cbe305c9259e108841881cb35c42278d72807b00f4072496596f221422f3c5cb0ac905d61cc817489eb13d45b845cd8b9a179a4b1cc9910d5257e17a853e8e1f085410c82208bcf1c3c2f349518a7e2e822e1c53f0bb912a62e184a8929f31c4641494b993224b64358cc09007200c435492b80021122494c7bd123b00144ab482597422eac4b98bb51049242666a898691e72f7c16548ed8a7e2e845da407780ee181a3c5c81710d516a62d483088dbf1ba449a878b0dbd20a66b888291ae523ae37886a30c01010e02180b304a5051609f814491a300ac0124429805614120c5c2d50852062a457c5bb18c9110622089469123148c28d487f8d261a52386c70d0e1e088a43ec9e50cc5215641d88f2905f24ec37a85a10af5203e5ad880f12792066109871f057e0ab240bcc7b1286250463385bb102d203e24a880e8ba70d0c2e985648d1711d42e1868a901f14fc41780d0900731ec4a18c71190622ba33ec5cb0cf91f4627781de8f7b2f0413e8bc28f4f137c0cb85af13ae15c23a3c94907721d1a197c23f04550676197819d04551abe3dc88548d17091c25487d086d31abc254431191021f64185c60b111e21da153c7d9111e01c214cc819061a1a2c3de829881a3200c068890884ab203c068880306d20c2c3d3825506220a9c67d487b9006034446846df90321b7a34ac80f0d29166606888030b311b5640786d4896b203c25a41b981a206e2003c80f01a2200c1b480068d1b0344401868c8ab70344401855a892b034424a45a981a2200c2d4487181a2200c496430181a2200c18042f381a20bca084c0d1021114fe401853e87ff200c06883fe8d73200c35c400b9006002c5c98ba8848f206412344a9903212a2435c80f195d218e4018b9090a3200c5c7451d901e32c2238c47108f614723b0c74f0ec111060b28529088120c64a084170e7520a6227823f112120965e68b970bb9135e26b868f91fa021c4a24483889e120a26ec27912a5136634782ca839713740e5415d82ba1362411c09f047520860b284d8903337141638dc6901f32943fa8ca685032eec4b1427d850209f41144803970a084c5c3403380660e7c1bc47f390c6214429947d5926a35a21a4c3490a651f2e211896482d3251c1928168834f06bc0d346918d220c222d1c941045200c44a740398b4600e449d47c7864a0dfa3b1c44b0a521d8a3d8c82b13ea20a23d7c18909751e8e11187ef0c990b8e068893915a623c417942d181a20b8c4b840d1954e2aa416880d112711d9e18a8c868ec7251c26687c68e8b1dc45eb4743862e09dc46442e385c604244788ad48e83113426047358356135425d472584d21d9c248470785421d8c20c424d857e08441264415881a105237bc2cb17962f7a165c36905950c261b4830885cb0da417246bf86d21afa130c36904c11bce4a38527088a11c2373c5410bdd1b0e21189448d0f030c49b465184220b0420c462f8d5a1a1a302c451097917064a489030fba17da2cdc4f309f515e64a489270a271fc42f944ff928e058c249846e89cf2f3c4b185b90f95136629e823289af150447f8232889f128c25282288867109420b842310e21f944a243a789aa06ac25c433996de1c1c5b842999a8e3542147c6c50f62113a103c4a50dcd078e0c781e30bfd0656318862f0c9d062e292862c8313135c4a040f9907606544164093991e324407c83a680cb18944cb8538809f013c4a040538cc2194402583db0715013e06689430532250c05e80cd0aa2013c0d68538809f0ef43fa87a3127a013c49b89451102062447e84ef0316014c032804b1286143c2848513015a02f4066820701261894274818509ae198412c82690d4603ec0ef891705421dfc158897504660aec18b80890f220a3c1c042998aa224ea147c4df1271077e14c894483171bc44a286f50e4a206a0c4c9430df6251a06fc0050455014e4a180df077a25143fa80cd0a1e144c19c804f126e22042eb85c110760cbc4a187a3127a02f4312853909ae135449d81ad00a5037e37d894680a7206c3528258809f1e8c49e80bd1286189426a8539035a0ef44a286fb128e23f4066850f015a13a41038185012601943fa800101be1a1c2cd8939111e21cc147801700220d1c49c888f00961e8c3fa80ab017a21d42128907009e014c0c5818881bf250c032804b0df60334056850f040e061405e862509ae1354274848b0a7224ec0d684d9128e024c3d185090a26005c00883470fea0ef400080df09fe1f040ef8927128a) (ReplayFast.packedGroup 6 0x297600e801903751c4e011801f037511be01a871283a300dc076403b88de00ec0e84997896e265c2604a5b89961302124c2c304910d96138831906ca2512527c77f0099140e22b850291bf293c4a243f787de0fda1a5c2130696237c28a4a3d947a252252cc2410a85295e3518258901f203c4234a55830608aa529c921096d18e631c864e8adf0a843bf82b0863b251c29e8947063a15ba525c04b04a9134e269843a8ee7338c2d9877283c7292c0f140a19036180201dc03b01410a2e4a28325051529464be8572949f0c641ef461f92860d84279861e946f110c1b08a368987130c4a4438d928613e4024838d0f19293649d877f0d8a245a026c93b0d8a0132525c9470d4a23fc10449739292240649388c78fe2130e26189fb12011f1e38489488bf723fc2fb45599282132c3e3442b8ab210ac2fd44cf918e133a25cc1890971257e22e845f0a2225ca423cb5b127a24ec5a385c712bd1556160852d04221552415c2110a5a0a322b3c82d0ace20aa41fc83f108e2552524c34b1232145226dc68d09b61a42523c425148109564a184e9066a0e2a003c0070d360954522c5b719710fa64a3822906420fa2520c937006204c407749b7947e23ca13cc2cd04f208da1fbc3f70aed066e0cd881a936308a418b83330f2101c63f2807080cf0b3c2aa405f80be019a0c8c5d10321122e245822880eb023403a434985b20d222b7c94702ca15ba1c6c9b7071922ae0d889b087c3251445583e080cf251403388ab1481290e5cf893f1776139a520c06700be0f8251fc2d10d662d944b2882492e3104c4f04445929214a4222851689b3156c26c4309975a0c220fec00d065601fc30341fb911e25c20ddcb6f16e207f449d85c7127a07ec0dd4a3d8e3e17ca51dc2130ad900a649d82cf00511a0e34189408a7f2afc49b893915aa04dc4de42cb85a21acc5b2896505ea14fc4128b9705962eaa51cc4d5112d28de266889693bb006400d801d05c1267e49c834b127e17b41d5488987ce26023cbc1d30f2d152e311899e892725fc2a5448b8666122a235c163092611aa2a5c9dd0886180a25dc1b709751376444854a874713741d18282946b0884387894d00ed267e3cd899e9463223c1d549dd928e277451889490fca252447e84c3127d092629d824891df09d447748a19ae622744504a33896a1b5a2fcc8c50bf128c62288602945f08f41484a2d887210c406c43a98026005c1d44a25882e0d1c4f0427587320e7c13a49158e1e189a1d5c18308790ea622f891483230644110428397822f0c14187bd04f20ea41d549dd924e25242288a2484f71dec35285fe84eb09ec13a45d58baa27722b3c3370acd289651284f30e7928ae3ff85d311a528a64178342944f0db41b780ea944b0d4c4a048a19ae620a4450818e94470624260471b927e1c6c1f94a21866608a250fc5ed127d287646d822293cf23242bb837e8efb252447e89e68987252438f877c83eb06dc26141bb83ea08a2020c041071d03164a487150189027604e8230836706ec0d9427b84fe09ec1144a1b8ad2130a3e0c4510f81286609a8242942f36142ca4a158a82022a45bc8b71ae116ae2d58946830f06040c386008b571a8c0ea85f083cf16ac11141d583aa079c32a43cd87b20f3428b418b89a2062a133c0d512ca099c4284a09816a2822509c337104d284646384c0941f0cec07a4a0d835a12da48ac4f3122a06cc25b4a0b928e05540b686a303c617c20d9c1b3044128260db82eb07a1281e22584c0940b2f2c1724a038eaa037c13e4a018ea2161a4e9c31513a527c616889f08cb717b432d49ff92fa08a24fecc9d0a3927ce34885b913791a364de868d0b721a424f8c0d512c90b1605a82c4923b173c112822713b113d60e2890b09e91f3e273891d0f9e25924f7c5290422145a4ecc33f074d24765e7891d13b125c62f6882c908b250c63d85bb12e10d761ae884493db115c2fb49eb8f8a157a4f4c2bf0f8a10624eccbcf09ce242c4ec49e78e120e2234ac6950d261a444f2c95713c7000c3de460f8d56183a16fc359074d091e12382de9317030c3064753927e1e64385875289b313644c582ca8b3305442cc42d799d60b5a26dc4db0b25278605b899a93bf0c9c6434753927e1aac3a78752912306ac36a45258a4a22424c2c6ab0cbd0ace0d5824d130a0aca418c94106b220c24eec70b0ec21cba183c54111fa145a174c2e9060d27660fe89648ea712ac4ec87528e8f2bac33d8ae888ff1d1c4e2847e93b7271428b49d786a2266a4eac10905e9274e64389d1993a218a4e7cccd0d2d11fe1dc847e937f14b404382369123148c0ac47c18a8e2242367cc65137d18be31487c10d9e18ba4e4c8b90465271e01f80689387336c67741ff96de07fc5b849bf8a5e21ac63d8692937b2e5c5d583088e87150437742758e8609d446449b982aa053c0ef44dd97822f0c14184dc935b0c5c20744f589ea2dba4aecd71040e35ca331c5af0cc521161e088448dab0844271413b829a1c8409d46bf8022003c4ae43038d7e0c0a130c26106051b0635f86c085f309843604247848e0be2174c24705d1147628e86d49263147466348638a3a331214dc29b10c505c60b8886285cb2f94172485196f62142475c4d112610d060c483408fcf23ac49d4033806625023e5c7cb12810a76008829c8813))) (q (ReplayFast.packedGroup 6 0x2621b84f700111b46368894495031a4453fca5d067224a2145c94508460a2a387c9450da21c3a361c6c311bd29f60df853894f708ac35288ff0e12082253cc335124129de49f879f0d5a0af253ac001124129ce49c888f04a119f6391867c83c324f417581e10921243e49b808708460b0448745e98bd224e2538c919089217ca537c35911991d563aa893e94db24f40248932818b25243ee80c494d70f143ee85168e0f0d4c03246e398f6250c36486cd115e0c52368c42314c9196e01780f68c971f14039447d9232196a1b2c31b06ca251a040c12f0101068e0d18a6d127611f41b0894288fb23344a042c5929a03da0d2c79f0da1068e0d187d9128a1fc44a4845114d5068e447826705a22af431b864b02122b4c4978877069a29b449d825d03460b4455e864b0c6e223c43b834d0c8204245698b71058a11f44a480651285068e4b28b6516b606940d1847d0a1a2522162c34d111e0b140d582690e0e24fc2f6866b0dc6250c15e8539129129b613382d1157a0424569892f0efe02d44258a59927a2d6c2e3882491771e243bf8b9717ae22ce52189688337066c2bd44cf899e09b2441c17702fa180228cc7d90fea2514296851889ff13fc2ee41e1927a07844c945a794b2169a423c93b0b3e193a3f0c7e119c11b263648c7b190d1c6e356871a85eb0b4417a44bd89aa12f2412cb6512c9206621889428f6f04241688ad50e6f182c55f46e7810e08dc4df86e68df31e6439b461392820d6c3e54533928a14cc44186128d4306ac0678819127d080e10186198df224ea230c9450fb214ca1a5c79f0bda0d2a1bdc7bf0f6e1e8a1b3c6f508d10abe5dc8bce854722d445d8954853304f449440d38d561a8205cc0d3129202e415181bf08a206f431340d3929211444a082f109d2250a05cc2af1a8e29b41bd800b035624ec2e381b716b62d1c4978b6512ca2e941eb80d30172211c5d0828117ae25a41818cf7199a36146d98c7b125e2d944b289450b6e32dc41288f3064e321c36488b3096a218c36b8cd9132233bc4da8299130633ac66a878b1981094649c879f04a10abe4a186fb1281035e2d7866a81a7252453681ab1276251422881bd054606fc06980c301ae033c1b382d3068e24dc49c8943127e0abc524812d0c4a18642f6854104e211840c485990b560d0c3ec86ee94db29b4274894294db252422882f1128116164938584907f15544a2432f86720cba39dc941017615ac19f83190e751b762a0868f07bd10ee1a987348843108421d44998fb229ac4a242a99282126415482f109d2250a23acc7b064e321c36488b3096a218c66c86dd13221ba467789b5126a35a46be859508ea0ba4254852b1af235946a8898319d620fc66a4a6b8fe21fd43a4478d92860cd43c641a9927217b43cd81a8946324e43cd85ed1461293e2748a4e94d30d8429c4a558bda223c0fc4a4f86c212da0d4c8a9111e06a452a41d3927e1e6c2f681d283c301240f044f98a82146a0f0c93d02fe13e40f047c38b6e1f0a381ca4f12751266228849883e707cc381893a918f33841f78ce2893325244938499128e2524463893e8083250c18b84f900822302533c317066605ba02fc94512fa021402f80ae94cb2514043852d11bd222e22989928ce724e4339888b0bb120fe637883e8dc31a943704a0d9292249c3f8872885cf0b9c49c483f908a33023f0c83f19c5072e49d8165039512664a0849906a6250a298c9450a620fd41ee451b858e246428d449f8fba1f844d3403b92ea00ea24cc2a9091a250a147c353051e24f42798a0c84bf097c24c849f02b122560d684b686c70d8c44a4033928213541a980328b370d4c4a1454586a6166a0f7c1ef0cc9010e56980431579134e22b85448957109c269446f88de24ea0d7c0210046250c1a98317066613a43c8402d835e0d6c016434b89560d2c32a4a078996281a501c32d0822280a329c93d0dea16b432945d18ba2180a1bdc171053624bc3598b5b06f62d1a531c5d1096d22ae05f802b115522a649c85ed111e1e6c31185d8865f204419781ba8e3b0844454462d8e3e1c72164c2c90c5928962a180030b4d18f65128948887f10fc31e4a3f89aa28fa530c2c7123212b252fc22b0ec21d5410889be947f0d4c44a4a2b810e20aa512c70911fe176a278c35903e9139627284f112a5036e4a084d5006a036a505c24b07b91a1e1b080648c27184c377808901d903c649b82c101e108d634382349183230411440b7816e03ca501c0cf1335276e1b980ea8a23084c28842b585821f1415a47a5816a173c3d2893b0d8e24f24e7c9831367273c67645118a2217ca26bc0870466135c29685ee90f70aec3b782b4901f25244ed851888ab115425b40398072250227fc2d1101d034643d80d1127511ae4a384ff136611aa4d3c9a7129127de0e2893e933b24e4305888f091d0a6e14d8b6f02e224bc5a48b47133a2dc21fdc945107a0fea139c937006e09ca1a4c3491289279e1a989e689b3136416549b986a228924b7c2b912dd0c061808a3e9157004445549b7860226da3e0ca2b12891dce505893a83fb08640fe446b88d6251a3abc7c1129111fe23f89488beb05844dc44ad929212b428a45db929217d44fb85da8cbb197449f4075816201d22fcc78f0bf111663ab8a0286bb11641ae45a78ee63382133c2670b4d) (q (ReplayFast.packedGroup 6 0x1b644e18ab0915b22b44124595954e16520dcc109115a06e236fc6d70f5a264436f4ab7954e35f42cac59505d12ab63828aac8b2b165448a4aa99aa22aa255ac6e9136a1c143ea82471afa1baa559c7ad156326444da8aaf8dd21f543828d7d155b0ba4375c59506d10c166758304861b0c343754aab861a35aa49ac9350dd52aa649a8d6a8db7336c67846bd99b21b6a35cccd919e1169635c86bc87af16941eb400b80160f5a382cdb10e091ac66d886b086d336c41b44aa79b661c124b2cdb30d6124566d983688b7f02242df4851924e252207cc15501f1096e0a7825a80bf24544a4405580aa017402f44c98992251a220c441128d1dae3b5894489b31fc426c43ff85a20ffa068c2d101a11bf60d686fc8fdb1fb44a142d181aa0b42278c44309d613c2380c07b0ae5111610884448dff214466041b9837225922f8c4b50db1175654989628a6f150c37f870089931eec45f85f0818b252448c80c4884f115c25b425b82c217520f1c1e304b50b262648537084e0b22278c4cb09e104fe088813f12b922f645b8a9504ca22f20d9c1b3072128962b482f08e1f19c415184de81bf204419c80de8d1328943e7437995d61a24574403980720de2049c52908d5008e5e1875517810086011802101250bfe00c801b0125026604c82fe81bf037c0dd4215928a0854195870e917b35c46b988b711a622f433b46df936a36cc36f4aa586861eec2994aa38e262602536c93b168e20445364aa18d263302498cb651261161e3b08586953f251c48687b90115010e084804301a9296e65c89d08b0f161c11549e792c61f3a380c7010a851fb64ef87ec93a720442c9484198de21023f0c95112591c0638087e090831efc52d47eb8b76274a1c8c451072114ae2258840895312a46c2852a834f0aa45eb4029927608840d3802880db1fac47e806c91ef1f7447b47cd927e2eac38887cc8da7279c6a841db8da6076a3f6c9d111621fb24c1cb9713e115d62ba8982953b15342a389528ed7021c3b54a9b8c362e5c52147b798de1eda4d9c227124114be638852e8883133422045758aea26ca07cc14f01f20d1254cc5470a46147a54bc939111e188c3cd867e8147115c27582f0813b028c04e4077818e083c03b4a959ae222f46b94a93928216ec4a140938126250a548ca250a392a3e06a8a5916912a3608f838a832b206c0ca4a718b8e29b64ea85c291572d6c4554a5b8fda289663d8c8286ab0d541104a0d83560afc15b41f586c213cc0fa4a03888613a41a98a5a82d303ec35289470a4e05a2267c4cf1281214637b878a81ab03544b288510eb20bd24f9c4a513cd27c649687931165279e4c18a2519d527861f18027123524ce49c8ad311e21252498c965115a0422480c5c3115a1772479c93d05d629b213dc27b12751ec61a187b091830bd42e148b39756170a084c10912ca21443ac89d4915709745b2885114b22d244ea487b92762d1c2e389f090c70b444a88b490b8e27845a342678d72099a0dcc25d03711fb664f88628f9f327c498451d993e1472364cc9d12610c9e19386c88f7f0c9c6444315862a1b223dbc31519110b965e682e48f272f34479477997722f4214dc29b17451da614d8ba480170a6c005417182e22e8a36ec171174916960b8800a81a303442d245dd81a21772168c0d11741035616880d48d670b44359410982120352369c18907b6130233ec9e712810dee1bd82228c5b0d44501457f9182250a28cca711291136628c894886030c0426c455b924e15fa2a5c6c50f261de43bb443786a210da255c8fd0db905d60ba894085ab0b542554511842621ea1aac355115514063f6867c89cf115c288443b906e1efc28042bd88ae1d6a133c3d704cd0a2e633818484cf22cc130425d82121aca0d1c945065a0a2a0c2c43b125e05c43b4893f0ab610ec49781710016061421d892f02e22a3449d82bd1412296450686c109ce2eaa0c2cb9717460f5c3608a4304ce042416887b715aa2afc0d1818502e22e5c5d1854b148506164a489270e3e18b40c28949124e18b4160825d0da6072c48089468ed32b4c0848267141a2e943608a43172e186e49f8bab0b720aba2a5ca09127a2d6c52c8b6512761f3c5d58bb883e325140f888370c350af62ad8949124e2a3449d877b0e1610ec4978171030a152c56a810904ce283436084e7175506164a189490ab61b143b4893d00920bac4998185057a250c0db855b129210ec497817115aa042413389f312021aa44a34a8d92860d4c466455b887624bc0b88bd705f2156a506c00b174a0f5a4f9c00b174a0f5c3608a43127e2e5c38f8a0c89cf2e945dc84e68877250c5a384e90875270619d80f68ab72eac49f800b0d7a0f5c2dc8b9717450c262ad830882bf27040af844c83fb004c0fe47cb809e04b232dc0870a5a08540ad430993e60c220afc941064a1f2a033c067059e057c114833b0cb515d634c857495170fe41ee4a8992922a1e1958748950b09c441845fd806e00d42fe4a838bda223c413412b927e24f43aa881f0d56012c32a84050bda04aa4d9ccb90d3226ca52ec0b510950b9e49c85b10f3a0b9a37ec45705e102de05b8936865f35c46b988bf09462dbc5b88a5d065e20a449d86fd13c31fe449e47fb8ff62522435c52d0a3f114428f469390d631ec34944f7810e0a3221bc41713c1) (ReplayFast.packedGroup 6 0x31c1fb8941035e36142dd8c7b157a1acc1af8b9702e233dc1238ac71281091e43d8a9b0f9a099c4b486cd096a2d1c4a089430b7631ec4a487f1127e0d7c48c8d5d18ce1d9c4e884bb199a295412389e50dfd12ee5d58d5d15621e2c6608ccd048d0fde49b8949127e24643f882ab0e4624e43058a7308b616c4384851903d62a0a063c949036224fc48c87f1128e0aac4a18abd0d660d7c5cb81710426351c5d58cb917ae24f45ae87a115361f344b480c718f625044a185bb157a1acc0b8893d16ba1e8413386cd096a33dc6ae847d0f26212c3c58cc11b0a333412341b18362033c4a2894108220d644a1843113ae13a409683bb1556248411088cb008a00941b7840e86bf252448c871105550b6e49c879f05d906c64a08a6f036232e455e86b315a624dc49c88f103721b745a382d105020f5c5eb896906061b8c25a89431406351c4a38d8506a231ec49f8bab0f3e0b6c5648ad90fda0bb64a48919199a250c49c8d5d128224dc3f8888f0c161d2c0918a8314aa19e4469833712ae012c2448691073e200c2d386b485b7252448c893b09d2250449b84850d4a1c442c7863d08ae1bf426788da836332e455e86b315a624dc49c88f103721b744a08a6f168e0b4414083d717ae25a418186e3096a25144a1812d06a213a455582d305c6280c6a38947199a361463d8d5d127a2d7427881b706be12ec24887ed04d20bb416d893f15020fdc4018cc10c161d2c09188d303610d9e2d78366825b0c6409645db927222dc3ff879489e30d644a484f1057a251c47f85db0e2224fa0dcc1b90ff927ee229875a91cf24ec35288951422236c148489786a628e2445c353119912f639484bc89eb2e5c56984f501bd212e63d87ec8dc31bd42d086e0881706dc1d6840a8da7252447f870907651ad666081b0899b1334221889688fb2d7449e8937127223c423e435f93061fe456442ab92921ad42f941b18dae239a0b2cccd0d920592063c93d09e6212c06382eb036e06c41af8aab0556222c25b46b593f6177a096c3b70259091e66a8a6b0f4e26444da87d50dda1b4c12343678cde1ad41b34a458f4e335452244418ece31bc2204a45936a2ab24e7cd47128e330c3d38cd5136a2ab43a8c987148a273a220cc830881175634b86e90ba9197649f85e50ea21972290c5210a8e147a2e4c7a71369111e49b85c9088d11e623c8d46939f1a644e747a78f4e1b6a535cccd0d7916062c0854114d51f6e3aa87da8e9724e4447874a83c314e44a141b1927a06c40f0468b92161a2a56ccb47172e23042ee846515a52a065cb8b471756177449f893b150226f2557c9af155d27c61df8a5293a71a8c21a447d957a2b4c49989008817264c425434f865a104420540df957a037a161c47d127d037e5648139172e2af45a380d5173e24ec4f882c302c2037a161cb97157a2d1c06a8b9f127624dc56489d313e10a6655e82f5172e03545cf8bb50531010600c801b00810ae615c82c282df250c19a834f02dd1116222894894cf250c533822894431fc448c81fa84ff021413f83f5015d26c653b893e871b26c44a14057928624e4024838d00ae2882564cb97168e03545cf893b01a20bcc5644545836e1512564c6f712162e5c4f886f70d1727dc06f45d5860a1a2a220c5d508810a662e1829895632e5c56a8109173e2ed449c8abd15621bdc3c980050f7a04f42ee492d972e24b41724ab182122e7c55e8937176a1bdc3c9802315910a6656a8939157a24dc4cc829905952a460b883d686432504265835306420e641bf484580ba08a226dcad509b624e23e1c94712861bec4a047638b8e24b44f8899917ae170c2ad8bac8d9f31c43df8a910882211436744418d12059635e8ab1151e1f0c3d640e386c20f0c1e08a528077251c225893b08821d8c07184cd02ca14a410881ab057e00ea26dc4db15b12b6e5d588c10d212b66549887e85870b0c4644a778e4229da56bc3090a9d23065ad88c1127924ce55e8933126d136e5cb8abd05ea170c26d89368ba7174c11541c5972e0cbc2e18999038a242c4ae42e591660b92460c93b168e171c4604ad18e1223da555c1bd08a90a661bc829891d335445558acb0e0a0ba44748368955f0b7415844db89b6054c5574acf877a0efc4904aad9aa22aac56586d315592b1e46681ab06b60d5c4f449e38d22278c5634acd953a21aa565cd5d0dd92b262c985dc958f1a44557895714aa2b52557cb970d220a641844a8f999a1af466a86db156113d65d58bb5127e1bdc27a89f08ffb1acc547466792921ff43334989929224644c445c1929224642e049898fba177a4aac36905d1239e66a89c305ae0bdc55742478e0a091a33fc125157d048e447867e81e703cc4c48122880302d4200489b91ce238c44d889910e621ba456c26504551e8645680d48f2b0eac3ca87a112a92b16151834295872aec4a046ad8d5a1fba2cacd5d199a1fb43d689b5061e330466a8594828f03940a3811087ef33841fb8ce283cf21cc0f34ac1866e2a0a55dc1b707212ad6293832b101d16562ca89871a8e25dc23c8ab4943b24541744595999a357466a86db136a1f5437686d30b290fc64bc8a1c87d70fac1f88952956f1a5c1824ab58dd22ada369cd5d1afa35fc6b88d730ffe359425286d2818b252449380c48dd71b644e182f71569091e37582469573))))) (q (q (q (ReplayFast.packedGroup 6 0x23e448885ee81bf232420740d78e221d3c1374025804a250a063c7890dc101064a285d704d620bc1a24025927e25040128a03128d00964a085bb17ae2af43598353119a2d1c06a86dd09d2031c5cb8a4312d2099c49d80df0b8e2e7c08580411272077c5ad82f513060c9c63d89df13fa2b540128cf71406351c6c285b71aba333436b8991199a1acc06a86dd148625a4133832718f6277c4fe8d470f161b240b2819b1ae235cc09c813d089d01060128cf7128225240208353119a24ec06f85c717ae2af43598b4701aa1b7427480c7172e290c4b48267173e24dc0858a031a8e36140658925124622043ee85b7123216ec6ae85ed111e182c3cf84c5062231ec3718c670ece27f407e81df16b60bd44c1878b01ae1e7c49b860b12820d4c466893b110229540fd8a83101a07ac1c0875f0cb2207c26f40d78d9232dc6608ab9117a035c46940fd8f3e182c44785ed0276032c47e87dd1232267412881230ce619c42d882230e121ee40f5808b158a20ca012c94112920d4c466893b01be171c5eb8abd0d662d1c06a86dd09d2031c5cb8a4312d2099c5cf89370216280c6a38d8511fa1f74012804110da217c434894112920d4c466893b01be04ec27480c71556280c6a389370216032c4928923110223f43ee891911e217b43cf8125098a088c38480010f7217dc1bd82d30c9a022c109881b066e03f449b888103f620d4406870f070103f665b855d02ee10c41c5804b023e19ac07e856f0c7105de55e8941119a2d1c06a86b30dba2f5c5cb8267148625a437184b518f62e7c6c2893705c613d40bc87ed05b5009649c8ad508ca2d6c17a8983064e05dc21880cf06a613a4555812d069e00340df8045004a01bc1b7840e82ef32dc27784b518f606bc3f68ccd02ee26f409c859304820b820bbc5b70db21eb417b8cb71006330466a82d711d20c142a7869681bf2f5c55e86b3128225240208353119a2d1c06a86dd09d2031c5cb8a4312d2099c49b810b1406351c6c28925124623f43ee89190b76357449e8b5d057a180c0ef81b7126617dc49c8ad30bda223c30580df064e06c44a08353119a24ec49c89371102182c262888f0bda13a43d78a03095e1c9409186730bb219c40e08a0302ee07ea0e0c7d10d460a8c0e041b199ee31ec63389df13fa33340fd8441106a20e42ed419b98ce1e2c63d86b301aa1b7452189691a8e11044e7832f15ad05de404842a821725040858a03128d042e4a4891917ae35744a08abd0d66042c67b87f11b0a280c1a984e91a8e233449d8b4701aa1b741eb819b03be24f45ad85c705ea254414089690606031c5cb8983064e33340bb81af13c623045d540c7927625243f88919128224dc352817f0362115c06341df86a6180c229840a83372af43598941129201040858353119a2d1c06a86dd07ae280c6a38d85124a248c67b8cb917ae357449b893915a60b8c47885ed0c16218c14089690606066c539899d0dc616c445e84b50362037c4258a8f0f1633020cdcabd0d6625044a4804102160d4c4668b4701aa1b7449b893911e22b4c171886305020f5c5eb8969060624ec5018d471b0a249449187f119ee32e448c8d5d127a2d7415e817f01be212c1938ccd033506c64a489190e2225e4369419b997212d45358177137a2dc419783390a6e2aca0bfc9490e2217ea085c94512820d44208810b019e10c44cd83b7077624844658a4f070e0114012836f081d042e55e86b302162e5c0b8894106a232e45eb893712722b4c47881b904ce290c4b48d8514de280c5648d47064e12d40bf879f18f61fb40bc82ec82ff25044a2812d06a213a455582d319722f5c55e86b302162e5c0b88ad3126e24e447881b9148625a41338a6f15920c9c25a8a031a8e361449e81b7092209a45d58c7b08fa1fb4176417995b22eaa0bbccb9096a31ec3f686bd1322200c3678cc11ae235cc3ff8cd513e62912085c945128210441a8894912321c4447f8177019e266c1d983b70776115c0854177929223fc388894106a2246449b8939090a29bc274893b0d4a1fc42fb8457018e1c22085c921149d031e37e8a2311b5015e2d882508083250c49f8bab0216031c49b88811282280c4a3894911fa1f741c4889913121c844c780cb0efa233c0bb817d06460d4c2748457098213540c4893b0bf20a9c49c83290082015c2e385bb18f62f5c55e86b306be2e5c5488c6705f21b340b88b4701aa290c4b4876713fa351c6c28cf70b6e3574558878b18de1a243758cc302f2250450180c7128e25243ee835311fa0af41c4417996b6136a02bc93b126e35c46b98375117e1e1c0cd404186a624e449e88f305d601043c6817902fe015a085c943018e25240d887c311fa250412383f7127e033c4a08351126e10c4440893d09d22aac537893b12921f0c47e87dd13120e24109872308ae1bf43be826d099e08b42cf84c709a20d3c3f384ef0bea077c40d891704b20a842b780fb11460b7417786ef0aba20f4044823b046609d4085840f12a61054081824287ef250406389490f8623f4123893d1272252447e87dd126e24fc53b83890a02226438485830b6229ca123c35112921f7415e8389127d06c64a081b1128e280c4a141b19292031c3ee835f127d031e4a080c71406250a02bc99300ad031e4a481b1127e24643f889470556250c5eb8cb91a8e) (q (ReplayFast.packedGroup 6 0x12ee5eb84ba89e324f437a86530b5a21f2194c16d02aa05443cf832889b713a453144c5923229521f9c79f01ad089e49f83f30d5a2952112c227044a0a9453144bb8dee08442e784ae86f70a6466a82e9130e0dea25acacf055912be4558b5b127a24ec5a385c713aa23b2220c441127d12164da847d93220b8a23accd5082111065618941036e11044a081b7128e110c354894288231ae4208444f92921fc41af40c995a62d1c4ea8a6d15a624e42e18aa30191111e4a4891902fd11064a489190fe2028c0bf441185ae104220dc26f1322252c2e482e283fb0c340fe41b9857206e41744415857e06ac20c441185ee0b8e3ea893505c50086010869085c70b6c1718954881f25dc37682a305d20da4206c2db05da11e43ef440b8dee29fc17f43ff921a1e24352870d0b0d0dee3ef837a80170a6c00543f78ed2002a1f7c3050ed10e5e4ca838e85ff1f8445987928043008417f87bc80831eb43d385b70081015e02b8938871714bc550422d8b6e08b21c0c66f0ae10dee6bc84a883c724ec4a384c1112a28440f14025804a24fa063c8c9072d010665c894a804b00944a0894309d20d4c1c58941126e01041c0894306a613a406387f11232009422889390e0e09b444a818914aa0dea1c5ca07128d0e060128941127a06dc1c8437b92721e7c30580d70e960d9e49d881b14ae08aa194c76104561aac3a642e1936a0c3c37482b906520ba20fec2db05c228720dcc91503371f7c17640c7818e250c4a08381128a1f642db8cb706ce010449c89370c1629cc2d8879f0e9616644478ccd128600942288941112e24ec2e38b4706a616ec4788d5d157a234c501875b1a8e2d6c0cd8ad307fe31ec35981b90dba07f417984e908a20f5c5cb82cb05ca1fb418186e304d61eb417b86e905720ba448a82db0faa26d416b8cf719aa038c4a5824f1756253c1bd899e8703280c4a3437b804616a21b3c94112860094228893d06a613a439e426f999a09ba1aec7e105c90d464a2815502c222040b243298faa0b6c48a4323932e239c4a343218b420d9a184c6b30f421ff2182c8ab04ba24c2176cd7f142d0b8e6be86b085c335f44b242db9afa285a169cd510d4d0b4663887be8573361455342a39b0a1c1214ccd850b690a064fe86bc84df147435e426b896a1af2123c9fd0dad090e28e86d6845b147436c41fd85a20a020efc9510501074634987ce83831a4c66141b192c6330a0cfc1d1126d05e655a894881f303e44a241238642168a06bc1231271032648084fe808324fc4a089430362035c4a08025008203244a1813d127613a41a98451126e28440bc87110f1205a44bc88ff086a1bec44a8a010b42167c1358a7a82f3250c4a08353004a04f449d845109d2284406b80c9008224643f881290a5a0844136853914a622542638125077e01fc202808d10d614842a681af033e250449b8241051a0a8415c89af105e159c20d83ef02f1067e18b857d033e1e420d8c6fb128d067e21c8a1282f30d0c1f140d781ae24f2092c1bd1242264c0fe40d7804a25040db8390819f13a430240c98082031e01284511282250c3a4812906a613a44f8404d8c2a2562020c025128224dc4a2893f12861144274835300821f7437d870704da0bc444a8947127606240db88fd127a13bc02687110f121a9406b80c6809b2af43598943004a25040208707168e035436e893b128a13a422882f1036e24f42e38b5b05ea254414083d7035e24dc49f86fb128e1f7447e84ef13ca09b40c48d4706a622546c285b7199a32dc6ae8b97125a0c0c02689450b6e333465b8abd0d66250c012894100821c1c5a380d50dba24ec274845105e206dc49e85c716b60bd44a8828107ae24b418186e3096a1b5c3ee89370df6251c49f826d0312351c1a988951b0a31ec6ae89dd086203244a288fd0fba24dc440817681932f5c0718211019e260c44089d70fda0db41b887ad081e1e2c1ae82f71982294c66a80c9033e0b5c092854f0ba9013667b88810ec617d440d82590d461f4448b87870f1e01346338474818f031c2c3404d928a220447e8d73116e2a541ba88a7069215744928631064501064a1894106a613a40128451128a24dc02688810fb21bec383826d05e222544a3893b031206dc4868789008224f2026c94312820d4c274802508a236144a285b7199a31ec49f8cb7157a1acc5cb87c302e22a4402687c3128625041a984e9004a11444a2893702f21a1c249826d112a24f40c481b10fb225120d8c0e3042222041838176809b33dc37d870704da0bc444a8d4712762d1c0c480d5173e290c0db893d16b6171c17a892d06061b8c25a86d7036224ec2e38abd0d662e5c0b88b4701aa290c5cf82f5125a25143ec893711021f0c2db8ccd196e00946ae877f009a05dc52682110a821f041a1851b0dbe07ec3f68bab053106c65eb89830f1616520cfcb5b1276171c5a387c3172e2af449b819f06f2245c184856f023e2b520cfcb97157a24a456d419d9ae6257444f819e8337243449b8945110224ec2eb87890d4a04e4386872f0e9e06742d08917088e1d7a0bcc2110eae033c22884e904da038c263824f13ae15342068aaf082905de49d877f122e01343e841658ba6251209ec451112d04e64a2890d0fc61aba092c95d029e1f02085c78911020102012c7c3004a25cc49f40fd9292) (ReplayFast.packedGroup 6 0x24642fd412d928e06ac49d86a5088224f40d6893f127217b403e894306c204b43128189044904b64a3812d128a16dc65b8ccd08822d6c56983ef115624f40d5893b0b8e2d1c4ea81df07ee24fc2dc8bab11da281418189430fe224e422384570dc628cc63d87110582246432e8a931132351c6ae894118ce09ec3b38bd713a21bdc40a894b19aa104446985af044d04b649f8441127a01f44a18941025a2484117825a837325dc0dc41e3925e209428e41cf928e226435b4179928a1f64486893b0d4a1e240bc41b983fa1bb423c81b882170cb44b840df898e1384260407d821625040d580df00fa1c5449389430fe213a41a984bc82d30b04075410b81be110449e807d12761dec38a89271282250c501894711fe24fc37c810b027618ac44c843e82171dec38a89270c5e1be2078c6771159020e027831b053901f606f81e712762504085808302d2250c1a98423088224f450184e90c4a14e4094845114fa251c555818909a2131c0d6892104ae23fc195856b00fa073c2908405127e1c4409d89190cba089413280f10f120fc444c81e284cb04d409980ff02b22a7400442258e22246432e89390f3e223c0c3846c831f1d9c40a82088107250c0f3810b17ae24fc132844116b62d1c497893d1276171c41287690c3625a45d5813701be25045018947027616e43528d4709d235741458cf70fe2111c22b88990dfa133c04189411406251c49d84cf01be1c44220893d12321974352879f0bda223c161846d0e5a063a041cad5095e1bdc19383f1157e1a341688c67016a04dc2dd893b0b8e2d1c2118abf043e1a340418224843f02d410f426581be25044a18a03128e079c49f871111fe099422b891907650996220893d12721e7c06f89411406251c49d813b0e221a942748353099e22543f885ed088e24644478329030e2264439843c84b724e43888919111e1b4c3108056844b14bc104421f85822902104cccd13ce01041378484810724ec072882901061bd430082c1033d079e4a0894306a62332085c10b1276250c4a083531199067665b89d1033a25120d4ccb7128a1a6436d89b5036a165c207419d845a252c23e85b70f5505fe22b826c8217042c06f8945128211040ce8943127a24fc09d86a50f3e173438887e5035208244458a0302fe24fc388828882ff05fc49f85cd0fca16c4384844682ff089437a81e70cc205fc35285cd0e22047444c8a9f0cce1adc369821f1246249442e886704b505fe43982231106230c46284cf08ae1ca40bf892510ba096a0f3c93d027617343f281e71132111a112c93f0e22089448c85e084b7244c39f82650cd5089635287110fca240c115888f0bda24642e0834308ae20cc26785888413240c49f85cd0d4a06a41a9893d02761e7c501888b0c4a0624148820909fa24fc3888761058508263f282090b12237454141a9927a24fc09d8a0309d206b43638a2e833b25044a38a031285042e4a089430216222c49d4179928a22042c587d0821706a4220893d0b8e25142db894112860d4c2dd8b5b15aa0fbc49c80b5026e037c3f28903196e2f5c1458cf7127e2eac30d85b9123225a40ce80df127e2464220893d0e2219744a2890317ae2d6c56a83ef0c3625a42dc8bab0352171c2db894112860d4c2dd8939016a04dc65b828b19ee05e425d8b47064e357450185390c4a351c0d6818902162afc34682d113a217c44c88ccd0f5a26d43ea86ed0e56319c4ae838b05b60dea0cec17f1116357422b8b47095e280c274889514221bdc6a3810b064e2afc34682d113a217c4160872b18ce0e2c4e1819d090906a64a18947140625020cec0e5148e06720bcc1ab12be247206fc441127a037c149879d0c46096c4a4894108a224fc385894302f213a411287530bda12b453081a906790a4e4a0825b01be24e44a18179929204a405a842302f2114409e835309d2146c147826d127614e45298a11095a1344263877b02d20a4c03e85fd0a9a151c0ac80f682f325242288947064a149c26586f302f226ec178835b077e11c20bcc1bf037a0a940bc435b929211441ad83571242095c178847b0959011602286be899324ec5a38a7084f70aa4352877b088224f43628945121a1544267827b031e17f42b3425b81be132449d877b128a14dc486893f0d4a096c220893d0d8a25244a0845105521d4c3ec894306a6133c29c827b031e17f41498567954a206a29bc94712922504265844b04da250a264c941129204f44a143ff927a1bd433142ed885a286209cc1310271037e4a4845101bd04e6018839f138d037e06f8441127a02e425a40df9282250c06f85511275037e06f893e821725143ec810a81bf25046338185128616ec63d86cd088224f42e38353128a16dc65b894917ae33dc5ad8551168e24bc52c8537128e351c352890d0ace357405c84e90c4a133c44a84d1199a28cc4c8851d0eae0ed44b4876713a21eb44da82e10faa35c46b987ff1596132425284a30572050c174891505da1f7c4c38cd51296205406f89b7157e1e2446d8139122e0ffa06fcad515a6048408f82ef05ba037a2b3c211129115761768d5d0fbd14de4a186fb128114763b4861a8a37095c4d988d08a3306bc2be44ff93aa0bfa25ac94905821d2410884b489eb25242968211101d089e49f893914e626c443941a9911e24fc0d48057044d))) (q (ReplayFast.packedGroup 6 0x7341a1844b0422127c2078939037a06fc44783470a5208442078939143e0e0a0e6c02500fa250c0e6893d08960d8406282110582103c49c84cd1276113c0ed894309d2112c108840f1272038c0e941db8daa06f40df8347134e24fc4d882890d560d2c40f87230eaa16c411185bd00020fb20e9c9a70f920b1c49f871f03a50736249871c831b00940c6893f0e3a103c54b418d804a24f40c6844f12761a1c4a1418d881e24e449e85af018a076c198893d03ea24ec37a80c5081e24e42d782c3068209443308025007605440a981db0cae063433d81870af607343b286d51282030c20b83d314ea21ca128c40f127224f40ed85af04a10cc624b82e78bda24fa161c3611285094649e8251127d07d6343894283b7103c4478938818b009410882c10186103c49c826908de183449e403b9286103c49c803b0cde0094062893d0e3a22a449f40c5818a251c207893900760094061846f0b3218dc30486d5112206b448b40c586c200ec01280c3081e24e4062893d08de16bc51b893b0b321bd42d0844f0c6e0d042bd40c58896009403e871d05ce07d42498463107d00ee01d83c30782248453489428077250c161893f06c2251c01d81ab0a5500ee207802505ce24f41b089390bda0cc44a3844b00fa031406187f104221f24163803b089e11bc305888f133a0eac31f81db12d90cc6320899c85cf251c22587a912850b0e161893d05ce0d844a142e7836e1432161c2c306c2250a161c2c3127606ac29c89428587103c49c8025018611bc23882e705862514228844f06620f041e189210746250c1a88367147e2502198c93f081e24e401280c308de11c417382c3128a11442278211060e0cc4238855b127d0cc62228515058e17b44a184cf06a208ac1b38a850b550b0e012807d04220b042078939137e11fc230893f0e3e0b0a173c47104220b9c23f855b127d0b9e4a28881128a1eec228816d090a25040128645011211ec4a287bb081e24e403e84511286133c0b684710efe182410882c1027a10d41a182e701f61a7411983310e8512164a28211068616042b2447b804a190c31d894502da0d0c3ec856488e311c42078939042211ec23f87f1098a24fa23dc47102da009436a81bd037e0d1c2288211128a0c1c44087d90fa111c60128891081e24e4228844f1286133c1b3866d0bc62672237c2690f3a0ed2236c6450c8e193a230c7db127d0d463ec835088ab293449d87030bfe0d0c34e83310bce088a207c0251282103c21b8942889f06b436286d4888f24fc35587550cbd110641b893f0fb626141a1440f87820f0c490840e85171f84145443f800a15ca049c093128d10464a18103025e26b2207ca69128508f649d823d13a50fc61568493128508f6274823c8767252448c8a3c874b0aec31182b08747207425c437b89d211521afc94309d206f44a0835308a908e64a488fd123e272a007c1bd001e004c50d4091927613542374079812201e411c4095812a208a1aec45709d20bc21adc38709b508c6048807904610d2603e8024813f025404f433d9282319c2dd81850d990ca63e2868504410a0e1d183a505050c7632084688637042449e8b5b0b8e13fa040c0b501010c3648780270f8a171411442a58ad603da04fc09f0461050609a841d01ed04fe11f8141027d0a664938a5c85272b4c49c8b9705fe1bdc24a8023804622220aec20d02b90a2e5cb8a050d160b9213dcb9704ba05c44558a4316b624f449d8b470b8e27541ae426f84d21e641584029928e24ec18e802882cb2514209876a82c305540b08164840327444a5820084b706fc25981bd150d080613787a7040107464a781d084af31ec3f641d193ce22bc0e84243848e22c4121424f96b6132449e41e39082078a112c06b0655078e40a87ad129626d466a8987061e25dc18681e2840326444da86e90faa078e15c81e283cf0a640f341fd929626d417b8cd50faa24d44c382db0fbe0a646bc81e789520ba20f1c2db122a0ba20bcc94f025b0e2c457894a81a724e43118a3080d3080403440c593de252203ec441127a24fc06286ab0e9e01f44a1836109d22aac0bc894301a61bec4a040d3927e246403e89430fe21c444a388ff03c6250c03e8441127a24fc062812d12720d842748aab035a06ac0df893b0216034c4a08947116a251449d88ff12321c444dc83b3089e227c44e892510b2248c3b987f708c1078e53489ed149d05e64a4845114fa0d1c1a5893913722502096c9190e2217b419440c580fa250c1b084e9155604b40fe812d00fa250c1b084e91556079c0628a7d13722502062c07d12860d8409684e915561fc449f8947088e115c52781bf021625142db8441132e24ec5a3892f14b232dc49e85c7112a0d7c47f8d47199a35742dc8b5b1282319c2dd828b018a05e4491892517ae078c63d89dd157e25a43b386cd05ea27441238bab11da1bdc40a894b19aa10446b988b7152a228444f8785069107f64a48a7d137225020f3c9430df62502096c943025a1bec4a041df8f6611b2096c943127e01f44a381df128e110449f8939127a1e7c03e894306c213a455581ad035606fc49d86a5025a252431284510312079c4a48347127217b444787d9030e0d0c0fd82c7049d079e03e894306c213a455581bf025a25241a384510e9225120efca69149e252422b87110fe2) (q (ReplayFast.packedGroup 6 0x6dc4088025058200a438980fd0386071c0b289390bda03140ff85c7127a2dbc01281f705520cba0ffc94912320eaa0fbc0250052171c49e81b705820e141c8894883970e144a441c7805227e44a48211056e12620e1c0250052282414c89488377251447e84ee805300a4012403d85f60a1414382fc8053250c01e893d0b8e24ec014813d128100a601e893d0b8e00a40dd81c3129224ec0d581c7127606ac15f81cb1281071e4a388fd0bde0d744a041c38fb200a20ddc941007a24f42e3893b027a252448c893e83471c5c06e84aa82bb08440adc1a312910176384859080532514012802908462502014c03d127a2514012808700fa171c49d82bf005200f449e89450376080c0e181f7004a171c49d87130346250426a803502b600944a0803509aa021c03e82bf00ba19a41bb415b8ac2250a014c94710420574107802880bb0f2c055815b00ba0a920e1c02500fa171c49d8b6f0cb6155419581c7038607fc4a142038376009403e8945007a24f42e3893b16de252432d85550656071c0e1894303ff11441b141bb928a13d44a28025010e01f401e893d0b8e24ec15f81ff16e22dbc1018235042214b416a8acd083a1dac1f180dd12fa06ea11ac1f7046a068c4a28025007a24f42e3893b127e130c0d582371282024439d8262846f108c4a041a38426068c1554235928a0094043807d007a24f42e3893b057e251c410815d041e00a20fbc9450fea1fc427a410f928a14d411b810f07c507ce06e876a83b30d0c51041a3923224fa038c2c1128a09c40d1403d83b2115c11a803d042608442898948807b009401e81d903ee2dbc0388939127e08d40db8b7103e60adc06981fb1506138c05283d4856f1fc426c89c5129108f63f88948846b24fc48c8451129101c650482eb12921fc40388919127d01c64a4845709ce01c42f941f7858206dc4fa888f1272282417580b51292152427382b683b325040db84eb05e103f621c888f1272250c17580b5009213cc1a9839680e30b040db8511131621ba01ec9411576076422b8071004a0d3401e8947036e1fe449d833916e22dbc0f989490fe203f449f891912e60e2411a84e705b2258447d82bb127209a41a3843c83b30764279894283b325040db82f0807b25144a0842306920b045b88b6f03ee1c4c341853d0592132c19285590056241401e80e712fa0fd410784e50e8101c60128b6f00e207643fa833108ae24fc11e8409017e02ec2268946866306dc4a184f305e225020ecc1b70422076410882c1036e117422f856b07e107660ec8493128507664b081d90e7a25fc4a14071836e0cc41a08941157601c21a0c9490422145c22e845f0abe124c4a1432f842206dc4b0856d03b202fc05d8a2480e301c447e89471286280c4a0418f89960fa2038c9430fca0d240db834b127e0d0427182d91272319c5eb8b970eb20a6c5698305148625a43fc8b7116de07cc389898106a201c455f8ac904ce0c9c4a08cf70712115c2dd86a9128e351c1978d5d18f6063a1a8c34b036e223c49c82d90926250a161c91905850d2e3f281b7041a083c49f891909ce250c2798a62868f2dc45b7889309b90cc62a08347042608444a4893f0fca0cc21a3c943036e2dbc5b887f912760ce40f98493068625fc16c8307129224fc510893886831c7c198c9190bbd0c1e27981b7075212dc22e855e85b30b0420042c38892177a138c08702b908f64a48919046b17cc1d98a3a846724e41738311092e1a0407a421d835a1b1415641f5802e004400a82c3128a22043ec81f502c200940ef893b000209c44a288810fb207d401281df1276004400080150ad201f4119894511021f640b0893b0c6e1dfc32386410aca08d40d6875f0ca2087449c4235927620dc1b384e9142108ce119894511021f6449d81ad0d8a1d7c32886110b9624e42b2888f068617a431f823c846708d4044846d0c8a1bc43e88211046603ec267843484671504160823284e3252447e84ef103609c416c81ad08a608d216cc017002200541ad42c3927a06dc1ad4271927611b42e5875e846b05844a2893b0aca20dc1b384e91421087644785e883eb2514440802503be24ec0a7815303ea252449f821d127a293440d82c1046a259c0d6846d128a1f642b2883d129202d41da82dd05de08443ab862511d62502128c88f0b5e17b433542359272182c1f9421d802200542b480170ba107d601281df124e248c492893f002e000400a81f5128a032c49d85a102a6053c44087d9103604ec3af898f044611b432785ad0aca1e1c3208a7305b211a452e821d09e107d649e84530ba1077e0088015002e06ac1ad894283b71d2c4bd41d38f261bdc01185dc839b003400a89ea831b0aec31182ac82cb0aec3ba82ac829b251404283f907c5038e49f87f10bda077a062c2690f362582052c2bb0c4615b204cc3e3004e25f448d4097927e053438d4059814a016404b809905f500ee012807d04220b04061803b02ca0634062803b004a0844061840f1272250c1b081cd128e11442748941082e04f449d81d3099e24f422780e3060e1f6449f85ed1492076c12085ab0fce207c13880370096241c34f8a6682cb25141dc852d082626fc0438a2b046a059403189e081c7250c274845101c5074e22881d283b717b444783431059074e3d48942839b250c1b0848d031a) (ReplayFast.packedGroup 6 0x6ec365819506c9000e027834d09d2114444a853901b2024c0448941027a2d1c4978a590dba2d6c49e8ccd0b7616dc0488d4700e6133c47e803b19ee1f74529822f127e2eac48c813b1506156c1918ad517ae31ec0d78b9718ce09ec18d824f04ce0c543b38243102a26444f387ad136a000c6338b9718f633345a385b7007633dc0148241003e0f9c077895d0d22245c1bc854f054206c466a8935130e2aa416d81e71af20b4c34d80070d2e2af45158cb6800703fc1088003122e08a415080770a12038a07fc36702da03ba078c937058201f405a837d01e213a4027834d066a1e42078ca5300f603d40998135153a03c407f80b50a461424132864a81ff0a3428f89a913420cec195816b066605cc08683fd07f6114413688eb0a9a0bbc00440f186e2276a077c8810fa21ec4202812481c7000c37a822904b203ec4ba40d9811224f44a0813d0122114403984cf09d2013c1a682110fba03644a0839d127a13a4027834d0c4a0dac1b7836d0f960094555899308a2294c108893f058201f40d1807b0ab60a3407b82b105de149206cc317127e04ec53e8895155618941b5836f06da1f2c5298993045e01dc34f850906560c8c0dd881b06ce096448b80fb10e102264a0807311fa13a4027834d0fba08fc41d80d90c4a24fc48c88f50bca024c4168317109e00940a78155058201f4515834502c2022451340d9829e055449c81d9127d024e1a683370f210246501894080e713a4027834d128e281c4a0406d9272223c49f8227123211243cf85af01c5018e44780e2809f25044a1804f0df6251a027c93f0b6e357409e893b00c62b5404888ab16b60fbc012807d172e290c1fb827b06060b0449e8211127202d410e8b470b760d4c2748137007633dc014876d00da013c49385850e3e1ddc2a580d9145a10cc5018c67157e0df43c0837518f61b8c10f8d47059615fc4ef88151456279c1168cb7199a1eb40fe404f80da024449e813d127604ec0318939004a02d422884cf11fa0b04108821d06a613a40c5807d00761f7420c83b5009e0bbc44080cb10ee10e4501807312b6167c02585ad0fce0e3c3e88275137d01ce1a982c10e12088c14880010f72193449083370f2201ec477406d812224f409e893b0276246422884cf004a0b041088063127202d410e8093009e22044c786350c6618dc3f38a2900d9013e05a83b505de0b04108841909d2062c03e845106fa013c490807b01ea04c412f80ff00e61424287828d0915013e1778353031602d4160821108a2013c14e8a9904da037c1b8837302b203ba049c9270ede18a431581fe812306dc1c8894080c72504031893d036e0e42031c94100c61bec4a1408386fa063a031c9410076018c22d8abb111e1f7443b88d911ca238c46a8925124611444a184e906a604f444a893b127e1e7c5108a55029a0a240718839100a0944045821b01e1018e4a0888f0076250c031889b1406251a031c03b03260b04108818d05760c444a0807d0fba250c1a9809300c623943328425012214a404185c51242048c0b189a8812300ec3ee89430126018c4728665084a235c44787e903260b04108818d12820e9404882bb08de18841888451099e24fc5108449100a10ac00085af124201ec1e981070465024e48c893e80c700ec310861d05760c444a0819300fa0b0410884510fba024c44787dd0fd225041a984e90076064c1608211074a0244188807d08a2235442b8a231406018c310861d00fa0b0410887dd0a0e24fc4d88a8310e60a440f480fb1391018e4d889470c42187415d887305221ee407d808b0f4622e411d812701ea018c10340938cca07fc47b8425128e024c2a085c50245068e16084c11556294c1b7856b0e31064e1888936829b0ffc4b681d88123043c108893b0b9e06ac4af80bb01222762087c59b053e0782054c2b112c206f42b5409b809e299201ec03d1282280c4a1403d927e098c0c9821310ca21b442d88610576075c5a3892f1276251c4a18c7b06c200f43b78262807b2f5c03e82c10076138c2b68b97056225240df81bd16b6296411b817112320a1c54d826712d20c9c1528087065a042c43c8939085e188430581fb0e1201743be83af004e1b9c26b85410346053408780a904fa026c01e42a5999a252448c80291a8e251c15d8b47128a32dc4a0877d11fa16dc3f686210c2a03e46ae8a33127214fc3958179053325741014287882e2502142c945106e1632131c2630076252448c893e84e30aec305890e84c7098c4a089470df6250a131c86510da00ec1554237927624f42e38b5b168e08d45eb86230c2e24e456a8abf026e0c0211ac93b127a171c5a3892f14b22d6c18d82ff15aa1cdc17a4203999a16dc23a41ff91fa2b420fbc945196e16dc55b418f928e2904235818e83af29bc4a040ed81ee19d407641c7841e08344a28087036e108c19f88df0f8a15ac4438428838725041a9890682cb2d6c4978825127a0bfc18d82f50cfe2b52014c029128103f62f68343135503164a2832b0da100a60148353128500a601488cd127500a62e3893d127e031410889491232083c106833f042606dc4088339004a00a40e181c7124e24e415e85f70a8205943e281d70b8e03f449e41d78e7a13ec066894703b21a3c3614165804a2dbc05f842903ae124207ec4f3128503162e3893d127e)))) (q (q (ReplayFast.packedGroup 6 0x67e42085f0826333340cf406993ce08b2017c02f026201a20ddc5b70be10026177854d0011052609881491151024665b80908373021c21180f6836b200440985de833720544a58cd5130e06d44bb81550dda11e40cd80c0836333543a841a393ce01020cfc247050216dc52d41959972333413540d5968e24ec06a82f50329019e4a2865b0656019c1104199933200a42e1407f92722b5409b82ca80eb00d41678945018a021c211865b0589019e10c8075016201fc296800500cd06563ae840a83272514423845482a727440a9841a80cb01941ef418784220c1a0c0c0bb002a192a062c011002e03120bec0130399053e160807d14550306060814f054502264a6808882f701f418640f381e624da082c105082105e618482928007000c17041738582297a0b4c79f04a101760ac805d1291059e03e8328828f000c25a4119828e009200cc01b003102061608080812f046404b41658006096a0adc4c5129104ee1c08938825b000c54441278582269207fc00309e903e603e89a0819701f44d140bd8422000c28b40b7825a250a056c1d1128502ae0bc8942810701f42aa407195aa041c5694053972e0a2a026c943009a251c5018940809b00940b980ad0c3e250402683c102b20edc4a289cd0106000406c85f70f8e17ac2ef8173015a02f420b8943086205fc274886d03ea0e542df836f02d10136055804d00a625044188943076e25141e080cd01fe020c03888690582057415840539282033405583b7128a0f0407f883100a601c44a14053830e2e5c5ad829b015620c449d8b47125e2964521893d0b8e319c0c2804d017a0edc4a281730b6e0f040ac8cb701fe020c5eb82c102ca25a41588841064e056c2f88d5d10be0b046338945139a32dc4a18c7b0b7607d437d881510b20df46a3894b01f20a62026c941009a05ec0be841704d224f41db8945078205cc05680bd019a000404181d7080624ec4a18255103e09b42748103072a0dbc1d080b7129204ec47e888101961f4411186f5122e16840bd831c809b105c1e0817302b202f4041804d017a217c134893d076e25141e089cd02b202b4066808305be24ec363886d0806216414280f91036014c355822b0b3a16b40b3404d89860aac10981270f4a24ec2018181009a00f40b38037016e040c12a4181809609520b9c025017a03343ad893d007a100c5258a7282671e7c3c186ba81ff030c01240fd968e0c6a060c17305d1020e1e287fa80e3101c1ac80ff02b224ec249893d0d8a1e6420b88510bbe130c2a089470582132c03880c1127204cc04140c192da223c1ff80fc80e30f6c260404783ae24ec1dd83b7031e01c4249893d0d8a1fd41dc804707760edc1ac892106f5011e19681bf008d01c60eb894507720eec3fa83b7031e01c4060845702b2101c2bc40c1851e06fc023407180fa01c44b98946808f0304023893d0f3200ac49d855702b20d6446885051272012c2f6888f03f6207c0cc81f90301063e49084e2830324f449d881b127217b411581810df6193c4a34047808e094a03ec07d0049061e03e802482e70da4001891481fb03f44a4416d837625220b5c1d912910586161894880c7018c4a4406d80da25220acc9191291055600181e282a7000c1004151800606e20a7c003057105365108948826b26c44a4405f8006017a099c55b129104a62808948824f1a844a440b9800602e2091c003101d043e00184ac821b000c3ab40ff8fba2522078c003079903be347894881d7000c31340e38276252206fc0030e4d0376144894881b311244a440d391c22522050c7231291026e49289488133248c4a44093928a220452687c08123252c03b4089844228d43804077999a16dc4844073851a27fa02cc0870a5a0b0441580b514a100764a689c08033006400e857c80ab24e4372893e809f08441a683071285000e0018abb128100160f983e2800700940018007000a24ec15f81ab042224f449f89190cb61fc40278211016a1054506810f1281013e49c879f031a013c44785ed0abe25ac02b892a8007000c4a24005804a24f449f80050f3e12043b640058006251400380250aaa03ec108852d010e0b0414689a308a21fc449e893f1232016410e80550e3e156c223884d01a6250c26780050846250202ac93d000e00940018945010e14b44d1855501f601640018945000e0094108852d010e0b044d182ad076a06fc0de832b0a3e153402a8940800b03ec1608087033e0ebc075833b0392001405040598fe224fc48c80b5057624e406b888f0bda131421e81d50fb61bc43074055928a0cac2968087051a108c04d83e100aa0f7c11080dd0c0e15cc02c4065851a0262027c2a907a2043c4a0400780fa0092001c943009e0d3400180651275000e027834d08a21d6c044809108a201cc2678007009e0d342748003112a24e44478941027a01dc49e816d0de21a8c3f383671106073c13984ed0fae1f4a03bc0fd127d001e027834d09d2114403984cf0006225449c888f127a250409e88fd0fba05440a985af000e000c49c893d0f3e24fa003c02505820b9c0c38183092e119c34e82bb10a619ec43980f50f7222e2001c0d9128204f404884e9009e0d34108845114fa2aac31280df09a203c4027834d09d2114444a80d9011224f44a0813d00e600ec3ee8881000604a419a81f50f96) (q (ReplayFast.packedGroup 6 0x62c24c812d150606f419b83d105de048408f8275072500be4a0894306a6001c296818b01be14e422884e902460b1c2a6805f0fea2a0c035833701fe154a007c943008a2502004c943000e2e5c5ad829b0086290c4a0803f0b8e35740c5804f168e084416080b50012043401784251102046455f82f500a625042dd8c67030a0c5400c87b70262333400484e908a200ec2db8cf718f606bc0078cb702a900be1088039007e013c5a3894106a613a40f08451142200ec0038b9716b60a6c311804314861b142e387d90f3a223c43a826d0a721dc40b2802f00a60bd449f8abf0bda29340bb84f90f2d00be4a08c6700321edc0c283150b7635742db803b19ee31ec40a8ccd0262279c3d689b5033632dc108802e809f13a44a0835308a2265a01fc943127604f44a040399282250c01c813d168d00e64a18007128201141608211007200ec2db801918ce31ec40a8943067a001c5cb8b5b05362b544558a4313aa00a43f082e50f6e25042dd89e7005a084467b8451035e04342748009199a072400789b5196e00c201cc945137e037c0808451035e13a4004800e806325042dd801918ce00ec67b8d5d033500be4a08423000e14b44a184e908a20d4c087812309820434078854d0792070c47582cd039e26fc13b838c805b08b40ca400f9282011405a82c104220d4c00380870846053c4df80eb00b215cc13b88eb001d006600c893b128213540d580cf128500662e3802f004a251400c8ad5127225040f08007172e0b04504813701aa02d4043814f08462d6c455893f17561d740168b47049e0c044cc8abf178627dc4858a4d087e05ca016c941128a108c05a8007018a0844506807500ce040c016402f8b8e006449c8007007e24fc3ec82110b8e006456a8939128207840038b9711020094228818b0582282406a80b5043a2d6c455877f00722d1c52689d50fc2250c1a98009099e2eac0cc895712520a0c0188149039a00bc0dc843b032500fe49b8abf14122d6c03f8b47128604f44a04039928204f44a1401998ce024c01c803f009e0c546ae8018808711444a08043027a2502021c93b168e21ec4978109157a29641088ad314ba124c0218945018a03ac00981b2809f319c4a08185004900fe01f8941027a250a01fccb9007601cc55f8abd062200fc060804e807f32dc0398abd010603ec01d8007010e084429680f91282108c052893f157e051465c82a70f3e17b44478b97007e32dc0398abd010632e401d8abf010e084429680f905822504052893f028a0a9c3cf87d91286011406f82c703f611043b880b8807f2b4c24e848f007e03f431f8641006200ac3a284a708b2037c163874c80e724fc49d85c7168e32dc4a08007172e21ec012808708460b040a7807317ae069c0608b5b05ea1f840688bab0332242c0d7857281a324ec5a385c710f601cc5eb86c5029e25042118007010e0784569803f12860b2c01b83531302050c3f3818902e9030665c8493128501ce0038b9705fe0bd45ad8a09027100e649f8073126e030449d8ce119c62124421881b1282250c1a98abd0b6e251412580a503c227940a285430b4e0e7c0688bd70efe1b14381864f031200e2068c87b000e2e5c37b875d175503060398943126e16dc4a280a50066169c0a2893e80e7001c2db89450a5a338c670824b1282021c2118211058201640398031127e00fe16080a5111e17b42478943007e03b2049c93f1756250c01282c1042200a42f680a5111e25040f08007172e00fc0fc893b168e08744978171012628245ad8a5914861d744b48053140a2f5c17a890b07ce2afc18b81451176255c4948031029200bc0dc846d0c9e251432487d903e1024e0038b97168e24bc0b882c104221e7c2f6888f12822b4c24780d704f604242b6849314861d744a28a05010e108c494803101d900fe05a80bb027d006601280a5111e25040f081fd1a8e03046b88d730ffe22fc4a18353027a00fc06881e10ffe35c46b988bf09be114424c82c1016a03846b881e11ae61294251833b128200c400c81b90242024c1da40e1905205a449f40d183b61e7c49f403f8582250c2748d731ae2128424d84a50946250455f80d115a602d419d872b0012011407a80f301ca0c5c070807b007e05bc490896e81a3250c4a081e1027a2d1c6b88d73117e1ffc3a38007172e0bcc068893f038a2eaa0fec94112860d4c2748a06834b207c0d2822a814b001c5cb82bb0c46182c5eb893704220294126823483f3250409e894283eb250c63d81d2818300ec67b894318f6074c2f889910dd203020d3c2a917ad05163378168818300ec67b80c105b61f544da8ccd0f5904fe56980bf0ad20aa40d3894106a60e9c4a08353000e2e5c0c380fc823307846b88d73094a128c079813f028a046207fc2750f2102e610880b901fe089415640cf92820d4c0674041952601020d8c1c1036107ce4bb86ed081a03020f3c6950ae9074e4a08c670fd5068e52c88ab125e2b4c20a8b4682732b4c5d5875d03a500865cb82ff102a02b401081a2805f00fc09c802f0c31078e5548acb0aba03020f0c941128e1bec4a140d5800e2e5c5eb82b3141203f2064c349172e0352011cbab172e032401140fd81fa24ea011cad312721a440118a8083b302e40a341d182422a320e7c52d09ed073621c888f003224e20e4c5b71109) (ReplayFast.packedGroup 6 0xe1c004808d136a078c00784230626009417782dd1a8e31ec4a1833d0b76319c03e8b97168e24bc0b8893b14b22a6c4b4876717561d7437b881500d226444f3812f058209b41c3808d001226d40f1800f04fe108433e4005804a0b040218015128e00c449f80b3010a25046338c7b12860cf4030802f042602d402c805700e62f5c03e8b97012e2d1c49781711276296454d89690ece2d6c67b85bb06a6351c0148bab035e13a466681310f22264419b83351506248456a807b13aa0c6c1278007102a26d40f1800f000a108c348890b0ae5034601280b5036e0bac2484061804a31ec0398bd700fa2e5c4a18947012e2d1c49781711276296454d89690ece2d6c49f8cf70b760d4c6a380b500860b0401480b31756115c6ae84e9026213043c8899109a20cdc19a885515061f1456a82b113aa0c6c12782dd05de001c40a89b5014207cc4ae8111001e018420f82ec8197134c02c40c980e6119204bc0730356032a035c031008624fc035814b017902160128943008a250201fc025042600fc0c74071804a077c0c8405b804a25141b0810a805726d44a18d4704da13a43c884771aba35c404b4017804a004c00b820d031d00560128941128a00541ac8423010e02d40398071004a0054039894106b2251421180b5063e0ec401581bf037a20641a7402b804a251418f82490846021c05a82c109c6016c248820d05ba0fac1f283dd065a14d4015814112a501c619d8127005601c44a281bd0c5a250a038c4e3041a20641a7405b804a02d41778490802b009400a89451282108c1608087016a06bc2b94035927a01cc5eb807d172e2eac49f80fd0dee032411a8ad51252051455f4015804a2504633818500e62f5c5d5807d172e00d43ae807105361de44b48315197216cc48586f71082067c00a80251282251421180b5025e33dc49f80d11a8e14f4192890501a6021402d8297010626344a140d1932216cc65c8ccd0f5a26d40f18987102e335200ac0251282319c0c2807317ae2eac03e8b97006a1d74038829b0ef225a418a8cb90b66242c37b819f108225142118081005602d467b80d505ba0bbc06885b319720364012894106ae251418c80150846021c164855902be132c482853101ce254c07484be81b3351c4c88ccd0f5a26d40f18987102e3352068c7c501a6034206ac0730921034e0128945084601f4160853d064a25f448240d199ee351c4c885b3197233dc66687ad102e0342038c02500e629745ad4035804a01cc01a8a5d16b500d60128941128a02d41608029104a034c012894512820c7c2118087058200a44128305125e2d1c0d5803509aa036c07b861306ae01c415a40d3925e0cec5a380350371002e0398bd700fa2e5c00582610dc503464da8cd501a5026608e89390b620262039c0d1128e01cc49f40d3930e078a058c0250162283a068c94314062502067c28d1089032e0ef89e8805b279c0164085928a02145454003800606d2063c00302d90316001816a80bb000c02e40c1800608e205ec00302c1018e001806280db000c03640b98006080a059c00302b1029600181a88143000c104409b8006067204cc003044e252204bc00308f9024e00182e28123000c0ad408980060aaa041c003029901fe001813480eb000c0944073800625ca035c0030ef9019e00180ee80cb000c071405f80060e2202cc0030811015e00181ca80a7000c06e404f80061f1a025c00301b1010e001823c8083000c069403f8006101a01dc003014100c600189cc805f000c2fb40218006026a00cc0030131001e40a8767199a0084004400590fe06c2001c94100062aec49e400398f6250c0128003007e25041a98493030d000e0128007000a32dc4a18003006224fc539804b08a225041a9852d017a1afc1de83bf065624841bd40079286000c569802e800b001c5cb800315a609740b883d718ce22ac52186c1007e16dc00c8315033e00144a14031807600fc00189390c460844305893719ee319c00c82bb0b9e001c569856d04f6010401889b50b6e2e5c12e817107ae2f5c17c8315196e067c1878b5b157e008c1c580771aba0542020c0031272188c305893704220b040c681bf0172020a01fc0031272250400389450a5a00fc15d86230c1609c449b82150582021c211814701be142c032403f8422250c0018939004a2514003845103b21e7401f80871282062c296888f127e17b453980570096010416385470a9a025c3f7899f104e1aac19b8655091209e44644041928a1144087403f92820d4c4a1400380062aec4a040398a9e15d2018c945196e21040e4402f9282001c09e827a801f02444a24009999a0102001c003004900164a085bb0b6e00ec67b801918ce20544a588410f4e26d46668030800725040c58039000a084405a83b505ba0bbc090811f0006250c4a0835709d2043419a80c6800700ec00280070ca200e405a83b5023600243ec85b718ce25040c28bd7172e2d6c14d82b3127608440d18a4312d20c5408382c1127e00640f08cf7024a24846668cb700f628cc42080f50392182c44081450f8207f46a38d5d000500264a08945018a0492002c03900120014059893f128203144a28211005d00160048039127e25144a080c5010e003c211852d0582053c06f803f08be142c0028088807f037c16380870a5a032c4a0894306a6))) (q (ReplayFast.packedGroup 6 0x25042dd807317ae01f45cb800515a609740b888ab153625a463380fd0f6e2d6c0058015157e008c297802d0012132c6a3899113ce153c0e087a7136a01dc0f14009804a01cc03e80051282005449e893f127601940188423010e000c1a9893900860b04059817502fe108401782130012280c274826d08a6003405d83d30152009c05380cf0a6a0f3c1ec818106fe229418b88c900f2044c00b8031000a24e4021886710e61ee4326808b066e120a00bc88f004a01f44a082c108460d4c0ba8087127e001449c893d0f3e002400680bb07a6009c06783cf07b206041bf8405114a0c5c0c1824101890056002893d127e24ec032894106a624e40218075002a001449c893f00ea24f449d8065006225040c484cb002e001404c893c802f088c02787b903ba001449c860b127e24f43cf8043016617b444783aa802b005446581ad012224fc0028939127a1e7c305800310ba065c02180b3034a16c411181eb150500560218007110200141858938800724f400180251286250400a8353127e010c0598089175601f45cb800515a622ac3ae8939127a1e7c5ad807317ae00a407e86f702f22f0c55f87330c1604ec49481ab09aa00cc06589448007005c65b80031971005e012893f008602cc00a8089007605744a0800716b601f45cb800515a622ac0398bd704ba05c454d8969001624f467b82c1002e2afc04c806b00ba012c4a2854100ce0004211828d003605ec05f80bb0ad607d440b8167042e06543d38d47004626d4187803903c5006e01289450846001449c893f063e282c0414017927a00940028939000e182c021893f0bda223c4ce864310e900564a389411406250a001c007000a24e4021893f016617b403f888f013200544198003000e001449c8043127e07ac0f686651026017a001c04b10e6000c43a4015800e001449c8043127e202c403805f03de02f2008c00719ee00b44c889e71aba01cc5eb893f1296054c3d38d711ae626d425188bf03ce07ca007c043127e02cc213802e800f001c0068011127e00fc0074013808624fc05980310a0600ba007c025000a24e4061893f026602cc01e80d700c5001e0128005127224fc2f680c3058204cc021807d016601cc5418a5503ae00f444780171276035c21e805503aa001c10986550ada1f6c49e809900da00040f681e9044201ec2de8a1501f1001e0128005127224fc09986ab00a628ec49e40059282250c0028a03128d0016012800700fa00d44a2853b0a6a14f40438cb917562e5c00283e70b4a01cc0688b5b05360abc5eb896906061b8c4a18353008a31ec05a82c109d2007456a88ab0eba1bdc3f68195001e001403980d117ae00d465c8943000e251429e8d470036007c072820d041e01c400a400f8562025416e82ef11921e446668335001e004c015802505ba14d429d894305de23241a980450aee23ac21683c7071e045c0c0402b898211dc122895300b633dc46387ad0055003e1c3800f04410076012894309d200d44a2808706a60114002801d00e602d4160893f01661e7c0238491056206ac109820f0f8a24ec0048001066a018c03288730f2205145134035804a01cc068894306a60114002801d17ae01f41f38241016a2e5c1608bab127e025c49d80350d2223041278abf15aa13a402382b10f8a0cd43c883210189011e4a184e906a6010c49f80b31582074201ac94314060094002894300e62f5c03e83e717562e5c0228097127603445a3892f14b21d7437b8c7b16b60a6c157896913be02b44a785a506061b8c00d801f01ca351c6ae80250b7601a402280a1017233dc05b80170c5a32da007c20d037a055a003c007001e251a00ec93d11e60bac0db8049011e0792007c94314062502003c025000e16dc666894300e62f5c5d5807d172e00141f385a5003e006c01480d101ca2d6c14d82af12d20c0c371800f010e32dc4a081f51466011404b81c9168e24bc412875d0dee205c66a82d7061e35745018d470125003e012800700620014021807d058224fc059828d013a08c4109820d041e00bc22b800e800f00940398bd700fa001416089451972021c146809d041a083c6b880071a8e03444a18071002b009403e800507ce2eac5cb8b5b05360abc4b48029168e24bc412875d0dee31ec4ef85a506060c9c4a08c67008a18b42dd881519ee35740a9400f89d2136c53c8486801313a403784530981001e0128005058201f44a28087051a0834221820f000e136c4a14007804a0014160807d010e0a34221809d013e08c40b181a1041e248423984b10ac60cd44a140059286250450180251a8e251c4a08085002a02d4021807d172e0b0449f80b31756250c63d8353067a001420b80c9086210dc49e8b5b009a01cc01e81d705361f140c7829517ae005c49d826f043a011c03d8051034632dc666875d153616dc4b48a3303a6072417b81af020a277428c87bd003a02c401a823f006e220406388171036193c66a846d0c820b5c2b281e3107a07dc057854f02561a441a1824f02d22b52002c07301a200140128c6718f601cc5eb807d172e005404289411286251c04b8b47125e05c449d80d114b22a6c4b4876717561d7449f8cf7067a16ec0188d47016a010c16080b3073e0e6c18b83990f7a1bdc40a806913ce2644003802506da0dbc040400782fe00bc10982b104da) (q (ReplayFast.packedGroup 4 0x241098013005e15044a180030ba10026012894100e600040db817d000e0cfc4fd855e800f00040db83ad128100164a080010a8a250a001c025041e083400081c7019a0d52000c9431282000437d8946800324f40028003000224fc00380990095001e0018001000a003449d8009128a24f4003811500d9001e49f80b3127a019400280990181000e0048945006225041a984e90006084c1078921001d000e012800906be15ac002800d127a24fc49d806500e62514059855f124208bc005802500060b04006893b127a08740048945006225040028939008624fc0208a03000e1eec045820b040a1fcc29987b5006e2234025400b81320302003c007000625045018d471aba24f449f800d12760014569807d172e01cc5eb80fd1756093c00485bb003200845ad88ab04ba05c454d8969001624e43cf8cf7002216bc37a86610e621ce45e1869105a231ec4a7809b117a223c24b4011927e01cc5eb89570d2225140038b5b00fa2e5c0028ad3115601cc5eb825d02e22a6c4b4800b196e095c0dd8cf718f602ac2a780a4801b25041a984e90e6900266338009197225041a985bb16b62eac03e8b97000a2b4c455807317ae09740b88a9b12d2002c63d8767140623346a3824f01fa2054008400992820d4c00484e90e690026012800719ee) (ReplayFast.packedGroup 0 0x25128200040db8073008624fc059817d000a251c0518007067e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44008805000000000000000000004000880004000000860000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44008805000000000000000000004000880004000000860000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44008805000000000000000000004000880004000000860000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 59, 86, 103, 107, 122, 204, 206, 215, 219, 230, 234] 0x44008805000000000000000000004000880004000000860000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j11.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
