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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x140c49c45078e4e1c940ec45038cbe276c33045018e461c840ec44ff8c2219320f5c1eb127911de3c88476834b06940ee44f192761b5c4f386d489db244448a895489b7252410584da89bf20bc4fb882889bb074c0ee426d978209b45e1441b8836251226dc5290a35134e3ff87230c2217121c9c943072626d41c743938726250a266c71f129105a60b486a7128d12d649e818309d607820e5c827039620b2258c183090112ae0bb8260895324dc160807b01e111ee1608211056111de10282b488e7252447989f911dd11be49b808708d70b0407844618ca224da224c451087f154428a443d910e22344aa43f5906e0fd2213c87f10fa255220ec3c10786075a20dc3a510360fd641d81dc87cf195449b43e1927a1ba422884ed09810f6e4d4872e87a3243c481851a87971f6c3ef81d8875709844ca825c874b251440b81cf10350e8e1dd83b703ad0e5e1df83bd03ad0e263ec8874870f0e641cf81da870b37bc6ff42cf859e309a1c0c2cf18490da61678c2286cf0b3c610434b859e307a141c283166d0d261418b34868f0a0c599434585062cc21a1c283165d0a361468b2886830a34593433f851a2c9219ec28d16450cee1468b20851f0a3c5854339851e2c22196c28f160d0cae1478b0486530a3c581431384622bea188c29b15450c3e14d8aa0861b0a6c54f430b85362a72184c16115010c1e1488a70860b0a445374303852e298a15fc29714c10a1652982bf050a2912180c2bf14810bfe49885a485fb24bc19642fb925e0caa0b5c92f02d5013e499804e85e30ca43de894685db0d4c26042db8c46249c3bb42d38de21a8436e42d18cfa19fc4aa42cf983607bc60e41e183c224f2165c94106ee00e41bf42bb92761b744e786da853329e453d808b8bb2022c4a2428f95fe079c580428d963a2c7c0c3428796722cec0dcc1b912761b2449e4283965607dc596425995d62ba455e8989157d08c61188ae515a508c616482bb04430a6c5528289152e0a64543829114ee0a3c12c8283050e0a3411882211bfa37ec503422184422852118c23114450a361468a2c850f0a1c51d42838506292a12cc25914b50a3e1478a6885770a6c144816105220a5c55c8abb15522a8c5498a9515162a0c5388a63057609e614282791486291451f8a3302ca28c215dca53149e0aea164c29b051205845678ad1157a2afc1628ab515462a54163ca8114f225d453d42c5957e2af4553898315510afe15f8a2f03c628c215fc27914650aee32d893885372a640f98a9a8513058414c8a8482c30a6c15d8289050a09e452a8a57149e290c5228a3f1466058451842bb852e299214dc29114e50a6614c8297051e299a14cc29114e90a5e52e81f114bd0a4653581e514d90a3e12c828914b10966141825914910a0e143828314710a1e146828714550a36146828f1bf637e4502428f8442284a146c23114410a2612c8285148d09661418259146d0a0e143828314510a1e14382891bf237dc501428984422842143c231143d0a1612c8279146909661418259144d0a0e14182851bee37d450042858442283a141c231143909e612c8a2504f20a0c6f98df113f90a0e1108a0a84f308c450c425984b209e46fa8df313fd09e61108a0c84b3286c118c933142d08864978a08801700244e6800a842f00244e5800a840700244e4800a840300244e3800a83ff00244df800a83fb00244d7800a800f00144b2800683ef00144b1800683e700144b0800683e300144af800683df00044ae800283cf00044ad800283cb00044ac800283c700044ab800283bb24d4498895083b724cc497894e83b324c449a894c83af24bc499894a83ab234c00541d38fa2001a0e8c7cf000d073e3e68006839b1f2c00341cb8f92001a0e4c7c7000d071e3d68002838b1ea400141c38d7a001a0d7c695000506b6348800283531a3c00141a78c06001a0d2c601000d068e2fd8006834317e4003419d8bee001a0cdc5f5000d06662f98006832f170c00141958b7e001a0c9c5bd000d06462dd8006831f16e4003418d8b6e001a0c5c5b5000d06262cc8002830b165c00141678b2a000a0b2c593000505862c8800282bf001c2c7800482b7001c2c6800482ab001c2c5800482a3001c2c48004829f001c2c38004824b001c2c280048237000c2c18000822f000c2c080008227000c2bf8000821f000c2be8000821b000c2bd8000821700242bb800a820f00242ba800a820b00242b9800a81fb157c00440e9887a0022073c34b0009038e1a4800481bb0d1400240d786860012066c33f0009031619e800481670ce400240ad86260002055c311000102a61878000814f0c3400040a586160002051c309000102861828008813f066c002409d8332001204dc197000902660ca8004812f064c002408383220012038c18d000901be0a8800080db02b4002406b81520012033c0a700090196052800480c7028c0024061813e001202fc09d0009017604d800480b301c4000405780de000202ac06b0001014e03280048087018c002403980c2001201ac05f000900ce02e8004805f0164002402d80ae0012014c0550009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005004e000801300050046000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0xd1419e832b16251af61438b3e8d270c2c3498299060a0afc18086bc8b47168c01b89368d3f367427a8d9e8d07226c34f87170d2d05f66868d0b02fa342c2128d0c82fb220c4a2415783ce06cc0be81568cbb079403d80728c0f24ec37a86828c0b0794302865c8b73078c303458783ce161a0bbc1770b71204e0f2852a9017246c25844d383ca134a169c2d3127515c61a9894289df252447f889911d911262248948801713bc005842f0ae10f9e49b864f13a60f9a2b6c2ad13320ac210bc415042e13442b640af83e602ba374c6e912791bbe377893c8a37146c4a445158a2a252228ec51d12911bb6376893c8dbf1b7c49d43df87be25123d9c1ef0f65201e45689468407080c4904805842e15b2078c0f1126d19363268936900720644a2431583de0c52400c81b128911a623489468ff7079c0ab43dd87ba25121f1c3e3128911060ff844087cb0f944a246c183ee1b023f0c1e500e51f7e07589368fb703b449b40ef81de24da079c0f3126d0dde1bb89408fab078c012437586ea25023e8c007069911c6238894688db11b44a345058402141234bc1e70d2d0dfe1bf894086fb0df44a0437986f225023e7c8af128d1f3645889468db71b6c49d46dd8dba24ea36bc6d712751f2e45989468f93085c49547c7872a250a1c5c38b12851f1647789488f8723cc4a447c191d625223dec8a9128d1ed647a89488f6323c44a447af91da252228bc5171291199633289388f5b07942e246698cd224e232fc65f1271199e33389388cc3198449c46638cc624e2371c00b0ae100de01b89408dab0cb43718af315ea096449c8ad315b22b0c36a87ab954e189c554459999c2166467147a996de1be45b841df85d216cc0ef86ee8f47113c0eb478d8dea077235ec6bd14a114462888dc28efb14446e04299853229f2349c693151917ee13382651282076c19085fb06fd1dd6069820f0d211dae11b899104751da664783a119211a460f283bb0d211d4e5e0875317851d2e670883d19c51d2644789388e8f001c0ed474598020ba45ff4743979e2f445e08bc3176a1d064d58bac86f70dec4a044f589ea250a39fc18309111ce64a0837f12d20dea399c41d0a3d1cc622a872d89d612fa0f4c1e9127912fe25f89b9096d1c7641c883512a91c6e3ee87e1087f10fc4a44709928e0c84248846c81eb24dc07a896901e11c16131825e886710cc49c86a98bda197a2afc55f12911a661f9883d128918b62d9859b8722250a1d6c1e30b3505a60b4893a8627323c1d68c9084631b943758283051a1b4c58d828f0d520c4c118816105120a6c57d8afd058a1a6406ccaa9154e2bac5748a7914f6036431689368d332a0454a869915522bac545865712711a665518a9115422adc5658ad315c10c4e34c8ab106261bee12c8ac68d530c4c12c86a915962b8c1188afc8dd70a1c5a246e596ae2d1a36cc28716851b4e19c86e50db22b8c36986a915991b9657c86e38db22b7456946d98da62b2456382c50dab1afc55646d38d7e1a6455946bf861a1afc364830706061af414246c9853229fa35fc693151d1af64a186bd1272293c2d98a4c8d7b24f4527804d149907f660681fd181d1aee624800718951ae662b836518b11ade68e88911a3514be49d852f128e364c4638d948a5f364c2678d948a2314446df86011b7914464a385111b7e14bc6de45118a22252235acddf042e3782357cde7001637a2354c699156e0c4434986a785122a4a34cc30f0d320c2614c83088d331a4c548429994f20a6449b808914f51a564a18c3d066e30ea349ca890af62a2a343cae915d61a2434381dc8d2301fc039468f929223fc38888f28d0b1eec40f46838b421b7a33fc947039a0724454467d8ba21cba303c6070b3e166a32ec7ed0b96171232dc6050c0e076232acd71093635ca329c947115e27bc4584651902a2512325c17b0b710bb627482ec8c8f18044a345198a322522317c9390c4618363ce865e8c071b6449d4601920214bc4a445ff9272198c0cd85fd8cde07722fdc94104c6099413481db075e17c44a945f9840e08240eb45f7898e13444a945f58ca624da2f9c0f10efe24ea29ac53504d208da2f8c941098e0ec41bf45ef84ca081c0ac823a8bc3124424981da8bbb02ec05f81d68bb7117c22e81d68bb3250c1ca85cf912e24e22e1c8fd0b790d961b289428b83251440d89ef1039066e49c86630336197a2dfc38706f116f640b89448b7722ac4a3419d9062067441345b984ca097a2dbc25704ba020c2dac26703b5169e425884d03b9169611a8973047109ce5e08273178514466de8dbf0a2224144a245999092210c0ee45978a7a0f7a2cacb751715164e5e0826b1785164641889d71055163e228858d89d212da2c5c81f1289009e01389408b131b2c2c3c69d0d2d14de27485368b0b110c4a345839b4e08046d444778efe1e442bf84768b0306640d0866a8aff269c156419d833a13722bec8ef13da23d22bdc5ef127115e66598cc88aef34a40ff8d2a8ae737242b94575937a146a285c50b1ba515ce2858dd08adf182c327456b92761b8c37286de8abf14744d285148aa7154c332455b855e268c155455393a2199a29bc443096d14c64a184e9072114ae30285c489b725242a884da8a4f1bcc37b8954892b35c424a8d728a2336f429f8dbe8a1737341018dce8a07) (ReplayFast.packedGroup 6 0x162a409c5e71025133e2678946863b0c745054a0d927a011c49e84f9030606d40f04a0b866a0c5233cc9390bda140a33bc6790cee2552504c93d0de21aac37743a7874e076a503c5510a3d272e04789ca940b150432e807b047e08da4dfc2e3137d280e1ac894094031bc40ee49ff923217b441341998342066433049fd96de07ec5b849f397821d545e146b58f522d7444946af8d6a096435749ef993227b66378c828e072dbc3818b70936b35c44608d72806703c401987da890b12144da848893cf20ec2f1882c93cb35446b249e1915222b237ecb6f0dfa2dc24efcb97173d169e5e087571785069e67085a719c5068e0d381a3100127760a281da8437086c10e81d693b7083410781d693b332e4660448f9aba12544898d691afa26ba246c48f091927465758ae90287050c0a481da8d2f1a5c0ec49cd99b233ba4e5c0750fc127266778d02938f0d844c449c198520bc461549bf836e0aaa4dec4e9098126ee0c8818b0cc1064e36b81930db926ce34c81da935f247c412850b113a22a42b988ac891b12344a94383870614124d6c75103b926ae36186c703b126a65cf8bb4934b13ac4c649a383a620ba0d2c9390bda20b40e581a50cc926862e487ac933b19a44eb8662933724e433685e30cc926664a48211132f14b428b49938bd21eb24c7c9370bae1e24326498d836e12da4c4c1b709e612da323c2bd05b20ac22e8c77f12e915062a08646864f24dc33685d108c103064a3893b0d4a231c3e640bd817a03040eb42f185e20c9c4a2498383b21b3c1d649798ef625d636287768da31eec3de414d829a052c4a946cf8da21b3c0ec496d85c60ada365c6cd0d9607624b4c2e90af6197a4b3c17f0ff525961bc89b306f9258e49b85d30cda11820e8c7cd03a216ea4b0c457088611444a387a391fe1eba045c08b126d14fe296853f0f5d113622687a28c03252429682190a3114fe300853f128d257e44c889b03b110964a08883084a2512178c2f112812576265844305d90e861d0894092b7132c1a984bc92b335346b0481b9a7a344440d495799ce33ea4a8ccbd19ad253e65e8cd0929b3254655494b8d7a31fa49fcc6b18fd1ae66358c8486970d2c35c4933978e2f6a498cbc717c124be35f8bb0925b2e6c5d8492b97362eda2c4c589171524a65a68b668a5f14bc5b04893969a2d82448c8891126334a444c889112232fa444c867111232b2433c867110f221c64b48678d7a21864338c808d7b1a5443081fd8d7a07f461846958d2a31b2430c92106cf0d9c4308bf29243215c42ec85d17b9215e427885190ae2f22427c6bf109b21445d946bf8d7e1e9e4278b9c8d7f16242d4c84d171916262b4834386862dda2b4c52f06770cec5b1452f8a5e0a1e1438b4e8acf079405d807d043a01ca295c7f90b92079438c85e90a55079e0f3889b0e4a162227ec7a70b510cbe21d832e82e313f40b844af8ad212ba0b6c56702d91ad635f88b08d5f1afc195cad906561ad4578452f8d7e0ca619486af15b514462978510912f225c288489f8a5e227a48fc897113d24766b78d82923735b46c149179ade3602489cd6d1b01243e6a28d5a920b35146ac49019a0e207a47dccdf19e923d666e8cf491e7337c67948f199ba33ca477ccb3199523ae6458ca091cf323465048e1991a328a46fc81918ed205e40b8c76859f2f9c16748d797d20b3a431cbe910c523565df8bd291a72ef45e948d1977e2f52467cb93174d22ce5ca8ba8846308c45c148b195b20ca235fc8af0d7e2aba457caab15890e166eb8384915b37541c248ab9bae376a454cdd51bb51b4e3698b6a8dab1b4c5b442318da608c45b64345868a2d42369c8a90db20d241a086d50da62c62454c34516a922861a28b52870b37641c2450b9b96142a288cdbb0a21227e6dc85108efb36dc3be489d9b6a1df2297cd910a5d225e6c7852e9097363442548259b16212a411cd871049207e68c88228d6f345c40f45779a2a15dc35b8d228aef15dc69848939976224665488899926221e63e88678d2a31a240ccc371031205e61c8818902b30d440b46bb9866205235ccc2f0d791a560fe86b90d7630b434a8c3e8d771aec62646b98d72316a167cbfb059d218e5fe82ce87032fe41c0474597ee0e021b4cbf506d10d2e5f8836683fb21841a581fd17de1d1460141fd83fa3042430cbd910bb2f1442bcbaf10a32e64427cb89109b2dcc1a1cb5f06770a1c5a5432995de0caa143c6b5050e0d0c19d8b1115da0ca2143c28716791ad656b86af95562b02349ca3f0d25160e51e8692870b0e142c186b51bc9160e3578dec870b0e142c186b51bc5160e3578dea8a5f160c6d2852f1b35160e2c18dae9097212c6d1852f1b31212e2c18dac904b20946d0852f1b2d20962c18daa9047208c35b8d26904715dc69a481f903e1adc692481f8aee34ca40dc81b0d6e348240dc5771a5d206640c881b0d2a311a40dc6bb18a9206635c8c62902f205c40c86951889206635d8c52902f1ae46304815902a205c34a8c42902f1aec62848158d72317a35ec6bd102a1a5462048158d76313a35ec6b918b90b3e16786bd0e8a302a35ec1fd18310e061c086bd0e8a302235ec1fd182d0da61b486bd0e8a301a35ec1fd18290d9e1b386bd0e8a301235ec1fd18250d1619e83470daa0cfe58a833e867b0a1c5a0432b8d7a))) (q (ReplayFast.packedGroup 6 0x243e49c8ad30f561aba482c9410bee28ea0bec17d121d207e40f890e8d77207c482436986d21aea36ac6d516f929e63698b7e921f29e4487481994f2355a2bbc57719ce340240ac8151382206463c4b1f902a31d253dc81518e515de2bb8a7a8d6f341435b479181a62c7a16bc93b05ae1e4449b46258c4a24e2585c41d1615295e52b894696770b0406181b712d9264e3ec85cd13250c761ae83b706392ce648c855914e929b60a78a6c8183132c060473f8aa21cfa59bc937082611ba2a1c5410a852c9e1af8b26959f116456745b98b6216e2552cd711ae61954552496788aa259a17dc2f105f517ae35e892889a7172c2f584d2966b220430588749667251c47e81d0966324643d84b2f88a62cb622a81d6965723f44a44b298c2e1e6438f85d0964f114c5054b259a061ada591c0470fa92c8616182b912a52c7e06a81d6963b168c1bb4b17818603da58aca3906fd2c4e1088b11858208da079c0f313021f7a587c0d30fc12c3644083888b6705f448243f987f21d2c4a2404d809a16cc49e4b0b8fea0e5c4a2888f110221d2584c05d00c208da583c937010203d217ec2f105f92c166758b0394f633fc2bb406d916e35ca033c06700da08da031c06300d608da580c93708c2273c2fa4a018dea28020e1c1c303b90fe667083f919c5292e010801f13a224dc52f89389393292c412490992121f224abc9c90d6d206e4ab881a95ff189c55489b895a318442e4870f15a112362468141028e1782032c23300ca08e2578cbb517952bbe6be882495db00b407748639206218a139c863128909b6139826d12a516d613285b495b71204066848895af251c35185ba8fe725242a8820b0a3515566e385551b891fbe3f787f303b12b463f985eb0f592b3e1de8319069e282a560c2b313020aaa2a9c553127127ce4a183350a61169e4f985a703b92a9625089528b731b1c2dc475d97821d745e149b192820dec4d88378953f250426585be8117022c2658940953b109443a4a9b94f2355254cc5d303b92a5e279895a950f18ac31481d892cf06cc4b349e382d21ef2178c2f1128117ee4f18946811717ec4a040898112022a4b2ca1703e2076a2fdc965006217ea4f1c80713c61f2a542c0310b7f25041a985be8ff7250401884230ff529fe4a083b5084628860188378940f00c40ed46278c4e24e24c9c61d132527563ed806301dd17f633685fc8ff7250419284cb06ed199e49c866313aa199a04dc233013608da0bac941063e0dfa0acc15902ea1fea4e9c79d12f1180646384bb0a3b0d4c4a0404d809a250a10ac949042a117c30085da842b2524296851b0a3a08541cb4601872e180219bc337128526e63578ad28a5314a4503437592820dd44dc837c935f14b41ef4901928a274c401469f8d3e35ac48e8a4b135d123e34f848e91431a7c4d748978d3e225a0bec17d1201206e510817d1035208e34f88228aef05f42bb46bd8d2622821a5c9c10695160e34989c10b061af464246bb93821aea42bc6930b06215c5f048159382205246fc9c111bd1b5634986d4868b1a4c1a246d38d261b4a444c58313821a4c4448cd09297160c34989c1129524be3498583125d213e3498583109d22462c189c10d262242433c5830d2627044338caa8a5f160c349852e92431a4c2c189208b131a4c2c185888ad31a4c2c185688d5f1a4c2c186ae8d7f1a4c2c186bf176d29f611888ce916708c4459491f8d3e247a288c69f0a21227e34f889e90971a7c42548258d3e2092487ca21121d241651089048d6f05f435b481f82fa342440f4a7b9442350253cca211a8506d630e87ff10dd06c60d881b503ad29de49b80c3126e105c0194a758306097a539c1bd037e075a537c593179d29b649c81510b5e17fa533c93b0c0e168437a8a668ebb1d743ad81dc94d7035c0ed4a6992761b7c533c9e30c05299627981bb096d287e49b8417141f00ac3ed48639102283a40bc941073e00c41be4381938205f4510869f175a164c4968bcb12622f941c08863102a205c63988eb190e15e464e88f119622404662890519b2244c677891f1a06142c35b8a1f1a8615cc6aa889d1ad235f44124a6192921c7c48c87c094bf2bac33a8ae894bb05a4352823a94b7050409f85f694b324f43ce86ee94af257c50e81d894ab06dc17182b2949735fc6ae8d64949324ec2cf87890dad291e6b88a171ae529166b88d73116e22f421e4a438b061a4c2b485950b1229063d48b5c938712e44e184ba94770de451cc39b073a254a51bc38706661f1a51ac087011216f24b9c93701de25cc07945ab8b5616741d64a338102099c11d4a3192761b6c37a883103b928be49e82e3145b060c0f442b585c60ad2515cc7b1286327464f8a298ed2320c6328c6e944f326464d876918ca24fa512c50b113a15cc50f4a23818615b6160856c943b251c47e87b90b7508c63498b47143a08c2510cd3708ae34e2349cb0d02d22c3a2c1c93b0d26168c2c149c1938225020bec17d1281287e6ee8384943b0d1436945e78c3a179c3d640f180be01740784a1b8f522d2250cc4e9090100f601e80270fa9285e46088bf03b9285631085b10759284e209840a9347187431081d8906320c433f819d0f7920c60e781c91061063e0c781950cc10636332818d0cbd07360e689a2942319c43398954941f175c2de49d393a6) (q (ReplayFast.packedGroup 6 0x13e1de87f5170224f40278937128a22040b688fd0c0a06640608113009a250c28785090a2602a405580ad14322c240c384d70dde0aec17486a302d2077c53382d70efe0ac4119862701122c042fe893883bf161c4a241998de2251437a8b67140105b64a1869682cb001c0ee40c192861a5c1de89450fea02b4287851307a2013c028c9371102175c400883b074a250c5c0893d01562c242c784d7127606e450086a50575013e53c8b8116b624f40558943161224ec3d486d50a262e145c888b3168e0d145b28b79171e2e943a0858f03720ef44a2895d128e23f4056850f015213a42458d4709ae28640c38d5d02261da463d8017002210743fa8ca70e96333465b8cf703de013c34186a51272243c44789a3112616545d08bbb0e86235c3ad8bd717c61d1440a88eb0af223c42d980c114f2005c008841d1272223c1de8945128e23f46a38187009a2e0449e8d850fea329c2aa874b199a32dc67b887518ce21fc43e8a7b190e32746588cc519b2164c6778b25153635a448e88310f3e1e5c3d28bad176a2f2c5ef836918de320c64c88b6809f31ec4a18769022601346ae895d015a02a42878a19030e02ac58484d709d2122c2c7893b037205944a38b810a12144c00b8011083a1fd41de81ef009e079c5438939124e25144a388fd127a223c3ce8a59058221d437986f50dee1b040448581101e1cac119404f98f6250c3b48113009a35744ae80ad0152143c50c818701562c2426b84e90916163c49d81b902ca0ef44a289470bd22e0449e85090a261fd405282c11272223c0278939111e25144a388fd009a0ba40ef86f30dea1bdc3608089033208cc0ee8a170d85013e23d804f11b2238c58989e7070e1b44329816916e608ca027c017002210743138939111e250c4ae80ab015a02a428785e9022601345c085090a261fd40528875084a205c027805102da2c4c1c38b7302d608ca060c8e511b2238c4c989e70182076245bccaf198233546758b031aa235946bf88250a22142c4f085730efa208c6bc8d73116e22f42134831927a1bbc0cd86f30dea1bdc50084ed02be20c23adc9270e2a274a395ca1713c51b4625189648d8705a436846c1928a0fd444788fd0836200c43f887d0f7613b44f381dc82cb2e0449e893b0f520ef44a28947168e351c2878513002e004420e87f5136a1a8c5a688c10de2194c36086ef1136238c47482e918ce1b0c16b893b0de21a8c3bd874f0eb61cac158825d0c4e15ec49c87ad111e257c49d86c70db605940b3886e8d872e5c3618a7917022d6c36a8513170a2e44459834516ca2de45c78ba50e822e7c5dd874311ae361400b8011083a1fd46538555077a25143a58ccd196e33dc0f78bad0b262ed45e58be50e8a2054475857911e216cc4898a7b190e32746588cc519b233bc5928a9b1ad235f441285110a1627842b9877d104635e46b28d51160633ac66a8cc1195e32646418c6f06d22f7c4988bd7125a2a1c2ca8aa91372224a361c79f1271044e4a1850f015202b408985e9943213a404bc0970915173e48788928227250c05480ab02260e1c29845879532106a089c9430d2e02ac0548017002210741de89450fea144c2848b81127a161c05689430bd2044c49d86c711fa07cc2e78b13126e167c3028a0114d20b5c03281690576231c584469792ba251a302c945106e2d0a0b5c16902d5173e49e81f30a1e030649d86a50d8e2c244ae84e909ae03040e8848b142e28042ce86da822724ec36388fd03e6250c47188dd161213a41c585cf161a21bc49b816702260b04352816900c917a6056893b170224f42878509077a251405481ef0c0a28c42f481d90d862e22302c50903de23945ba8b0a8bd324e42f489930c0a2c4c49b458792862e0449e850f0a1202a405681ef0b0e239434b89f38c1624e234bc937127624e458986211346187434d86c314621a5a2c3c50903de161c4f98717161527ce4d189388b0f189c4a1850f015202ac05681ef161213a42c789f306de0db424081b91276061c2c38b8d0c4e18444ea4b8d83b218544ea4a31830e2862089c93b09ae132c51886f10db5043608681130d861a743568696971307642c3893a96172c4c49b8b0b1271161e44d8586970302ac056898912852dde134826312a52c2e00b80110c162c2a5bac7170e3207625b9c0e101be0df2589c26701022c4a4b1c93d05c606dc25a45f5926e17d44e7896294f32fb416b8bea8da729e43698b69933e2d92369c6d316f9267e5b78b7116ba267c5ad469792be1a5a5b3c5d308351a0633d868103b9275649b82c113a9103e2f6818c87cb102c20c840f12a5031605980c507c9039e07380dd07c90cc6198831489631544258499792920e5c4cb4b0988a226f230dc61b0c3e0762031c06300ce2c240574b63836e0ada2bfccc51afa33646b48cef164a2a6a157c57f055d25b6102896c96c318243bb4b5f9af235946a88b5996062d5e3a58cea969f0b042ee82ac969b24ec37886a30db92d2e47e8584809b013449c4b45810e08ca5a1c7bb1201105620a895296830b0406182ac8beb24dc2e9866d0be92cfe22984550f2125de11c8977047523463f288d0967b1fc4447886e91ab14ec40248d191fa27aa3a0c8d511a22f045e18bb90e8128ee4a388ff0b751fce2a088fd0fe527ae4a487af13d61ed215ac1b70569) (ReplayFast.packedGroup 6 0x17da2d2c1630b491d565e588e484fb1d540b2827c8ea31d4433e4c1194f630425f5c90f17d5308e03381da984332744774beb8bd62de2416c5ed1059235e4a18c7b0ed22faa1aec35d11ad22ae4af89ea883314e420c438591560e12334c14f0cd1307e67586b6983b2c7c6434c1b99da1ada60cc70b08da1cba456c54111fa145a454c8a91159305e4ee82ce982b2bac3408ae897b32f645874c138d5e224a608cc87181f32745bd4c0d999a253a605c41d087d2f9e6438c9d11de23c45f34c098a5a021c11b4c0796861ae25f3cc8316f62f7c66c8be6980b31945c846c1972e2e7c49586c09807336c6774b918d7224fe5c88c7b127d30065cb8bff909e2ff65a18592876720ec41743af96ee0ecc1d74be58a8224022aacd710aaa35ca374c5af0dd12ebe2ee89390b0e24da46bc3c11415046e1088b40821b046c390810c902b235c40a48b7916e205246fc8d711bd2c5645b88de9157142c45548a98a1622a2477cb1511dd2e3658a8cc696f72c5466246d38da62e3a472cbe511c92cee5bd8b8c87c30c4c1f045f385ae17ca4a6cbaf126d24ce4a6893a8eb7188c3ad48d191a225223e9c20516751c3e1b287d2888f1f9c387431d888e0c721a5c93306952fee03d8232974f2bac5748ba713a124266778ccd19b12216442890897f3321c64e4bf784ae018412f4bf5979624c25f9ccdb12ad1d4e3a989de875f0ebc2da4857999a3352334c93902a219a21b4c85706d12fbe5ca892a978f220c21185c0926724bc2c989329723326c5c847538ea62f2a4f7c9ef178d2f765758ae917ba27423a9c75317592f0e5f7834a974f001c340426f97822f0c1378ba68e8f29b40ee427197822f0c3ae827104de1d1a5f8c8191ad12fbe5e9893297db319c4a0894318f61da41bb4beb99062f7a5f4c14509191c1616f870497cf33bc6608b2519aa207c582848e97c72f8c4724be19ae21bb46b94b7996f22e320bac39902e91c3e2e6870e97bf32645c84bdd83ee1a021d7c3af16ed2f6e4498b9497b308fc11d470f8e1e179a3e8c3990fa12f565ca8ba097a72e544964bd18efa15ca5e6cc7119052f2664c8bc797223302513ca2717212f1666a8b04977f2f7c1b44bbd972a2e845da4bb78a72254a4d6c94106a226b25d9c9ef17212486490834a93bb35c44b48d72929b1bc435186da916704fc4ee43a785aa10a41d348059166219c4a6870d8ed2319220cc41910090dde49f894c81c31c3438781d881bf038406f837697632f041388bc2953332dc54c489191221d2c40d4baf8b4219bc1f3447188e2251a36fc93b0de21a8436f4bab8bfa0f9a5d4c93b0dea168430149ef98f6250c4a08c670ed227ba512c3f50ba61702425c84b14492e9e13881da973b081452a4a2798f6250c6388c83144d204e4cd81dc8b97172c4094b9b8c0a077a5ccc5590aa21ed24ebcbc104fa2f0a334c5fd14da16bc4eb8668970b07cc0ee41a3874a068c0ee4a4391662532139c7b904e5227644e85728d3f22043ec860b111e21da2c3c7d9111e2cd2247cb8510321a7c2478586859f1d0c5c282ce87031d0c5c283808f5729bc3d58a42929b1d0c4a6458394de1eac53c858290af1eac537885691df1d0c47745798e8615e2444c7430f5629bc53c888891671eac53788b2925f1eac537892e909f1eac537884e91231d0c53787ab14f22242297c7ab0a5d24863d58a6f124116263d58a6f0b111abe3d586ae972b29bc2ca46bf94de1eac35f4a7d94de29f2118ca6f04622e4e5c98ba88a172e142854573970a15ca5c8c743195d2e3e5378b90971b29bc5c74b158e8632c2071c37f0596038c2da49ad882a2c52236c74f135911a623480fd08d9219e53787430f5631ec4334a25970a227c51249698dda07cc50b41af82f60994325896904b506b60d681af0b752e2617887388e0f1c1c5c3c8fd010e2512498c93106d1027e04f823a970b37142ac8dc68e8732943fa8ca685032eec3a1427d850209f40ed4a6f970a084c5c34991975a2ee4537447188e226442364b738b6a1daa5b3ca9b1ad1109e213858a968724cc1a54a9f9282076c0188a9e9627168c49d4b0b864a0dfa54cc94f103502162da81db010a08ea52ccbc104de2f0a2c8cb970b262e7c57841d383a61642518c31309751fbe0ec87ef0f6505760ae81568ad31eac49c8ad314be15a24f4c5b504c11eae3d5893893bf2e845da86c0937329ec64347718ee22f5a4c0c4cb089613020a6c14d0cc525960db896c929702240438802923b24ec2d18a6891430ba43b3855a8e13251c1908709132211c220ac40d082921f61b48bcb17bd218e04f81da8e8b21f43e0457f90c625121b4ca7906d10b3e53c874117760b3c5e788df17c623ac3a2857914f623c464385b3193a244c658857f11410d2e53c834a91cb29e43a248d794f2235a45bca79059d22ce53c894a90cf29e4433487d93d21ed2418c5410f69203e061893680af015402b82568f4b252448187dd0f891e5e6448a2a8e572f3c3a1875313bd1c1e2a088ff04651bb625184a503b51b5618984cb0ca51b4652a8981137d1b0e5b7870716e11b062c98bca8b0f351c6a845818d8a24ea2aac4a50da1070e0c981c30db90e9e29288048627135c4a041e7991e324418983a6809f013c4a041138dde1bb402684f50715013e49d89430156013c060c1b90b1d)))) (q (q (ReplayFast.packedGroup 6 0x1fc44b0499d933a24e2255c265095520fe41f8ce298fb250463e857083d3026403881e898fb0aa429b894298f306e425b49f78bba0aba4b8c31f06f907ae05f802b13ed07a649e81e912e207aa5c2c703170a07d2511c211144531de45c820298eb16640f8861e90c7218c0bc81da98d731ac4a44c73810e211a636c9490fd6010a635c95f11fe179a59bc35907a9200e401890101121f6a3b9c7730eda179a407c80f166d31a62bd85ed04b5319651b81da953b104454e4a3b9476251a631cb03181a33b2630c21b0da128b601a893a8f5b115425b45df927a13ac51645c78b8e177c3d64c53921e2eea3d5c7ab12752f664a2812502aa0fd43ee8802975f056c0aa8c1512712cb649c860b111e154a4c1c1d90b62260a4fec6d3068a2d1a17fc937006e0bfa213c4271289162610e8bd8814f029c49e43698b120da23a9c20b0a5102f605e89368b1316243a949f7802227f21dac589076922ae45589449367246462948858efe26ca3e1cbaf127515d61a98b2c840f18241034515929215d428a45e792921f0c4fb87ae8afb15f44a4444f8ffe179a0aec44f02b91d5e3c7888484fb1d5c13e435d88b20d7230fc61f19c130b6616893a98bf007400c81f493431ffc4d04c5d843626fa069c0d3080e10141b28c5b167e13044a18a0b066a1f1c1b58940842f0b0c10b4c5b89d2250a2e1c2f10632170c4a246b78d6e33ac676874b1972253a2c6c77f1889034e1b280d314e6250c59f858c97d31ebc22b858c87df2fa44a243b187de0ec25abcb570d6d31660fb859898af1a8c15d486383d231244314c5594e612da629c5590306015a06bc945010e0f7c1f1809b01ae018a628c93700660dea627c2d70efe0ac2425cd791b62212a626c48b132a121a4d9c2d71739187e67183f91365183649c85b10c3e18325f4c31907bd12362468be9027e17820fdc1db03f60aea625c319164d31260f4802f03c129865308948817b02f450f81d6987730ec49d4c4792761dfc3628a66988b24ec3628b4c9887251c35288ff03a130f64a48927184b1fc4530c1bb13f62982585c95f12912b5e47f87c4929b23f44a641b183ae06c402381ec8f9725042658b0a89bb2b5c26e87ca97b7336c47d85b31226247c1c2889d104a35f46b48a9b164a215c67844cf918e133a25cc31309712eee5ad893d12762d1c3d48bda812f025c2404b45858214b41088b44908f0844296809a907f20fc4238954975f1e2436f45e78e46179a5b7c74b19710cc618b8330876b1d4c5df42fd82d60bf4197817287630fdc2fb43af84ca099c1d783b1076a076a51dc6a5147515fe4a287e50afd2c8e01687de884f1c7421349fd83622c8a395cb9f13222eec3954461926e175c44084608ea7243c35e8b6516f22e8435f87530e0925364a489270fca1eba272c4e5097520b6447882c83eb2dbc5b8893b0f5224f44fe81f491132e5c5d6859311111c1648786bd16ca2de44498b950d822e5c42784c98b2624c201ac51d006a106622189888087252447e804286f7169403142078f3a1742100c4c905aa1062021c95f0f5d00d649c8c41175e161c17187d3128e2cc44a488fd1882309422b8c3d13d61ebc10987b50ab2060c382800b122a24445d786090efe22144a0804309e62ce40bb826704d20e1c1bd83e7006a1dfc304894d128e0f9c3368a11142e230c2fd86530f761a8c10340359422120c1008333082a16d41bf8375008212cc01a81ec86f7168c1bd8375081a17da10bc53b042d30f659887dd1291309e3cd871f096930965d78c410b0e310462187d2975f310449b8c251312115422982c1175e2592612c7d3126d2eae2a5825e96c315e44784885918a2212598c45113112cb62638a97873a1ce222fc013002e117a532c18d0349117e22f8a6493771dec35286dc923b175460c48ab936a2894523480b86261302366c33303b5081e49b877f1755010e021851c80c716d403181da82bb081c0ae44c3929223f445544b58efe2d820ddc9490e3e2cc2021c0430eda06ea0a3c5b5028e2dda0ddc0430d8a1b340dc89bb12921f744a08c4103762a5c25a89468377115c0dd44b592921f7427988fd0f621ebc48c880b0ab2257c05180b303ca0b8c6138207014d010e02184431282010c0db8a9687ab06dc26140a78366075c02384b4808724e44dd8c41128e060c4a488fd187a24dc3bf89410fba0bc427986090b0e2534171800b1886115c53087af1732084c382817704be099c1348387014e015c17a85b5008206dc5b181ed0c020b0c0fc8043184a254c20a83d51889029e05384f3165a06cc02381ed096a1be448e8b3f0fa907d60fa81da988b10ac22042f581ba0bd2621c937138e161a620c9bb187f249c4a44c3d9312029c22a82c10bba2592596c0a716592d2e0a0814703b5126e250849b12a50bd6059848283772d2c3d7400b8aae0bd400541b3837606ca61dcc2d168d30e66c2882480db01b46b84c37843219724ddc451131214720c7c9bb031e1b6a031c08100c516ae2d581d8986b2d0c5f64c33809a197a618c5510306095a53ac55114e92bc65cf8af1177d30be52e85ba874f13441d34c2d8bd61ad65bc86b5167530ae19b88269853231c26045a584ca1692532c4f314ca06cc25b4c278306097c25a80410b6930964808ad707e906ce0d981d68f9323143e44bcb8856) (q (ReplayFast.packedGroup 6 0xdd2662cbad0b262ed43aa45eb8bd62de459d899f182532fe64c8b6516762a745a48c1297d724ec5a387a917d532f635e8b46997729f453a4cb596522fe4653c7411322329a64fcc9f16f52e3664f8b8c91df327c4774c9d993a2e324eccb1f13b1322658f8c88996729ec4ec4cb194f632224fec9fd174531b64fe8ba4846327f411846d38da62e8a5fcc6d317492ca636982308f571eac495490f8f5624b235ec7ab17411abe48786bc8bd71abc2f547bf8f7e07624c1cc65128525365fc89488c37186c4c147ed924e2ca2286c61d0a191d4e4a6894882eb05d44a04591882e164208bc11718d907ae1aa81ea888b11143a940f381e624da3a2c7451291172e3f685ca8aeb15d44a04caf8b5e2672656c457134929d63a08a749953319c6164ca797c622da53aca75116d32865d688d38b26234a64cc6af0d7930b66508b47068a1b4c56986af185a32645d288df05022e841608ad30d5e01bc4b28bba994b0c7c1ef4ca386421ce2650cb47068a1b4c5eb8b151932326e616890e993308c464bcba50e81277e22189de843b013c593407980f2023c1dd821d161d32562ab86e29927008400c82c10b6a0204102876a80c324f4171821f036e0182647c0370dad08e611c8948991b17b44478826990324e42d8879d133931f622b84be8c7b35c46b988bf094618f449d4c59924e2e72629c52d0a3f114428f4c3b837e163a618c1ef14e5309e4a487f914c1305e49c888f0d51172e39185ca8b2f251403f8596941f24dc04384230582283a605c0870a692fe648c85010f81018649e84eb00c1201e22b8443100d0f161e287dd0a2d08e62288238970b31ec4a189d911d61c3453d4aff93b619722e1c31b0b86251a54ec93d16b61ea44984a758e562f8a510c4cf05d91cfe0b381890db5171e27084e712a514363ff85c68963115c2ac850d0af9033662c861e80c324f439f84b1019a018241fc83f19c1277e1998491189927664708c7b190d24c65b28b789063021c11b8c091061200e4a2858b1106200a473c07d0fc115be49b85fd0add22ee16c82e712a522d662d8c4c8fdf081416082b08e131c242da47bf8f7e1edc3f7478597722f3a333c8b5117625520c5c7971292062c151c2a3037e11440de899689b7252410f823883172524228818b059f251c26d418b91ca351c431879700b229cc05480ab129227f4118893b0f5206dc5ad8b47068a2d945bc8ba50e821f3c57f8bbb17420a045eb8be3102a2514228862719ee1d2c66681c1196e36146ae8db3128631ec2748c2912622eb42a88c4d143209145e088e718ce29ec64388e113661bd41d08c91059e2f9c6b9806d18de22f45df86c10d4a064c36d878b0f0a062c0c8843d0ccd26ce6a38ba1128a1d2c65b89410ed20e7c60b493198f60d14247cb6516f225143a58cb713be2efc58f8c8711c228ac2bc8b7b11e233642d98cef164a123c5818ceb19aa27ba473c94309d214c42ec804d0d5324e43cf86a891cb250c46ac95d1281218e3cb82a308911f3e4a4879708a206f415181bf03611e5e62d894908a212fc4a04773968a25122c6c58d128d1b2e3658c268c7b1b0c5c24625944216d22c8c423128a10943f288748843108446a458d82d2278c4fd87ce8a7f249c59e43ef85e20df2037c94100de0aa615484bf18b50f761f5831f07b901860c18c4914ea30c4030886285430a8449e42a789d20a9a1c0c3610b1d0da62f6888f03950a9e1b084b6854313e40f042958e96276211cc9490aa214520d8cc0b129105de2c6893a80df11444a489271282250c63e8947129230943f88939111e0da464082a9054e0a8414a8a2d128a01bc4a4862506d213cc5168945127631f44a38c250fe224e4447845705520a9c15085410a7e1dcc3da87630ab226cc3988b3f0306114c12b88750bba06c4053857b126e1be431e8b2c80df01bc0fb81770956099404d85590af608e404381cb03d22fe449b406f9272223c31289490fe20da45168945153a320415382950702021c119806f07de17721c0cc81172e29f456986af0d7a1b4c5d1874118fa251c4a48c250b262eb45dc8bcf18761644472881506d228b465c8b470ed224e46d88d851a8e24dc55e8a5f0f5624b44988b1f11ce2cfc67b8c6718de1e5c5bd8ccd07012fe62fe8b2c8c7b18f45344bdb870e0ccc2cd4971873225c21b4cbdb06d224e25edc937017e02ec59743ef815a0fba1c0c9430ed215e463d8d5d17ce235c63a8cc1136a2f6a1b4cd8508a236c46668369167e33da1b4c3691282250c3b48c7b18ce32045cb89fd17462bfc61d872b173e223c6468927127a1e746ae8a7d0e8231f46a389470c4a114459f8c250b0e2eb465c866913362ed46298a4707010da66408b9714fa27f45d1874115fe30ec3958c6711be24f463e894707f21d2c65c8c8f03ee0da41fc8c7d128e320449e8c8f03ee319c5cb89fd17462bfc61d872b17f229ec47286c117750da65bd8369192615e21b4c74b197232344938d5d18fa351c4a381f7136a2f6c6608ad319c2338c34c83f903ea319c52f894318f6079c5ef8c8318de32344938b5b19022e5c63e894708a211542298c250bba2d1c5d68abd06d1324e4a18c7b03ce23aa5fcc94318f6079c5fc4c8f8b32311a445c9390ce6222c3324c8199021c54646c4511291322e27986009903114463fc949124e) (ReplayFast.packedGroup 6 0x93c6694db98d7a2ed2641c9b918de320a6dbccf518ea2f7c66089cd19aa25626a6cb251a9936d659f89be98c7351c4a38cc31b5e33545928d4d16df2c145b78c629907320c6d045218a42151c28f44ff926e172427f4db1892a351a631c95118c536be42b8cda8ca3333447a43c58ca215041e2499b9272223c4cd4dad877e31526d5cabd15a6335a603c593175a2e5c55e8ad3121e301c3804da985c603522cbc3a30822102a192c945064a165a6d3cabd1b4d0c7618e80a69b4f368c5258b97168e326c5cf893b19ca369c5d5c15b02c92dde5bb8bab1641369e5cb8abd168e326c5cf893b126e368c689cd1319c934de69b81da8b37250c19a834f0b352f6e4a18bdb03b536963f889191059368e5cb8b470f56337a384c93711021c226d0c7011aa9357e4f78d5e9b3f2eb42c98cc717e936763698b2886432504265835306420e641bf4d9b928e23922cbc4110b2d36663d48bef19ca2fd45eb8bd31b2f1fb45d64c0598e232246798d5511ae30126abc5e30aa511de53984769aab2edc14ac8f51aae362414a89cc9a5f0d841e183c118a9327e5f68d5483cf303c64f81e71a5e275c43e4cc796b6331c49e4d8d957a24dc49c8ad31b1914be55e852f126d289651281dc9b2b1d542c94cc792762d1c3d48cc69b270fe45f04d91837a1eb206ac1bf01aa156a4e4cd511a96362c48f88a9139222726c7c3bd077e29ca425cd7d1095363652f88669ac32c146a68bf11a8e12546b04d4f9aa6352a6a6cd511a96362c4ad8d4c92b32c9440f8b0517e2353c48d8495123e351c454895b12b1286e66f8ce514361eaa6c5cd5d123535564a88c1f1aa9165e4a283bb0b2d362666688f519aa336c6ab4ced8d5e33b26a7cb25103e20645f88d4e89df25243fe84ee9b07252448c8d828f4b252448c87a49b0f31b44c84d838fba1ec26c0cd65070a35fc4ac484b9a8a212a6bdc42f1929359e4798cc11acd35de44e88a89aeb0cd42434d6d99aa300c60f86bb1aa9299648f8d6c89cb131c272440f911e103a503c973160e281a3d0cd0f04ce05923caca650f2a1e844aa4d6f8cce0fd269cc10707cb10ac1f243b199c20ec467145ab934616aa3e8c33719190fc63e883eb87d60fc44a94a6b929e15da4adcd5d1afa35fc6b88d73136a35942528a6a888734e44a384431a72251c0db894309e6256c4a04d5f999a357a6b6c959070935ae4798d679806355a6b1c8f5129e1aec60d8d549ac3246c6a74d4d923e3532678cd5119e1357e47a8cd50b66350c4898b251ab7247c5b383851afa25626acc9cd1aaf16cc5928d5592262d9c6a7c91f1afa35364548959904a22722bbcceb0aed245e4ac8d7a9033206448b4d4b903235aa6a2ca9b122d33c654d8d6a99b7336c67848f599b223d26a1ccd919e12ca65948740846308c43a04a7d94fa1d0248fcdb1123d227e6d8889e913b36c444e4d419b66247a69ecdb3113917862f08946923b049448e4d159a7a251a4d0c611134126be4d789448d7f1af435f403d86c600f23d5c6bd0f5531f60dc8c7c8a1b1c642864117821e045a0f5c00d03d530ae68a89428d7b326c35e4b3798561222275c44309d62cda69fc57911e51c0667a8bde8dff166437f87009a7b1eec45f87bc985715646158c4c923b056c48e4d399282250c1a98d391a772504396c1b70e5934e64a4871511fe249c3f881b717d134de04789e8966f132c59b413f954a04fc2aa467784623282168c06d19f20b4433b4d35813a1412699cd711ae626d42528ba69a0722f465e8d028e0719c433385fc82cb1c0c3618164976f2edc5c64d31962626c20f3c0230042079a697c0190036079a1abcc2906ae250245ecb47193505960b281f48cef35c46b9806d148e22f433b4d2d87ea1eec4014d2b95a60d2a5e1c5cf178534a62528c749a4f10742224d25927e3302691c7151291343e5d68d0e8cfb11b433e4d21928e24343dc85fa9a3f0b8c03782b69a3b2f546624d1b929211440d84d199972303a33ec67d03b9345e5ef8b8c8e031c042cc4d15983a327a1fbcce107ee338a689c7030d0d34466378d0c9a1f2f54681483f97aa2fba1f9c3f303e91c06380883e9a1b32246514c118ed23042396c4510e59342e5e88d85104534260378bd69a0f16d459c4d05975a2f0e2c98bc294d729ac6a84c9f981e28a464f4af18b262bc2681cbb519bd277e27489de9a0331c463d8a27190633045c68cdb11f61aec3a58cee935f021c4d74cb198de32c267fcc710d7133f62a385230a3d25c64b8894099f7115c39647a38f4625222ffc9390c1217fa67ccd71117a35ca4dec361137933d64a087691285079e0f3894299e72edc4774ced99362a745a44ce98f52304c5e94cbf96b632fa651cc9f176f31ec641453f8c4614fa517c75b127128864a0839919451c2649b86090be90f561b084f307a900f60df803c805f24f40db8a2f005e258a1d7ca2112810bf60ed803105f9022e04583af1281178613385e10e1108be2998bb6845b08b411787da99cf129453540c581ce03142414ce597de337e43e859294d72c0c63a8cea87c70f8c0198a6a8a5f24e45698a5f0a5d33765a385ea99af2d1c4874cd388a60cd450c4cd189d231321d9c5e3076530ce3a48c32999f0e5c62949bb937624ea665cbe3170933265fc899098a715441058c52998f173c5e9437581ba))) (q (q (ReplayFast.packedGroup 6 0x137449b852b12ba2494491869f0f3e182c44785ed021a134c47e87dd12322cb4354840f111619c42d881d912be1ee40e385fb1ade20ca329c93903aa21b4434894112920d4c49d84dd021a13a432d8d9112ba351c49b852b09a6249449188fd0fba246452f85b903b2257c0f787b90f7e1e442fd86530ccf24dc440882d106a20343818b008ca732dc55e8b4719361abc5fc8bd7172e32ec3958be3170a15e463d893b0f522e7c6c2893715a615a450d868f18563712297c74b11e6273435d8cb7144e330466a8c1f139215dc5f6894e89bb2f5c3578941129207541a98b4719362fe4274865b172e1cac5f18cbb126e14ac4ae8d471b0a249449188fd0fba24643b48d5d127a2d746568989036e14bc3e2893915a617b4447860b1b4e2764361894106a624ec49c89371102182c2fa888f0bda13a4518895d167e2284207888b0cca19c4329895d09ba20b2329cb9b0d46199c32946c399ee31ec6338c1d184233344168c83106a20e437e44dd90121372295c9410a561a5a35cc6510d72358232dc93b12921fc448c8941126e1a9429886ff08ae196a295cabd0d5e25044a481d50a562d1c64d8bf9165225746a38d85124a248c67b8cb917ae357449b893915a615a452f85ed0c1632f41408be3102a1b0c60b8b2d170a16c416885790dfe369c6df8d8913dd1b0e55e86af128225240ea852b06a62d1c64d8bf9126e24e452f8ad30ad232f41408b2917ae2f8c40a893b12ba351c6c2892512461fc467b8cb91232357449e8b5d195a14c46d38dbf13b2333436146ff929224643888ad11b551b0e65c85790ca219cc6008b710c7a1b0c37f8d588a6325243888ad68a572af4357852b172e1b4c4a2894106a232e45eb893712722b4c52f8cdd19761cac5f18d8512ba13a43ca893b1b46351c6c889d90f2215e4380879f0f5231ec615868f0a611c064a089451b811a3e5a38b97109e2d6c6d48c5c8ce732e42bc8c7b185623d42d98a27180a33046b88d73136a33546738d4c8a57252447f871112820d4448c8937127214ac274893b0d4a1fc43e2845712be196e63e880b1491172e2d886a883ab24dc34781d50b0e24e20eac94317ae075449b8941168e2af42b48ad31b4e24e452f868f1b3613b45ad893b127a1ea46008c710d5e2e5c3698c9b0e562f8c6448cbb13b233cc2e58593175a160c3808bb712ba351c6c28ccd126e24e45d68a5f15a61ea44a08769172e1d2c55e8c7b1486330c63388888b9724e449e893712761d5c274894911fa1f744a089191b0604344f585ed0f3e172c39a873b08ae22644af8c7d075e196c2cf85b1133a197c334888b12661bbc44a85fd07ea31dc29344ed938e06dc59f8db483ab25040b689411b261a3c49c89371102175c4a487dd0c1614ac49d87570d4a2c044c786710ce6167c694895f1a421d1450e81d509d91a3e4a0868f1b2725744a14d0392921fc44a688ff0f121a945ba8c6b040a364c4d0468f928625043b48c7b157a1abc45e8bf916521a3c67b8cb917ae357449b893915a6297c65e8c6705022c545f188eb137215e46078d851b92250c6c289410ed232e449b89490d1e24e46338c7b17ae2af435788bd17f22b4c52f8cbd05022f8c4dc8c0f16522c5447585791a8e251c3f88cf71aba306c5d68d031b8d37266a3894717ae368c6e3cbb31982370e6668a64929b25344a44d2992922dd42958c6a9837252448c87111b011a3e65c894517ae35744a08abd0d5e24dc49c8ad314be33745fc8b29128631ec1a88d8512ba13a43ca8ccd12762d1c4a38d471b221af43c8828117c620545c285791b861ea46e389411276370c3d48cb9157a1abc56989371272297c66e8bf9168e1af41408b2917ae2f8c40a8b850af215a44a1895d1a8e251c6668d850ed231ec6ae84eb0d1e2d6c6338bad04e20d2c1bb8c2b1766330c4a8894f0ca236bc60d86bb1a52358a6e3cb971b4608142c98c2b137e19445ad8c01109e289c6608daf19aa1aec6e28bad100a253c6b18c1b1a51371649c879f0a6134a66a588279ae235cc4da8d290aed14c64a48919199a250c49c8d5d128224dc3f8888f0c16266c2078c8d06d219e452383370b4e01342988b43073e289c06688268d1f252448c893b09d2250449b852b0d4a1c443478c6b08ae31f41d78a489b8725044a289431b831e541a884e91b221e4449e81b71b6b156c171479586320eda37ec93900da26d43ca44eb86b2252427589a5195a251c47f85e7042636d22b7c9371ae235cc4da8a47117e15ba138cbad176a343c43e8a1b18be1bf41384a1b972e24dc49c8a5f15a62af450d4dbf98f630aa6decc7b148536de46b89408adf16842b744ef9292249c2774dab929223fc4af8472904f33046b641c5838a209a4d3c9a7141a086a487cabd126e24e45698a5f121d368649b893914be36aa6c0c9491b7a1f026b6c8f11ad9222644488f1139a335435d8c1b0aee352e6a88d4b1b16247c6ae8d80852b333464e82949ac332e46668d611b41364e2e4857b07b70f6c1d54d619ae235cc4da84a51b6d35566d78b25199a335432885b31aaa364c6b04b7785862dda409c2d712760ab44098c4e929b24644a685011b7b27ec3d8481383720ba4499866910250ede1db8b26881326fc6da84091349299666a86511b5e16cc5928b671236256c5324d4d9b5e33546a64dbb84a6) (ReplayFast.packedGroup 6 0x2e5c3698991001633b45cf8cc5175a2ed42c98cc717ea297c5a38b5b12761ea4569892118e232246ce881513b233cc4a08949199a1fc4103821309d21e541ac8411111e319c5c88bb70b0607a46ae89410996351c0d741e982ea16d44e1829f14e60a4c1d5807f00f225dc11b857b03b602742a0817b0c9612c459b41cb808e039c1388abd0d5e2e5c3698991001633b45cf8cc5175a2ed42c98cc717ea24dc52f8b4716b624ec3d48ad3124231c46448d9d102a27646798941199a015c1ac84111b36357400c801b073e24ec3ce86090d8a1dfc6238c670f962e446a38bb70b06072c62286f1099e29a458985be8397266c5238c75035f36146b6403d835e076a005c94900ae366c02380e7127624e4005893705c61dfc0c186090f3a081c0db82130fe2322c6238c45111e00f40aec1dd133500f600389e91a0e15ec0e5400b9272010400e801b003224dc36282e30306002c274894106b2081c0db821300de25b401e8c8b03da07e40fd8b7702d210ac4b3859681cf366c02b80a792923092023c057008e24ec4a0893d02ba00d419282e30639011e49e8057129224dc02382130e3e24e430481e9014e12ac2bd89630ece30ca053cd471292015c023871f128209c449d8b47127a00d46c280e703d22e5c3578b5d117a2e7c369872b198a367440a8bad176a164c6d08bf513b232e42bc821306b2187c66682351a1206dc506896d0e62139415c83a3014d08d64788593168631c46448ca3139a1aec63389371272297c1388593175a366c5cb8d5d180e330466a8c1f16ce352c48d8577123e253c1c28d8d113a18f457741e9927a0b8a073c4e9005d029e49e818300161e5420880a703d201fc69b853b01cd07a649e81830f2a104405383a300fe329469b40e781ce0ccc1f84047927624e402b893d006a24dc4a082711b3606dc19382e30f2a24f40c182a1008e17e42748c4908220a9c3988cfb165e0e8c2f3807f0a820f7c18f8d370b6a07a411a43279292298461387f70d95044e0c3847f022509c64a48057128224dc2b8871518fe269449e858102da185c4a48715124e24ec4bc82e909de1a9468181d594920ebc4a141c592921fdc44c857c80af250c4a080570d2d02864a285d705a62ea420d4057864e33dc4a0895d1a8e07543a58bd709ba2af43578b47193633245f189371272297c5698569197a015c138893b0f5202845cb8d0518e2322465a89d919e636dc5db88f30b66164c6c28bad0ed207145eb84dd157a1abc4a08b47193633245f189371272297c5698569197a015c138893b0f5202845cb8d0518e2322465a89d919e60c9c6db81d50c1622042fa8cf712ba351c6c287691aba22142b78294838b2d6c0b28ccd18c5059649b8a5f157a36f2050cbd709ba2af43578941168e326c6648be3196a24dc49c8a5f15a615a465e805704e2276449d87a903aa0c9c30588810bea1d2c67b895d1a8e36145d68d5d0f120714633856f16b631bc1a58bb3191233cc5db8d6b0b05015e0ea894106a624ec49c8937064e182c44085f50e962d1c55e856917ae13743578c9b19922f8c65a84e91b2225746c28d5d127a258c017898905c6060c0db888509ca011c22980a70bbe270c2b7821b18ba015402b84d114aa0eac2ab847d08ea02843d089d9126e182c44085f519ee351c4a089e90456099c1f88b9702ca32dc6828c671b7e15e46388b911acd075649b832712722f5c26e8abd0d5e25045a38c9b19922f8c65c8a5f15a615a465e840704e236fc65a89d90af2194449d87a919ee25746a38d851aba075426e8937064e24e45eb8abd0d5e25045a38c9b19922f8c65c8a5f15a615a465e840704e236fc65a89d90af224ec3d48cf712ba351c6c28bad1aba319c6378c89038a2d6c1a586b883ab2e5c6828c711b6e33046d78d891ae235cc4da84a518ea256442b41c5928225240ea8353127624dc3c486a511fe13741028939111e1fc4274895d195a0b8c0db8c59146208ac51d84f107562ce42cf857b0f8a07145ba4407928a0d4c2748d91127a258c017898905c6060c0db84e5008e114c05385df1386086c62e805509a2295402b83ab0142155c23e84750b6a0fc618f83f0864f25041a9893b127213742048937064e11dc329894106a613a46c88405080e2cfc3c88a0b137a0cd41b587c68ca72f5c55e86af168e326c6648be3196a297c5698569197a09c44ec8cb70af21ea44ae8d471b0a2eb410289bf16b60d2c6388d0d199a14ba23bc94903aa25041a984e91b221e543c88ccd064e2f5c26e8abd0d5e2d1c64d8cc917c632d449b893914be2b4c2b48cbd081209c44ec893b0f522494491885912ba36145d6820508ee26fc5ad834b18e23224679874b1a8e35746338b91176e35b42c1cbed19850c9e4a481d512820d4c2748d91128a1e543c88ccd17ae137455e86af168e326c6648be3196a24dc49c8a5f15a615a465e840904e2276465c857912761ea4492892310b225746a38d85175a1da46ae82050b2626fc5ad834b18e234342c1894103aa333449b860b10b224ec4ae8d471b0a35743c48c67064e2e442b78cc11b5e33545f68d628b072e5c2c18bdf198236bc66a84771ac6319c4334477927224dc1688b2d0af6178c3ba84770add102649e89890812114c4d344dd9282137434b452b989e299a26ec9390ca625044a481d51276)) (q (ReplayFast.packedGroup 6 0x2c941388b671ae235cc4da8d8b1a2a1294251856913a222a469e865313ca2c1466a8bc913da2b4c1da8abf0f1229240f48a6701c122863298d5d13c9227e5698442912f31b41ef85ce912b304c365486792920b044cc821110cd22464a4845109b5222e4a38d49092a213a347c15f02aa053c3cf868e911324641b447518f121d42381ccb30e052216123824514311f46129824f12721f4450c48679b1e0ab2221ccbf16b624f449d8b470f52304c5de41eb928625040f584f3036e110c25f845318c12166592884f8b661f2a41cccd50fc7350c3f148138e96300a298c949123214c23f1cc1f0fc51c0e5b08d110e052016228844909d234ba3f4ca73055d1f8e35d87cb96ce351431847c392ba351a3d0c7c30bf918c62ef86311aed1cd65f8891b09fe1cd41c2473b97e2246c27f88a90e6b22742ef86531b622792384cd791b62245a070c90d0f121a94070867c8e0727341384701964a2d9c2ef423198da08c237fcc3506411b2e41f8cde8d8733342e546b7939a36bc3a586c28b970c846d78cd50d6d14ae2e5893888c30f6465c43f3884e2d846888ce119c60fe41f98d0e887f24e43368d56880f2fb419041a399fe349202bc74b080d002e02b800b128205964a184e906a630ec6c88cce80af25040b68937128a220449c860b001611440d1821f00ae10fc3f4893b0bea25042b885510a361504030894309d20ebc63c860503f60594355818b05d214aa0b2c93b127224dc2fa86690d55015e49d89371272015c3058945110217d44a0800b0fba15c465b81a308c2164c5698abd14be2eb45a38db9172e335c5fa86af19ba2fe44c887551b7e33dc594881513b2366c47e84511aba018436587a916b6250c3b484e9075e260463c8d470e96161c30286ff03f634fc49186ab14022f245eb85b314ce0aec601816518f61e1c11a8b2512a2319c4898b67160a22442ef89e5122e15be272829d9a1622a202bc94106b22af435789371272297c5698cdd17f2068c4c88b29175a2d1c6dc84610b261d5440a8b9719ae2fd44ec89451b3623f4005820b12761f7465b84510aa2357403087a9134a2d6c4a189210ed225741c083af0afa351c607874b0c0a34fc37f8bc918061aec6668cd5183e2d9c48d8057034611842c98ad3157a2d1c49d87a9172e2eb449b893914be24845f64057929e15dc4f2865309ca22a46858d791ae235cc4da84a30bfa2cb4440857b0bc6015c0e5856f00320a742db46ff834611842c98ad3157a2d1c49d87a9172e2eb449b893914be24846dc8cd717ea319c67f4461928a002c0d1845100c224e449b87dd1206175c44083a50c1624ec3c484610bfa25042b8894309d20ebc63c82d28adf24e444789370c1624ec6b88d730ade22fc4e788128d8732e45e441a3801625044a184e906a61bfc4a089370d86250c1a984e903461fc448c800b08a224e41768c7906260da413946ff9302251a37ec93d0e591b2e4a0800b0ae21afe22889a484e724e43cf860b04e6266c355c93b1402315c0ee468f88da0774355874c84e32c9440f89130ad21a3c45441b193ca194a0d1c2711286250434b89450fb21d2c65b86c3127224dc3058c170b621e7c4cd8669199a250c0058451128224ec3d48b4706a613a452f8d5d157a291c4ae89a51b2230ec6a38b5b03462b4c35f821118f61abc66e8bf907e2114459487051b2a30ac40a8b85084e273435d89130ad222a469e85df16ce2c9467b81b08d8725044a1800b08a224f41a984e913191af666684768d7320fc6ca41f9928a05540ad888103f11a3e5b385df1a7919c627b82e71af5194e6bf8c388c6335f444f45df9afa30e22c1cd531ac915f66388c888ad336146a044ff9b0a247a272cd85112d137661088f488ef23bc47a44278af223d2207cc2111e1102647788f0880f23bc47943f18d7a0a021efcbd505010c9e49f8b8c864b24fc661432197be330a18ec80512850a861908a9e84e7103c49c4271801611444a0894313322b3c1a984e91b5908d64a2888111fa35cc0368cf9148a229c21385bd124a18c458641a3921a24dc4a288811276175c3c486a503d20384397874f0346168453384ff135507ee49d877f14ce31145cd41f9944a25120f4c945121a1f8c13941cb8aaa049445541af8f1222040504057988e2514584845106261fcc38d81771735002e02b8949124e002c1388d9b1282015c49b8c3d0b2624e42c38cb90d5e2e5c36989911b3a319c46f8ad319ba2e7c6628cb30af206bc5d68da1176a2fd46888c6f1912319c6378cf71aba36144a18bb309d23304017895d1a8e35520d7c93700ae002c30b89390f3a19a41388d9b1336291c2c38cb9157a1abc5cb86d3187a26446ce894918ce237c5698cdd173e331465985790b2633dc6ae89411b0a250c63d87691372303c49d8b470ad225746cc8d471abd011e4a488f912221ed2005c00b128a015c023893d1276039e01a8942808f09c43578b970da625246cd800b128a23f402b87dd037626446ce8ad3126e24e466e8b9f198a20545d68bb50c121e743348593196e24ec5a387a9121e2fd463389d918de34442bc8c8918ce31bc02b89411b0a24dc52f874b04e2366c5cb8d5d157a250c46b803512ba1c246608b5b1a8e291c60189211a02327a005c9431272011c1388d9b126e015c62381cb13ba03340738abd0d5e) (ReplayFast.packedGroup 6 0x31e43f885ed0a622464447868f031e22644d181a4876b35c46b98be1094a2a12145c9390e2224644478dab0c4214aa138c94119522f5c0f58b5b168e0d1449e893b0f5224c46c38be315a6110c4ec8939128613a41a9895d128e1a946a38d5d0ed233dc6338cb1076a1e243058271146206e4303888f087e291c0e9828a84e324ec1da878903d624f44a080e1128613a41a98d9104e2114c2ee845712ba251c3528075084628ec27882f1163a12cc223c2c1055d09be52c8bb1150a09ba1dacbd703d62d6c5a38345127a24ec3d489311b0e2f8c569844318ce32c44a08ca913b224e44a18bad12ba251c6a38d5d0ed233dc55f8ccd0516345c35b81d30d7a2c946b88d73136a34cc2d9873b094a31d41a58b0519aa101a145cc7b13d909c64a0894309d20d4c63c895d128e24ec1d78bd703d62d6c5a38345127a1ea44988d8717c62eb46a38d5d0ed232a4569844313b231ec60e8c7b1272223c5698ccd12761a940f5893d0f522d1c67b8b5b18ce27b468b86b703a61af45928d711ae626d469985b30e7622fc2528c75160a33541908bed06962afc3c4860b087e070a0f4c93905a2355c52341d3999a345c35b86bd10b1069e49d88c30dee1b6a087c93b142a1b7c534895f0f7e1e3203ac93b1282250c1a9876901c225143f28bd7195233dc0f58c7b11d6366c6ae895d1a8e043c633807503e6069c4a28075175e07cc0f5893d01c2366c4a0894312ba319c0878353168e0d1454e8d471aba1a943b48ca918f623ac3d487e512062f5c67b8b5b0e221d4444b8abf15a62f8c1da89b913da0fbc45e41a783d20fbc487407583d6038449c8d9b1282250c4ae8c67021e351c6ae8769195231ec475894517ae33dc03a815f02a2291c3d281e9121d01d60f580e11b3625044a1895d18ce043c4a2835309d236446a38d5d0ed232a463d88eb0fca2f5c67b81a706260ebc518883308a606fc2ee81d7043614c40f4890f1ae235cc2aa847908ea2294047807517ee096c2bf828b00d603d20d3c1eb127a280407089391b3625044a1895d18ce043c4a2835312222d6c5a38345153a31b46a38d5d0d4a1da46548c7b11d61ea465b8bd719ee0aec36d8abf0b9e0f7c5f189b9181e069c5d681e91a1e243c4f689b500ae2f24477827117d9069e352893d088e1e7c0868a570b62167450481dc821f03844a2894312820d4c6cd895d122207ac5a38345153a351c6ae8769195231ec47589390fca240c65b8bd719ee24f422883af18ce074c0878155024a07cc5d7875d034e14345d68d8703d22f8c43e8c2b13da34fc5e485b318062c945b3891b0b562c144f2865309ca22a468583ef1af116ae49e87a9196e25445f681af11e5143628686a5021a295c31083758b62305a0e9c6a512061eec621867f0f7a23740e9410f9282250c3b48cb718f6366c4ae8c6717ae07ac1a98b47068a2a745ad80e1128a24e44888451075e043c6c38be31372303c5d68b091a8e35743528ca911d624f43d48cf714021b7415d8abf0b9e2b4c68789ed00ae2f242d985ab1b361a940708945128625041a9895d122211441d781eb127a280436d80370dba24e408788e90baa03846cd889b127222644d188e31282250c3b48cb718f625746338bd703d60d4c5a38345153a361c5f189b9181e11446a384e91aba32a44758cf703ee26d447c8a4b17ba0e1c19985d919a216441ba45d583ba16744c9895e8b571b542d584511aba26d446088f919a20ccc5ee45ab982a23e41a588570aaa2fb466d83f9164a2c14453881b1819043e3528903127a111c3cf810d0baa295c500810f0b621cfc50485aa922313a46c881b918f2114c16089f6921f07ac5a38345153a361c5f189b9117a337c4f648bd996e303c45e894491e72afc47948f998f6319c5eb81eb168e0d1454e8d8717c626e45d6894511f2244c56985b3088627b402b48f998ce07ac49e87a9196e25145eb8b5b0f122afc56983b50696068c5f6895119b62c945b385df09ca22a45af8d0a91e72d1c5eb8b5b1a5523be65b894512a2336c592817d16b21cea45ec0571792213c3a58bf29067115c17647a58d4a1c443f2890303ba223c2f689190f4a0fd422b8833075e19fa2eac7e503a219fc46e8c8c8b5716ac0ee43ef928a240c2aa8be10baa20ec5ec8031073e2f1c1f748a79a9e160c48d87098ca6139445487091a15222e6ae888a81c30384448489f92762d1c67440e1927625143ec80e1128601bc4a083531b361a943bd81eb127a1b144868949043e11442a883af0b1e146c0d782d30326323c14983f510ce08b62ea8bc70459219e03787038d4a1dec0f5893d0d8a251448683af1376064c6478d2d14011ba649e86f50dd1110e5d6844319bd03864a4845101c207ac49e818b10cd0386070893a84e32f5c49c8c151a5503860708bad03d624f43d4894112860d4c4a2874b196e319c6168bd719ee2d6c5a38345153a31b44c88be3196607a447289471a8e243466f8d111a7e16cc6ae84e9075e31e46668703139a35c46b98b25094a128c5b389d1123615a44548d3d0ca627945828cd5034606bc55f8d2a835f25143ec81ae83d32eb444f40e19282319c61689430ed231ec47581eb127a1ea41a989450e9632dc5eb8cf716b62d1c1a28a9d11ca251c6a386a5121a357427483af18f233345b085b3112e2f8c4dc8c0f139a))))) (q (q (q (ReplayFast.packedGroup 6 0x251410883f5078a170224dc00b0c8618ec4a2815f07ea1f642e044898016046c0de81bf083a314c244815f0016046c0de81bf083a11441088945115a22043ec8b9a8913002c49c845108ea250c1d786ab0cda178c596447985d21e7423d41f9928a1f640fc447583721b1408d44738aa20cc42db43e58422030c23d864707ca22ea223c1d117e9110e31386230561102650184b887ef13a43d6409f928613a40de894106a61eb2041c9490e3e24643f289271b0101c6041807112ed026604c809e834b24e42f686610cf206921f9c94118ce1da461688ea87df17ac49e8b5b0f5222521dac01912860e1c018841715da0e4a09fc1f3028204fa15ac20505690d2e5cb8c990da632fc3958b5b127a24ec5a387a918261ae2193c945082626ba16ac5830e110af604382d50a7608da145c5b518d109be5e68d170e1a0c9a125c40f145210220e8cb5b113e24f20b2c94106a2105c2dd81d10f9a0bc440b816481bb34444f689cd17922c9466a8b05049502ce05980dd1169092e40f8bf1103215a42ef8d3d115109265e681a30e1a2f220e1c94109b22a5a070cabf124101d603a894306c213a46c8824903d624f407081c3049624e2124c94918760922125c9190e2217b434741c3928623544a180e100ea251c125894703d6038449c893d0f3e01d44a1836109d236440dc81bf12761a940e1894916121144189826f1292107449c85ed111e1f640c783f5105a15642af426f80ea250c1b084e91b2206fc0e18949083a11444cc894484970e04153894908ae1c443f8891915ad09264a4821f1a35070e0e1893b058209bc10f845101c2246403a80c312861fc43e882b08387250c03a87f101c2251c2988457137a23fc49d81eb127a25041a5894504920af40e1424981c207ac49e894700ea030c4a187f10a62115c160828b1b760cd4158824b049228621a5c795051729cc0f2828a857b1a943bd891c84db251c44c8a1c81c309b410f80e100ea24ec4a1880504df07ac49e8a2e84db038449d81eb127a252451741c3852624ec3bd81eb127a1b1418984b305a6219a070c07501c2252410f8805128503864a082bd00ea030c4a18361082e13a46c88671037e038410f84510aa22c24399841d0c8e102c21585230bed038603a894312ba351c3b480e10e962f5c0f58b5b168e0d1449e893b0f5224c46c38be315a6110c6338cb1196a2764666840f18f627b468b89cd0d76251c1b0891112721f946ae8bad038601d44a1895d1a8e1da4070874b17ae07ac5ad80c3168e0d1449e893b0f5224c46c38be315a6110c6338cb1196a276420b8ccd081e31ec4f68d17139a1aec0df89470d4a0d844888939111e13a46c886710fca240c5d685970f2a0e8c2158a730436239c323857b04da1fbc10b8251049a09bc259817506961eec0e6880686972f744978abf0f122cb42fe863f0dbd09be1d7848109120cdc24d84df10121ef2136c0750f2a29cc03c80c306c213a46c881bf0b2e10ac20b8ccd12ba351c3b48d5d04da12cc0ba826f16862fb42e583b50f9509b63b4867106c20bb4087847509a209b437f8cd4838732dc5e48cd5183e1f8c39d8d711ae634cc1f785770032253c4b481c317d90af603a80c3088d070e1a581c3157d043e26384e1098103864a08075128625142908bd700ea030c5a3834503d62d6c49e893b0f5224c465a8d8717c62b4c22189d9182625144a18939111e25744a388ff1a8e1da43f88ccd1972319c1f98d1108f2043c434886b10aa31ec4f68bc90d6e335435d80e117da14ac22380750f2a333433880c3037e143410d89150c8e1d1422b8474821f251465c894315a611e40f58bd700ea030c2218b5b168e0d1449e893b0f5224c46c38be318ce34446668cb513b2304c1f98939111e25744a386a51a8e1da4274867106c23574087886d1246249463d89ed17921adc66a86bb01c22fb428682af0c02270c16b82bd03260ec40f487e2821f07ac5eb807501862b4c2218cb916b62d1c1a2893d12761ea44988d8717c6319c68889451286333465a89d918260fcc4ae894711fe1e543b487f10ce20d8463d89ed179233542398075128a250c3ca836109d236441098b4f00ea030c4a289430ce233340f58b5b168e0d1449e893b0f5224c465c8bd7196a361c5f18ad3088627646098c6707e6344410986470e321c5c49c895d1a8e251c1b084e91b22104c6ae81bf0b2e10ac10b8729154a1f8c6708ce307ee21244828037021d11ce4b08be908e611d2290c67106c2030c10f83b91612191c2908bcb142514ae3c587c88a1b07ac5ad807501862d1c569893912ba351c4a3879506c213a46c88ccd0ce2104c6ae893d12761ea45eb8bad037e29cc1d185970436159c21586470af611d42a984b305a205d43f18ce119c60fdc4218bdd042e0d2c4828abf006e1e8223cc075018606e422340e199722f2466a8d5d0d86253c070447592ba351c1b084e91b22357415382ed037e13441d885970fc610ac5524473837e086c32341c38f12299a070c73b0f96209a03ac0e103d624f403a893b145d0696340846e82cb070c0c981f312d210fa03ac94100ea06940b2443f890a33440bd86cc84e326e44f681d2834b03844a0894312ba251c138871111fe069422b891908e506960f5893d12721e7c070894112ba251c49d810d0e221a942748353075e) (q (ReplayFast.packedGroup 6 0x24e4447893d12820844174879f0f3a1544325826f042224e449e879f05d21544325879d03e2250446a845104920ebc47e81ad06ca238c00582c102c6013c198821d08e6076c2da82f100ba30ba137c00b0b0e0b0422181630b22013c198821d08e6076c1b9805d00be03ca0c7c6ef0016061c160828b031e063433085030d3a189c4298681134603d43dc8a348497164c0ad81f3024a05544a08b47068a2a745ad8231127a33343b4874b11aa351c27481ad06ca00f467b83c108a21f7449c8ad3111e0ecc2f18c1513ce0c9c6098d5d001601d419b855911b22eb46648d1d177a2e5c63d80970902161c0e88815170a0e1c0c08abf17ea18b44908c1d049618bc1378bcd0b662f5c4e6831d164a0c845b38cd51b162c1416ac03d19ee30ec16a8ccf15310b6e49c888f1aad093649c810d1346305a124c4e9035a08fe1b28947130225020d6c9391282364c666803d19ee1d2c4a089430ed2319c29f8bd7032e01d45cb869f157e1abc369872d19da1cac5f18c7b13720f045ad8b470b9e1b2c4f68d17139a2c946a38c2d1966103c2d984e906a6364461d8947199e2b4c65b8d5d17922d9c66a891b160a27944538653103615bc4a78d7917da34cc60041978d3e24da0b1c2b1158206f42ee40e989a2108206bc6c5188e1aaa062c9390c46189c074821305820ac41738b41037a00f40df8647129201d43058621032e2194436893b12860d840628163082e2502062c9450826021c1d18c0b142608fc01980d71a72257c2a0853d0a761ed445d855909c603140f783b708a60d5c0d681d8818b0abc57f89cb0b12093406281db0132027421f848309660e0a0d6c2f10359058e07482131272188c03a860b0c4e0b041588647007a2d040df8249128e324c100894305ce2524432885b05b6022403d82af089a250415084cb0b86058c2ba846913590b6e03a82c1042600cc4ef8b72847f251c10082e7058201d42098087074614f4628876b05b6129c191823f098a11c4587844c8493250c1b089390c46189c074821305820ac41738b41037a06fc32380750492021c1d18c0b1a72250410b879512a60abc57f823f16220f642ba424981d2084c49c86230da201d4569834b12762d1c1a28a9d16b631b45eb8b971976173c1e086cb13b231ec43681970c4200f443284c31a0a2f3460e894304de015c65b8249102600f465b8d5d17da33344a883e907c2207c39a4409928a20dc34243eb8a0e2522074c0e912810abe16087e881d324e41f5803d082e219443686270c461874310860b00ea0b043f782af05ce06fc0de84090c46189c16082af037a06fc3f782e7040a191c03a860b07d6105c1ac821708de302c2cb80e90b8e17dc2604409928a010c4a384cb0402111403d81d7063611c42498408888b251c1028a770bc21daa204c491091a281a1f5c03d12922194436862708ae1ebc2c288fd0f46251422a845312720fac0eb85f907460b04502844287d7189c3058a0e87d325445ab43e5927624f43d48b47068a2a745ad86cb0b9d0f8e666874b10710f864a28cb70e9629aa1eac0f70cea1f6a1e5c40307fe19743ed80f70af619d42a943c58032007c010806287870b0423284670636276c5fd81d6807300e402980f6878324ec3d4893d0773002c059c2c101650506005814100be22ec1d5432787ea369216dc32307d60fa20fcc7f1129106a616087d305c6110c437419189e606dc22f84b708ba2d3a059c205016505960dc86c50559057644785af0bda19aa0a5c99b0e8d0516313811b8c4615b2059c1b71a3e295201ec00b00ea084416080c302ba05944a1800b12820e043ec841706c2030c205842f085624e4447811b128e084422888ad19fa07e449e83a709d200f40ae82c118a62c2408785f707ca188c059800b018630dc254857b0296154a059cc5506ba0bc41b989d506e6200c07783f5028a07dc05981da82cb25141dc852d082630240438c73101e0c9c03583e28237250c1b08537037a06fc693403d80161f4c005893d007a11d449d403d927224f42d781f105b608443a4893b0dea1ba437784f5030e11441e0893d12761bd416d89390b5e05941f0803d0dde002c0ae814f02a21d2432b81910d02063c30181a90eca046c4a080c3082e12a461889a2807b0b6c49c893b0dd213d449e86f50e9216bc0f8800b00ea08441608663032200f44a143c18cc20a2e2a88adb051500f622886ef030e24f41b083e10db61aa40b48a330aa22b6c01e42db8016084416080c312720ba423c8b63127905764a1800b02ba24f43e9415d85b6251c49c815d0016030c23c86690c6e182408d81b914cd0b6e1b0815d0016030c49c82db127a11e42d7893b0cd21bd42d084750c6e0f8430142db8896002c03a8a2305b60f5451684630ee505760ae838187860f045398381128505760ae89470896084429442db928e112c4e3894282bb057449e81f98d7e05961b0894282bb24ec2288489078a0f2c0ae83c1078629cc204817703f207720aec9390016030c23c8489078a0f2c4a282110892111422887f30aa21dfc23a815d0d460b6c4748943075e05920aec9390c1205721e2c3c507970ee462943c5928a22044a287bb08a2057c1e2800b0c8a022424d89450f7624e403a845112860ebc0af84890efe182410882c109e20fd464081690d3a08cc1e58be4878b) (ReplayFast.packedGroup 6 0x12e601a8c3c822f00d408b4331806a0cc2239c03517d10c9e01a8326889f00d42614323806a0c8a190c03506410c7601a831c889300d44f54447806a23420dac03503690bfe01a82fe884300d458542d5806a0b521eac03507d50a2e01a828a873700d40fc426f806a09ba1bdc035099909f601a824a847300d41244231806a08c210ec0351655085601a821c835b00d40d64191806a27e44a4418b806a30fa0afc0350f69053e01a8542816700d40d1404f9a4600d64a080350df900f61cd88ba806b31ec4a1800b007a057c4a08353127600d40c8403d816600f465b804e81672b4c0a7403d80ea2e5c5698c990da62ca46338cbf0e56237c0af874b016632cc1bd803d1285057e1088239128905466598cb10595053e03a834a828b057c4a240e7999a118a01ec9410ed21d2c01e8cf70166319c4f68bc91a2236bc5928ccd12821da40598c67007a33dc6ae8420816724e463384d902a202cc0738cb31aba062a073cc67185a002a059c93b197200f40598abf157a1a7c0a280e7029d051665b80b3157a113c0b4803d00ea021c108852d08be25042118145088e2afc26e8cb90b0e1e7c2f6888f172e2b4c32f855307aa0fbc31f8641006200ac3b8856b04fa08542ac874c8167111c49d87a9168e32dc5f5800b01662f5c0738b5b12762d1c3d48beb01662f5c36284491282108c03a80871b362b4c1ea89430e0a00dc1a98ba713a224cc189817481cf32e407340b380ea2e5c36585cf16b602ca223c93b197201d45cb8beb08e6250c01a8bd7005905466cd8075172e338467188431092054449b894312762fac2238151126e24ec6708ce31092210c500894112860d4c52f8abd0e9625140a28d9b09ba1664066839f097213f65eb877f0d8a05dc53483131a6112e603a8da315a5111e23980d7805a06dc5eb8c8b01ad054603a874b128a14b46718ce10d322504043842304220b040a88ad30062111c1eac2c1028a223c2f68553128612e41ea44d9801601d4059834b15a5062e0058145111e366c03a83e51a8e13646b88d73136a22fc0c58ad302961e7c223418b957e2b4c6cd8b47058235c46b988bf136a305431e807503161c145ad896487cb25044a1835309d226020a2c075172e188c3058bd7126e08440a283e4888f2d1c2f58b97175a164c05989a9088d137e4a18c7b0961136601e8cf7128631ec2588d3f0b66244c26c44dd8cde057226cc03d19ee0fa4262c5df16ce2c9448444b995a601bc684894106a601d45cb819107dd062e037818a83d324e40f482d1195d0a8644182a088c733d435b437786ee0c961928462896325046338c10884f079c21344ad99e2362c45083e8895301341c9446188c232da1f7c3ef1275129e4a084cb1441126e3a5890886f7344469f42cb999a103a117c02d13d9070e51082cb0e72070c1bd839b045d124e3a58d3e89232fb41f0448d8bda00b20afccb702bd1226043842301ed10864f68bc919aa2c140be8bf10842246c6d881b107d1118e66a8b6e881f103c26e874b1a3100e665c8ccd084d00b65d68af080530b0401c8393005a00a4231447988e20b6a078c2d70efe287c05e80f10bf21a4223acc6717da0c9466a8d43164a2d9c4258b6f13c911ce49d8b47068a2a7449e87a916b6173c41f8d9e88e3050c32187de87bb0f744a243b592261c041f4410b876a24da082c10b020a34e20a0c06b02810646108819088930b0403a8c7287d311241f484fe88df281c49b446980ea16220aec79f02b90f0e03a83c288cf22244a4446385822c5a027c451009e136a22fc07516211176699800a889f01d45a2444d8e5632ec66543ef968e0fba224c44911510ed600d83b4889729cc5a04449913a013c69e414982922522126c24d1291111648c89488843013c06e43e9809e15a21efcd07129108e60278238876f16344a44383896225220c5c04f03150d5e2c8894886632f644a44327889e2522191cb8712910c863838948863b2cf44a44215809e08520dac1b512910bfe4ff894885ab14044a4428b91322522137c9151291092e393894884931f944a442319136252210ec925129106b6491894883471c944a4419d9076251c1fa8a1703ee12b20c7c9451102311c455415f979233343a58bc482a3026c611414f84220d940c8894282932d1c2f58b9716b6304c41f893d12762fd438281d100bb365c55f404f80ba251462983bf1286013c051c94106a611442748c5480eb01d4005405d928624ec0d6836508a226946668941168e0d143b4874b11aa351c12484e9035a0d9401e8cf704220f0449e8b5b153a08c45fc824b12722b4c60983df1b2201745238d5d001601d41608b970696205405182e90f3e1e740b18bd7159e343c6828cb713b215f46338b61181e068c2d989cd19aa244c5928b0516ce2fb416a40a3849623542288249075e017400582c1035a0d942748d9118f230ec49c888f127a250447e87dd014624f40af86f10d4624cc355873f04da0bfc27e87d70e1d028e0ee83f50f76252c66781510c0a10241cf8031084a214c40188170fbe17740518149029d054600582c100ea23f410887dd03ba001c3dd85b5047629742c68b330cfe23740ce414f8c5a267202ec1ad06ca13a42288249075e31e449c888f127a250447e82110fba053c0a881f10dea16bc0c781f1035a0d942288b09007a))) (q (q (ReplayFast.packedGroup 6 0xcc03a808717ae2e5c5698c990da61cac5f18939111e0b0443a847105b6154c2aa848d04e105060058205058203dc15882e7028d00a6005803312720d9410282c1018621ac22583cb0051045e00580310036006418985be81e3002c1b282f1102d03a6005842302ea1892070c205004207cc500893d05c60f7a069c02d13dd02166ae8084817b32dc65c8461079e282a059cccd1aba11dc0738085964a2f842a1406f928a32dc2498bc907c5013e597804f03ad015666a853c809f08340de8158809b35744ae8d470a51004e0058013002e083422540398016251416080e8806b27bc5928cd5009900ce0198623127100ce472894709720ee449e8581001623946a38c7b12860fcc0198cb900ea164c5cb83b913fa2b4c66e872b175a26a43aa84df007201540058943006a0ee449e89390f3a062c037877709d231ec1f98033197201d42c98b9713fa2b4c66e872b175a26a43aa84df00720b0402780871282108c1a988e51a8e1e5449d81d11b22333425a8bf5017a03c44478a7713de1dd45f08d5d19aa15ec29e818d0199015667b85b3128e002c6ae894300ea164c5cb89fd15a633743958bad13521d5426f89410ed231ec1f98c6703a22fd44f689ef04e233340738cd51ae235cc4da8b25094a31d4026cb05095900ce005804f00ea021c4a1894106a600d44728947077224f40c582390ada087426c850d08ae15642748581058200cc49d89390f3a081425a87770a6a203c10b867114ee11cc0878141053e223c325804c806733dc005803500ea062c1dc893d11ca251c26c84571282250c1a984e90b020b042b685931aba2e5c4fe8991175a013c04384230ed231ec1f98c671a8e24e4569879d040a33743bb806f0a6a13044d485f3098e13443aa81411276074425a8bf500662f84138404f806a23944a383b9127a062c4a28cb70ada136408b8bad0cee08c45438075172e164c4fe878512722b4c3ce8cdd13521d5440a8b8509be16042498777127607443c08bf513de0ee449e89390f3a23944a3803509b208c40c58117150e357411c850d1a8e0f8c137888f03d1011e1178144806b24e456983b916b60dec33b804f172e27f44c88593175a24ec5a38345153a26a43aa881518ce32cc01a8cb7128a1d2c6668b6111ca351c26f849b0d76251c6ae8239127a1ea40e88bf513de335460f84ad16ce0f8448d8bed07d2177c0c7845d01c100de213800a806b002c01b8035009e099404383b9127a24ec160821300e2026c2a081f70f3a188c13e88e5128e0e6c44780470016013c0438213077224f40c582c1006a026c2a088e5128e223c1cd8037128209944bb809d057a026429a879d0c4609f42ab8b99084216c40a684e1098e14141ce8942808f31a4306866508420f5434087b7039a17ea01bc00b009e2e5c1bd8bad12760ee45a38345153a26a42c98941006a006c1328087058217bc10980710136150456981d117ea25dc04e88e5128e007c5f0842318ce19dc4fe89910eaa2054042800b009e250401a801b04ca021c160821300e2026c2a08977013a007c2bd80b304a2002c1dc893d12761b144728947009e021c109818b058229742bd8943029600dc0d3802b08461e74311827d0736223c332860d087e108459780471062015413785f301ea323c4628a1081670dec10988e5128e0ee449e825f0ab2223c290860d07a9021612d8559199a0e6c290850107aa33d40a88085006e167c3ef408587aa078c6ae804f06f6164c1dc8b9713fa26445d6893b168e0d1454e89a90eaa32c4059827d042623946a3893d0c36250c63d8cd113da0cd468b846303ae1aec48983e90bbe2d9c5928cf701a61a4201ac00b128625041a98423006a25c41dc893d009e24ec160814b11662d2c0a1808702920ee449e879d0c4602120a4cd5d13a21da4109837b0a6a19dc5cb89fd1322164c5d68b47068a2a744d48755102a319c659879d0c461ea44728d47128e2b4c0a4819b001625044a1804f06f60d4c211803512e2084c16080870a6a0f1429d8267169622cc02f890505ce0eaa0cdc99d0b7e0e1c2aa8c7b0bee12a4217856e8297002c0378488810b223c0ad815505b6052c33d87de806b3574005894309d2319c027837b0b260ee45ad8b9713fa26445d6893b168e0d1454e89a90eaa250463d89b90cee20546598769127a1b140c582c100622b4c0e88bf513da11d468b802b006e0d4c21180870f3a188c3d488e51a8e251c0428021000e0e64199817517c2260c2ec862d0626066c331893314021a045d385ff14d217cc55f8405124233dc2d98034810b13a46338c7b06f619dc0278b9713fa264440a8cb312821da41a9893b0d8a084c04281db02d21d8c53484f10dea0c4c4ee84c1165e01e42b7ccf704e100d66668034884f050c23743b58ff6002a0f3cda303ce109c4f685b308c60ed2026c00b12860d6420b8bdb03b6260c026831f02ea17c420284d1029a17ca23acd170d7900d601a8474829300d40a4456d806a020a1f1c03507c5093601a824c8ad700d4222426d806a09b44a44567806a222a0e9c03503a509c601a82708a8700d4427453d806a1f8a29bc0350e6914ae01a873a8a5300d43e54467806a119a023c035008d148601a81c48a1b00d46c04503806a360a1efc03507bd0ede01a83b68a0300d41c144d9806a1d4a1abc03506ad) (ReplayFast.packedGroup 6 0x29fc67f8a73046e345c4e5846107a62f845e48ce11aba0152027c00b18ce30b40198bd7007a01d45cb8ad319321b4c4c88be3040a0e6c49c8029111e06a465f802d02a232c45ad8d47199a2eb41e08cf70b662d1c5e18cff1a2e039c59284ad17da0c9201ec00b005224e401e839b001600cc03a82050582013c4a382b104860ad449e89390ad620c428682310516268c16a8374809f002c03a8087040a0b043b58243001600cc1608029040a0ac449c803d8c4e030c18e4029873600a462d403980160b0403a82051816030c5a08217056206fc45d842b0026165a017c00b010e0ed401740358016251410e8941006601d410282c1099600d42d285390a6611942ba80df0e7200f41584035801625042658081011225141508387171216f2014c9410016333463d8943006601d45cb820505822f5c49c8ad3111e32643698029082e10a420f842306ae33dc4a28cb70c4e110c3a582b505b20b9c65f844d0e562d845f180350962273201acb2502fa2a9402640299aba00a401a800b006601d404389450e9632dc0408b9715a632643698ccd18f6250c5eb895d128e351c5f083f316c200e40058323010e25140448939111e11242f683270a0608c4145844f0e6e268c0c2865e807326445f184b119ba034c1f14035801600a46ae80331272223c56989430ed20d9403a8b97040a0b045eb895d128e351c01c809f006a0ad41588cbf009e00b4129844905fe093c22b83371431013e005894318f600a41f98ccd0ed2319c0198bd700ea2e5c5698c990da60b041b28d5d12ba251c6a38039013e00d415a8cbf0e562f8c4dc840f040a0ac41748b5b127a24e41e089ed1a2e039c027802300420e64199861f13062f84042862d168e14f467b8c1319aa21ac2198d05080d013e005894318f600a41f98ccd0ed2319c0198bd700ea2e5c5698c990da60b041b28d5d12ba251c6a38039013e00d415a8cbf0e562f8c4dc840f13da345c07386bb040a08ec11b8939111e01bc22b815f173211245d6804f0016250c63d83f3199a1da4633803317ae01d45cb8ad319321b4c65f872b17c626e4207895d1a8e345c07386bb0b26007c5f081d1009a2d0c5f686c2809f076c027800b08a600cc10282c105620ba415a836519ee2d0442a844b127606e44e58079011e100c204825b01c2044a027c1d3164a013c256853b028901be00589430ed231ec633803317ae01d45cb8ad319321b4c16082b5197e1cac5f189b913da345c07383f3199a103c10282b105ce0b644ae8d4709821344059801f02f602745f08085087e121c67b854b066a17dc157806f07760412059c00b12861da463d8c6700662f5c03a8b9715a6326436982c1056a32fc3958be3137227b468b83f3199a103c4ae8d47128e24e444782050c3e076c02781d30a7a33dc66a8b41002627bc0df8cb7017a01e40eb404f801600cc10282c105620b9c17482b5127a277409f8b0713e629b201ac00b006601d410282c1047608dc4a18c7b07e6319c4ae8d47172e2b4c64c86d31272223c3b48ccd17ae189c06180bf017621d467b8b2f09820c4c5a385eb0e562f8c4dc840f006a351c6668c7b1286008c01083330c3e021462689cd0dda12c44f18cb7102232e201ac04f0c3e02cc00580c319ee250c63d83f3199a319c5eb8075172e2b4c64c86d3168e17ac3958be31372103c2d980bf01762cbc0c1818107de17744f680bd1a2e039c01a40b381b60cd405940db801600cc03a8205058208dc05f80bb165e313407e89430476013c0ed861f12ba351c0618cf718f60fcc666876918ce2f5c5cb8ad319321b4c2608b470bd61cac5f189b9081e16cc26884810aae296c059800b17ae01d45cb8ad319321b4c5a385eb0e562f8c10282c1047608dc4a1895d1a8e31ec00b80bd02d612c40b889cd0a8a2c940a784ad18962c141e38cd5015e27bc12a802c816736442ee404f801602fc05d8b2f02f6013c04e8d74813f002c4a18c7b07e6319c03a8b9715a632643698bd704ce16d45f08333168e17ac3958be31372027c06180bf017633dc59781d3110a08ba04fc00b18ce2f5c03a8b9715a6326436985b5168e17ac3958be31372099c10282c1056a0ac41f78241047a27b42418adb05ea345c05980e309662d0467b40398016250c63d83f318ce01d410282c10a8208741e2845f128a32e401c8be104d216d418f85f112e20f7404f800b168e01d45cb8ad319321b4c6668c7b1286164c5eb80c319ee036c0728ae9157e1eac6d183f10eaa30740f3409f91760ac2017c00b040a0b0403a84a716e500a6005894301e200c400d80191aba00cc03a8b9715a632643698939111e333463d820505822f5c4ae802f128e351c1f985bf00520504005894312ba03c408b83b702d224e40f8839f128e00bc018801d003600646ae836505820df42df84c70052251404f821d04da05ac2dd817302de115c118832f095e268c17d8335189a12840ce8a170b16252c23c4141968e131c2688945196e027c19085eb0e961cac5b08be30962126c0a08089146a0cc442a855519ee2c942a141418016250c1cf8031003a24e410282c100ea08ec0a080c30bba2cd4591859a8053002c5698943168e17ac0188365073e0df463d83f318ce25746a38947003a006c00c8939111e1da41608087063200a40a1862713e61f6a0a1c00b19ee)) (q (ReplayFast.packedGroup 6 0x2ba45758af50cea2b5456c8ac301b6037e55380d11551036649b8136806b036406f8ad5006a03a406c80e501b62b14555830b01760a6418282bf01860c0451e896b147d03a606c8937157e2b0c07280da806b2af4561803501b5039655380b91551038e10282e5056d03861af836303ad030e0618a5081bf037c56e40d981be2b7a05dc0bb151902fe49b80ed12fe03aa05ec2e90f3224f427c804903c1011e4a18351086202ca019c87313e221ba017c6e50dd60a0c14680d316360a3c05f8047005e0584144829b15f62ba457e8aa7058a03645408a9500662a9c5748a8901f100ce5518a9115422adc565803315c1011e05e8ab1008e1bea05fc04704b202fc5658ae3005e2bf2069c33901c2037c57180d3017e2b32070caf901be2b7456a8af715d6262c57440df81a62b2456382c501b7031455640d3818a02f455940c5861a031436483070606030c14240c581762a3a061ca4d0096293a05fc0bd156e0c4405d86a6817b0c3c1848a9101772a2404a8a8a8167250c1c381db007e0e4a052c04f03b600c407b402d841201ca004c94307220e544b74007800e0024016834c813f1b9c49e404b8096250a04ec68b0d1a255203ac7ff00e902661c78942811f25ec093408b928613cc1c740858c2e249c43a40798ff21fdc0ec40758ffa0762037c355069e075a02dc90311d901560498256809f04bc09881da809b10c421c8388808f00bc57d403d926a1ac201cc9030bae1cba000c00103ad00de0f285cd0fce1712019c0fb15a900be0178ae515aa00d4017828905362b940198a9315462ad4017829b02c22b940198ae715962b3455e8abf15622a841638a90806b2a9c4c38aa880672b54544897d151500be164822105360a240b08291052e2ae455d8aa715522a8c5498a9515122a0c5388a6304f2294c526810880131594004402d8ac60022014c561001100562ae8008800b067c002400182a60002009c05b0009000e00080150005003e000800f0005002e4a189410d2e250c4a08353001606f41fb400b801600cc4a1802912820d4c01a802f1a8e31ec5eb8075172e0b045ce8b5b13fa2b4c66e872b17c60fbc60e8769089a319c4f68475002633dc2d98423040a302c49c888f005a058c17382d905d2345c5a38c13127624f40c883c10bba059466680e7164a12b427483771a0a15ac1218467191a0af419b8a390c5a28240d240138016250401a84230066250c1a9802f058201d41028c0b010e00b40b182e705b2004c01c8217089601e41dd8107098e0e742718575120a11a40ba82fd013234d201ac00b006601d40148939111e0b04102802d02c60ba44a189410ed231ec5eb8b97173a27f45698cdd0e562f8c1f78c1d18ce27b468b844d08ea24f40d68215128a32dc3a589ef1b5e00d467b80c503d2333466a8c1f103e013201ac00b128625043b48c7b00662f5c03a8b9705822e744fe8ad319ba1cac5f183ef183a319c4f68d17196e27bc6d7844d08ea2c9440f81450f8612b2016c037001600d46a38c7b00662f5c03a8b97058200a45ce8b5b13fa2b4c66e872b17c60fbc60e894312821da42268c6713da11d41a983190aea00e467b85b303de345c5a38c13127624e449e8191078213a42298335185231e466680e7164a12b41bb8d0508ce0934016862d07322f7201bc0351a8e24ec4a1894106a613a42298335185231e46ae8c4d001631ec0198bd700ea2e5c1608b9d13fa2b4c66e872b17c60fbc60e894312821da42268c6713da11d468b8cb713de36bc35d8945127233341f1874b19aa35cc22e8c1f117e00b4248852a806b002c00b8011128600a44a0835303220814160807509960f0c01784a70e7200d41cf8b72805b002c019807515a60b045ce8b5b168e304c49e8b9707822f5c6828bff04e62afa014c00b005a251411c8029006601d410282c1007a030c06282b10c8e0b9c3a4887b084a25041ac8047128200dc6a38d92806f002c0168945043a00dc019803d0fa601d4569820501860d2c5eb8b9719321b4c53e88b707de276465b8029018a1d246338d110926250411c887b10fe0b0415882e705d224f43238d5d128610ac4f783e303d22a9413784d11066057a023c94709960804045876b00f6112c18d8046806f002c0168945006600f43e9807515a60814061834b17ae2e5c64c86d314fa22dc1f789d9196e00a4062874918ce3444249894106b208e443d8881084a0b0415882e9127a24e42058037001625041ac82050582030c15882e70c8e01d4265820101161dac03d844b014a011a01bc9471a8e35744f7810b07c635c46b989dd094a128c2d780371339011e0e18942807b00f40058939005a251411c8029040a223c0d4403d9272223c5698cbf001600b44a28033127200a46338c2d17ae01d45cb8ad319321b4c3958be3196632dc26f8493047221bc31081b519ee126c592803d0842159a01ec00b005a25140198bd700ea2e5c5698c990da61cac5f18cb709be126c6338941185a32cc2498cf7164a207c4a1876918f600b44a2803300ea2e5c5eb8d5d0ace14dc2238046805b250c4a0800b0ed20e6c666803d175a00cc03a80870052164c5cb820505822f5c6338c2d06a624e4569802f111e32646a381a90da632fc4c8802d17c632c40a8804f01862d04009803903a206fc1ce8575098e2d0c1d1831901d2) (ReplayFast.packedGroup 6 0x6400d801d008d06ce53980e28117188c04540858a3a02120ccc33309150216042841881171e6c1294085928e31044a08b3112920a2c02488810fca0214175808b03320e7c1cc894911fa06ec0c183350b6a0a3c44c82910426141c13081e3012602440eb81b308ae0562148c9490f62081459c428f92921ebc3da821316710a360898a5c851724dc4c4845508a60b040d68964850f082c2a48286851302c42188032850f09a412e427b882e10740da411387320e7c13d8112850b2ea41fa428397522d340ee415982b21b3213fca390bee0dfa02dc9490e2a249c02d405585e60152020c041013100ee16f803a810b02c42188084839b252438a81cc84f709fc13d81da847b114411e427d87b20f3428b421583a21ad20f0c0b503c104be097821483c306dc17581e084f3034c0e88b788447169c0f889d6836b02dc0da4073844601ca132c52504c90276575809d15d109d62e9883b104109ce4e2851684e30d440da426f818a224a136c0930fc109962918160847b151c11e425b804e075a056c629150e1b3c0564259807e01a212bcb9704ab04245fe4113822609d451c419d8042055604885b6824b055409281de801f0044007819c806b00d45c7418789a2061a001c011000505c60988170843308645fd407f80f601ca032c2d700c900b603f802c811b032403bc08d00ed094e385877684a3184430a81d8820f2a6c6a88d691aca35f46bc88251046041a09ecaeb027a2ba2127c2dd13b60ada03bc0770fc109360b081288487026c05240e3816a0b0407142419216241c4aa423d8a46146a11cc09103b508de17280cf0555041e288877d020d00ee1318260804f009c01d41078a1615cc4f040df94de037c08340bb94de037c53c80ba8213037c5378108820b037c08240c581be03120a9ca6f02a500be537802f172500ee01d87d4818329bc3a180df18f603020e4c94911fe0722045c08b128508c64a287d911022002117c2e5035a0ac20d2c82b13ea20a20ccc94309e60d4c1c540d381be034c0d24113870e09dc51c40d381a6031452f8ad4818329e408940ad8d5a1a0a02dc9490fca016a040c425082e108c43887e5128901464a0893b128602ac06083bd0fea2e0449e8081126e2514440816d11fa18140cc80511286143c2848513015202ac05685e9161213a426b82bb0d4605a40ef8a6705ae01941c380088443059c534421d8de61bdc21e405192861a5c1de89450fea02b4287851307a20144040c0ab12862c24056850f015213a42f482c11286002405a8399070e0dbc1b6804f010203da10bc93b0dea167453440af810202ba0d4c091035108560488128841b09940bd816e8403250c27c8049071507f6174879908f507a649b82c1031b24dc0978b06822f10a40c64035822e2da401a8b7c832b06540ee41e7819e03c20d0c2ad130a0aca074c0e9034219320f0c2c104220ada08bc03516fd000e001811682c715440b141d3842606e43b682aa83a303b449441cf8f7220820e6c9030f61072638a87ae822f045c50541c385ca0eaa0dac431081506b606380cb03ad04b62da816e825304a44b7812c8353008400c82e50b6d069e3cd8776815f008400f80190b6a02ba09ccaeb15d204e20c5ccd912ad055e49e81b7031502e605c86191552031456a8a5f016a2af406940b9926e2afc05c8aa902ad069649b8abf02ad02be02780ae830f28e40c3419d837e00341ad802b03390366099813501b2013a0cfc0cb0fa906760eb85dd0fa9066e363859f075906463f2888110e1063620f8952831713cc0f04187898e17dc0b0841f085a11020bac71f123223da045c049011503ae05880ea82e300fc047416f84be25ec12d41278f061dfc3ef8031126d048e17981e080bf049c02f812282c725242ac87f10f610586099813512a5057e49d84cb128e1a9446386d682af034c09b410b884a02c41ff887881db1a4c07640bb8d26270405d810b1909030e34980c2806b1a4c01a41098d2602ec084411381761a4c4e081131955041634980bb0209034e34980bb01a5031634980bb0189054e01788ce82a3183c30981d8829f155c273843505ee1b8a0a6ca390882254a0a5c9190bca20aa0a4c2e5016a0ac2083c0bb0d2604142ca81071481051e440861510e103ae4a1826704ca02cc51b402f8d262d1c0a3802e817724ec05d85a301d5051e06180348287073c0e4882e826f2bac09b8ae881e306dc175855a818b031412c80f082831a8401cc789007102be04880ae827f075c2fc8156825701ec3ed411788b611640eb4107820e2e2a089c88710c2042e34a81fd06ce21744288109909a1e9c2d481078686041619d80d3050d0096007800d03c60114037802481fb233446540fb919a1aca07cc43b07f9031606288b081e3031419540d3818a0ca2017c02f1705031645780c5155d00d601a8b6a805f00d40178b6c8187030c5a8403581e21b641a48341006a034c58c40f181862d52076c0c316a502ee51f80ba81d728f405d40c3867a0d1c01a833e81770c2c05d8299060a0afc18080c2816310e44a14001897613040df8000805b0794049802c80e70794058809300e500de3148713006d023e047812a81d3193c49b40e5903a2512034c1f100d100f60c3803c81b70e344a140d9892e12744a94035865a00d45798aeb15d2036401a8af304b2)))) (q (q (ReplayFast.packedGroup 6 0x37e5cb8b4701be337a083c577020d0c765cb8ad506390c7e5cb8bef1b290c760628af085230b6c026836505210c6e5d6859304722fd208ac035018d004e01f80130131044616b8c4f045e0454088829a86331b140dc855a86230b0c51c424584aa2fb211ccb5b048a24f2010c2e5040a007c01081a9132a08e20cac195126d091649d8b470f52091215ac95f05690c3e16e82b0861b04f412a42cf827a0bc406641639aba2a9418641239aba333461589cd164a207c6608cd502462c146a38bf1092a058a091cccd1aba335466d8b2516ce246c4ad812282c7244c0b141719292249c16740b7816e05c2186c9131ab5048e6a0812282c735046be81239152209469e40c782c61d02017c02f0e810036063800c81c71fc407140df81be034c09143058fe2249c13d42cf9292246416742fd899e12f2047c54f011d0be60178ca085e32bac3448ae885c70cdc06d42d585c60aa415b419d803206720e7c7eb11fa073a15ac7dd11ed0a8e5cb8ce4841f15342a38952827704ec2fb4077818e083c03b4239847227a213fc7a904de2f4a10dcb5b043505c62188170825b0ccc23f847d0259034e0698b791676267c0d34279968e03120abc93d05d6055a0d2c3f50349080e0ba899083bb080c422884103b909160d38bd2818b03145bc8b3b133e09ba10dc0bd16ca2cec54e8b4904dd085649d8b470f5209e20a9c15314e907460b18175194d06f615a8ba2836b0ad45d2402f856a00ba01ac035174505d601a8ba482c700d401740df81be24aa0a1c0df1259048e06f8ba081a7034c0e840ed81a603b2062c0c503a1039613f8940801b003410d40e3848a2522065c6c50f261de43bb40c986a206d2016c0c90059009e065835b037e009a05ec0c501d9022e56a8207157d01ce0a48b47018600d417c8149168e030c01a802f024605245a380c3006a250c007893b011608440a181e1127a2a741788ba511be0a040718ba1037a2eec12780d3157e02f403d807d00e625143fa8881128a175c1a9893b0ef611442a884e912ba0f44405894705fa311420d40bd9276078449e875b111e17b456886c50f3608443bd870b05aa06cc17a899703de251444085d70d3e0c140ec869b0d5a181c07280bc8287022c5a380c3006a2b54062821505e22e9446f8281174207845dd4123972e2e8c3a088df0e56085406280d302c62b5455f82a3024600d45cb8ba302861caa091c949124e05d4091893a85f32eb417c859311be2f3c5dc8ba3174a2e5c10a81431276252438a8927018a2b540b18943153a274c185c04912c5050e0f08a9d127503960a1883701c902f6385846d18321d342ac83d0811705244a4892712761dec3858137168e030c01a89430246022c56a80c5042a0bc45d288df05022e845dd80df05ca060c0db8abf02ae02f430b85d08247250c0a486c50372048a17ccbad005e234a178c02f192d003e022800e805b0eec016412f80a22c9a047c2f9086e0bc2029c0b505ca04ba009c01300a6023a184c087013506d620b81b4860f10dc27b86e2824724f402484f902450c161b2818902ce25040af8b088607031c0164157927a01240ab426d85ca13a421b8c948437086c13642cf92921f740e642a3927608540698abd01861dfc05a80f115390a5e14b8602848b1f643fa89450a5a14620cac8810329070649d859f14d1069e0698892824724f40c1812282c703140698ad50173182c55f40ab8f3225d2054c8ff02c501663cb89490546252422882cf11ca351c431879700b229cc05480ab12920ad4017893b0f5206dc5ad8b4701862d945bc8ba50e821f3c05c8bbb17420a045eb8be3102a25142288cf70e9633340e08cb71b0a35746d9894318f613a46148303175a154450c82451782069c6338a7b190e23844d986f5074232445f38c6f177e1b0435282bb126e02d2181cc7b0186123a0d3c943034d0c062d7866a85ff249c0c842f58fb20bfc4a242a992820bd415442df98f62c7c64388e1145615e45bd8cd911f616cc4898cef164a2a6c6b48d7d104a14444548bd1104635e46b28d51160633ac16f8cd485ff1fc43fa89988403250c19a820085fb0214623893c848f091c60442fb866a002217ac0cb018e2cba020c943070e13e40208c6485e313ec37142e788a606b216fcc6f05910b6e43989f510e10b6635286e085ab176c63f42c991ae3302163c1690575036606c8499093e0582162c0210046250c1a983870666069e274800881c3038425b41758e3e069a03cc07902e9010e4a487e500850afe49b846a817f0dcc05f4273929209cc28c419587ce03a40ca41ed85e601240f6427b8aa209ea03ac0751291037e06f893a856b00d4159c0c3168d09ae135875e855f251441e83fa84ff0d4c13f427b855e2522127c35104f508f615c824e800b05ec0b780050909056e11e8948824b056c092420989ea232203ec3bf00f901fe104807e842b085449d4155841a094c0aa8046855f15640b189fb0f810ab631c8a6880cf019c05242a18bde075a06dc94309f2012406d820080fb01f4039429b928613a419a838a853324dc018813101dd0a5e0748a0085230834059428f92860834145c1db070e0ccc00441998332076a06dc9b701b5098620981b484bf075c2fc818104bd052616082050291042606980ed16ca2de44498b950d822e5c08484c884a7) (q (ReplayFast.packedGroup 6 0x7dc5a68a69099e0ebc5898453165e024c0e1822904ce003420085be804f250434b89410ed22f5c55e80ed06a62d1c069817509d2196c5cb872b17c6054c49d804d0f522e7c014808900822d6c0d382a313b231ec60e8c2115aa009c67b895d1a8e36143a58d5d199a23c42d98ccd01da034c0ba872b17c6054c4ec8c7b183a30846a38bb3193a0a540248d711ae604e409e86ec8113009c67b8941129200041a9893b009a1ea45eb8abd01da2d1c069817509d2196c5cb872b17c6054c5cf8937005225746a38d8509a6249449188810fba1d2c48c87691aba17b4447860b0f3e17d434f8c7b170a319c4dc8c2100822d6c0d382a3176602243cf89370c1624ec4408369105a323440681c7160226ac32c8a090bf9022664e8cb7198235ac1688301148d009e4a0894906a624ec02687a917ae2af40768b4701a605d4274865b172e1cac5f18153173e24dc014895d1a8e361447e87dd004e0004436885f10d225044a483531276013408684e91b22257449b802909a62494491888111fa1f7448c85ed0f3e16e42fa81d912be07bc3dc87c50f7e1e443d985fb0426280419b86670b7a10c41c5804b023e19ac0e98c4f0559009e56a81e716b6069c15189d9004e32dc302857918f60b146158ccd0a5e095c09c8687008f07dc023404d928224f4020404998ce2ecc63d80ed01a605d43958be31a8e320c631863d048900a64a0869719722f5c6ae8941157a03b449b802919ee36144ae835309d2351c49d8b4701a605d40638041127a2d6c3d481a717aa0a045f188150cb62e5c15189d90af233343398c7b18561944024894905ca13a44a08353040a0aac0dc8ccd12321fc4020893d127636444ae8d471b0a357449b8c8d02220cdc5338009073e0334187404995aa0c3412b8139059e2f846ac404186a6262422980f0805325144a0802786a2104406783228003250c49b83250002161c56a888119ee2f5c4a489410ed236144ae835309d2251c6a3802905ca0b140138899113609445868191009a24ec020893711020c440b3898e8083081407581c3012a024414880b30ab207dc00d8be10091009e49b83250002161c4a082c518f600a4136830b05ca2eb44a4895d128e23f46a384e906a636143b48ad5110233dc3ee874b17ae2af407685e71732084c49d8b47042a1ea410181d117c623ac0208325128225744a3894911fa1f742f3821300522e64000802680832e5c18e820d033a0cac60e80b3052204f4610842d01a2041466682b11a0a23c415c82c318e2289c2d98163176e062a013c93712820b1417284e906a62204106819d06560a441c38027007e03442cd82b1033e08ac049825e80530c944a4894112ba251c47e8d4709d20d4c6c28769126e00042c38ad5110233dc3ee8bd71232360c60d89eb09a61c8422b889909860944260814702ce0624586804d062624ec3ab80291266010439e804998f62af40768b97022a319c58a88eb006a2d1c069872b17c626e4610874b1aba250449b8ccd11e216cc489891f070a22744128d7d16ce2c944e68c9d1766096c06f81a705e22d6c17181a4808324ec49b8d711ae6291445f8787052d00a61a9893d02ae0bac020820102f205fc024400192860c944a480011b362af40768b97006a1f743a58bd71aba250449b83511b0a2574274893b168e351c6c880d3173e1cac0a98be309da24f45ad87a9034e0a8c067843113b2220406a80cf12820d4449b8431110224f42748d91127625246cd88fd0fba360c4f582130e46115c63e84c305da0ebc0f1859f098e13442cb89330c0a04940ef8a0114ce0aec16b8c4f02d2228c16e82ef120216f441e8089047608cc08980290726254c20a810308810356682820505ca31c406a8319189e3224679859714ce32dc4558d0d18ce2e446608320800325040b6894312920c943ee82e5126e220448185d7065a24ec3c486a5040a08dc00081b90afe0e9409287b914020704188432d928213ac49e432592820c946c9430b927a0c2a192c941065e333465c8c7b12861da45cb8abd01da00d45eb832706a608540a988eb0af21cac5f18b9f12761ea45a384e91b0a08141728d47128e0c9467b8d5d18ce26e46078a6519822ecc672832c865f24ec19387a9064a33dc65c8c7b1282250c3b48bd7157a03b44a487f1128e306c10a81d111d615e4633820317c626e46078b4709d20d4c6c282e51aba08141948cc11766343c196c1a716b606dc155432b83520a3a194cd47128e370a188c9490fe2253447f87890d4a2dd4635820506222682193c93d0306250c0ab4049835a0122192c0cf128a2504208835912860c8e218827109d21e541dd8d9114e6075c4e18045004a0dbc1c94001928224ec49b878906b2033c20882710f2a0eec000425d92761a9463c8c291492295a000c4e91b2200020cfc20504ba08ac1584001800229cc0eb8313008a067c58984f085b31bd42d082d881e306dc39880f0864333346b643118b920b9e04a83da8557364415582e7096d0c3e4ee8d58861b2b5462f830c8483251438e8240820f253c489810684830904400428b96420c3a078c1ad01e1096e55e80df02722e5c55e8b4701a62e7c49d8ce517562e5c55e8b4701a62e7c49d893701be344a020c0190036010206dc2b9062101be037825a80bf0a2c4a140499286012406d805f0d99) (ReplayFast.packedGroup 6 0x1f7447e860504460bb41898d4706a631e46c2874b199a32dc6ae8b97063e205401c89450e96333465b8abd01da250c0008941005a2d1c0698175127613a422884bf036e24f43d48b5b034e2f5414080c7063e20545c2857911e21f7449b895d128e23f430282ed0626351c1a98c791b0a31ec6ae8431002a251447e87dd126e22040fd401597ae34bc10880cf054622041388c2b024a0db41b889cd14020e4c5d9835d0d760aec6608c550d4633540468015183e072c5f68106807333dc4408d99024a280415d86a31736299c3c3878f046a319c16f400d801a19f2016c94312820d4c274800108a2251449b802d11021f644ae82ed097e31e44a3893b062606dc4868789014224f2016c94312820d4c274800108a236144a2874b199a31ec65b8abd01da2e5c6cd8035022a00e46cd894312820d4c274800108a2251449b802d010a0bb463c893d062600ec3ec8944807734bc1088881115a07ea01cccf705da12fc63c893b168e0c4c0698b9f0e5606dc49e8b5b0f52069c18f8815170a15e44788039128a1f6449b88811b3600040fd82110a82146c2a8403997ae0a8c5d98122802b2d6c49d87a9168e366c5cb8abd126e00541788a6704aa313c08f8ad4802b366c49b8014805b08440ad80cf08a213a41768d2f098e157c138854d081a0a2c20a40259b360004012821f05ca15444a2893708a224ec38d8061005a0094000845100c2251410f871b128224ec2a881a9041a366c49b88fd128618141a984e9075e364463c8881024a280415d86a3173607c453381db05ae0ccc1178051062e0c52016c0590a36313c18c854114ce250c4408b9b075e2d32012c943128a021449d893d126e251444087d9000215444a0895d08a2251c62383af02ee2e6c105854111fa146a00ac9450fe61c6c5cd4001800225244938327007a32e449b8001005a25044a485710072366c61e8593157a03b45cb803513222eb43f88cf7022a250c63d84e912762d1c10a8b9f176a331440a8b850af201a401e8cb900722af40768b97006a366c000802d187a264408a8215173e331440a8b850af22eb45da893b0d8a24dc3bf894309d225043b482c518f625144a4857119ee084c63389b9181e012411c818305e60aa41368021036e07b437c8a6903822c4c283802503de013404981c3095600ec0598387085a26c42fb801500a9013649d8b2f009a04fa034c27b040e2b540108205051e04f40a18bf518560122026c2fd058d01264a18cb91b0a164c6ae8bf5176633044ae8328807b24dc000802d0c2e25044a48d9b187a1fc44408943058a01240268937129200b400089430072366c61e893b010a185c0c8877f0d8a1d5c623889b11322c34446888111fa236c28381c102ce061437b86f10de60874074819511720774135876101f603f401e82090ece027a026c27b004208141484049928224dc4a487f11286185c4408d9b11fa30f43d78b99042606a4148402d805a25140008049127a02144a14049805a25246cd894511fa00043ee81bb126e18144a083591286094c16284e90092013449b8949113622640a8893b0d8a1dfc28381c10b3e1bc40ca404d8f621564172820502a901264a4894511fa25043d78b99008b084c195402d92860004024802d029e10c427489410f2a0d64154820505ca008453982b7009a01a42a580db008901a610284e906562502022c7c7072604b4022815903ad013653984e906b2364403740499b3600040534041812204a403583aa807325240008941126e15c438a8c7f134a24f42c0816d0c2e252438a8927127625e417484ef0d4a0c440ea402986ca0d6429f40278e221d3c0a040018002250a006c78905b100064a08697004e00845eb8abd01da25044a4800106a62d1c069820317c624ec18587a905ca13a410282ab036e2d6c0d38d0f00722e5c6828c71191207444ec8cf3001a24dc014874b124a248c67b859312ba351c6c28bad0ed2357466688f10b66010449b888119ee182c6db85f50aaa0a52020cad5008233e4036809d01762f7c5c68c670182318a020cccd19ee351c60240218032008201cc937005222044a488fd0002249449182e509d225041a98205055606e418587f11276175c35287890c0e00e45eb8027157a03b44a0894900020d4c5a380d304062f8c49d830b0f520b942748205055606dc5ad81a71a1e24dc6338c6f191207444ec8cf303720034014888111fa24944918cf704da1fc44ae8d471b0a1da46ae8041126e24ec3c486a50c0e25041a98d711ae633e452389dd094209d401f839f114a0aec27886f90a4e2c4c03481ff027626c2020c8d7052900e63028b9b024a15fc1188a01169a1ee441a81c111862dd41208759007100a64a08ccd17ae009c55e80ed06a62d1c069820317c6074449d830b0f520b942748205055606dc5ad81a71a1e27640068cf712ba351c6c28d5d008225044a28ccd17ae009c55e80ed06a62d1c069820317c6074449d830b0f520b942748205055606dc5ad81a71a1e276465c8579001a36fc47a8cf7037236146ae8c6718de00a44e6895919aa0b22020cb971a0a19ca014c93712761e243528607128203342cc839f169a1b7c2678d30801b009c4a0894906a624ec18582e509d2081415581bf03721fc46c88937019e10c41588c4f0b2e299c4a288fd110218145cd81251402))) (q (q (ReplayFast.packedGroup 6 0x9bc41f893d12762fd4084804100b9000e001894518a60efc4a180510145001e01680008007250c49d800306ca11444d2800d12822354274800306ca08442288c3b1b222c2408784d1000e000c1b284e9001a0bec001836509d236442288c791876002449e8025075e1f740d68012800f24dc160802d016a063400384e900060d9417d400798aa01ec07a8133026a083c0138007016a148c284805915fd001e04d851f04322c44027839702d60ccc0b9800701f20abc22882ed030e00ce2a682ef060d009e1b880be802708441728ccf189e01b4141400d801224f44a088d508a200941d784e900060d9410887dd001a25041ce893d09d2000c1b28b0906d60dbc1b6812f000236440d6845118aa084402682c1005a028403d87ed013603dc15882ef04c900361c38021021a30ec63c8d9116120dac1b7836d025e31540d681e500ee27542848397002601b450086ab0576299c0b4806480132504001836516121344228810f09d220ec0f987dd0aa209b4000800d02960cdc01b8008801b02d417281f306ca084402683870012003404982fb18a900360e1800d01d60eca004c365066e0022012c4e9000608fa006c2870499000e4a089430d2e00041608211014e02d41a984e90fba00343a58d5d1276029c56a8d3b04362d6c0128001005a2e5c3958027006a2054160893d042202d40b28b470ed20d4c274813700b633dc03e81fd012a000c49382ff0e3e1ddc0658033051202044ae8c67157e06343c08a4518f62e1402a8d470212260c60e89ed18e6345c02b8cb7199a273401e4003812a34ec49e893b021a000405a8451075e23f4160821102ca0d4c27483a7005a016c3ee81a108f6000c177888109a621dc058895d0092066c2cf804b0b5a24cc04c8b9b02263022024c3530582257c0ec8a5703de1ee43d98a73066e002403d828c801b01340108149124e003404e8048801b0a24006404986a613a4162805f009202ca04acd3b127a24ec086891908a20ebc00082c1042202d40b280950006220412886350c6618dc4998285039d000e05a847b05de0b0410881a109d20e9c0168451031a000c539807b01ea04c406c80ff0cba1424287809b0331000e1778353074e02d4160821108a201440018cfd05da043c1b8837302c203ba04ac9270ede18a43158094801b00344c140a780b614fc0cb814881430b042608d9118aa0dbc2ee812a813f1544318409d8c2e052204bc93b127a1ea45a380c3153a2d6c01786cb15aa02e40d3409591fa0ad2046c2130e3e0832044ccd30bf102164a08353102d01f649d87a9127a01e6000806f858201a2036c94511fa1812034c20500d101ae068811a80d306dc16a8a5480c315040fd405b800225041c080c9128501362a8820c80872504633876900e623aa017c0c5127a2d6c3d4802e806b2e5c05e803504361cac5ad893d12762d1c3d4826f0d7101065ad804d127900f65e48b250d7633545b38d45160a177c4f284e51af20a7201bc097070d00b6016894306c213a46c88043005a250c1b084e91b222394020802d12860d842748d910fe200f44a3853108ae0a9c0df8037128a00f40b8814880872524020cc3b049e250201ec03d08a200b44a184e91a5e250401680c8807b250c46a89471282250c0168431127625241b0803d0fba240c27481490e2a07ac49e892718fe1d6c1828be9016e014c4c182a5000900f64a18149128a00b41b084e91b22252438a803718fe06fc153403787460982016c03d03d624f40a4893b0ef61b1438a8927128200dc228894312ba0d4c274858f005a251c614829f11fe26ec02080ab00c20434315889900f101064a0803d03d624f40a4875b0df200ec274835308a202d40208551000a017a01bc03d03d624f40a4893b0eb602d43bd86c50e2a249c4a080690fca016c0e689610ab2250c4ae835309d2251c26084ef0d4a226c18984d102be018454389bb191e1be402982e504da00ec01b843f1492059c06c808112e500de481877b0e2a249c3528043006e173410282e680d300f40f5893d029224ec3ad80b50ef61b1438a892712822514211806b06ca250c4ae84e9128e021c27780530fe20b9413680a912c2130418984d102be26ec0b386f9062200ec03482be80d725044a28423007a07ac49e814912761d6c3bd86c50e2a249c4a1895d06a613a44a3808709de1a9402987f1015209b44b081c90982226c18984d102be2a1c4dd8c8f05b61be4324803b01e601a606c843e80c31dec38a8927015a02aa02cc135026603fc0b0820f060d015605a82c1053100f601e8890802f252403e85db043e06cc00b8996809b24ec5a3827e8093042c14c403d927625143ec814912860aa44a083531b361a943bd81eb127a1b144868949043e11442a883af0b1e146c0d782d30326323c14983f5045a0aa4381403b826200c41cf825880730b14059402f84de1b2a016c227044a0a940704027836a00ba012c2790369004e12e8946801b004c4a1400180022504006845112862b3c1a984e918aa00561df8302801b00044a08937128a00944a1845109d20d4c01687dd12ba0bb425f8c79128e24ec18981b711fa24f430280150e221e2435280270019005655e80ed128600044a0802d168e034c0ba893b128a13a422884bf036e24f43d48b5b034e2f5414080c7058a24dc012895d128e) (ReplayFast.packedGroup 6 0x24f43d48017026e2b540018c6719620be440a89d918f627b44a089430ed211d468b8009004e084c4728d47128e006c0438423002200044a0894313de32e400a803f05820aa417280530ab20b1432580a4802336bc35d8001001a01e449e893b0f52005c09b801d0b262b540018c6718f627b45cb81bd13222eb45a380c3153a26a43aa8cb11282250c3b48d171b5e004c47289471a8e0be440a89d908ea006c00c8009005e00440168d5d199a33540148541006a2e64015401b996e27bc6ae8daf0d76008a004c943000225043b4800d003a164c03c8b97037a26445d6893b168e030c54e89a90eaa24f43d48017026e2b540018c67196231ec4f68d1701ce0004012800d003a164c03c8b97037a26445d6893b168e030c54e89a90eaa24f43d48017026e2b540018c6719620be440a89d912821da463d89ed08ea0d4c31586c511ca351c4a380130d76357401180870846002405b8051007604c443786f9024e0882004c00100f224f44728017001a24ec3d48137003a164c56a800312821da45cb81bd13222eb45a380c3153a26a43aa8c67196231ec4f68d1705f220544ec8475199a351c35d8d5d128e008c00d80150846021c162802503c600ac019854b0aae0024000800d042616d415e89410846021c1a983d9079e0f5c2ba8a0b00fe02bc0b081d703b6007c2f78cf7059a10c40a6401b9a8e1aec4a0893b0d8a00344a38cb913de335401480350036000404381e319c2187c06683c7042e01fc62582d70541006e00d8763042d00d60008941084607c4042801b07a63382015c4e912820d4c00e8044805300044a08423010e0b14004401b8002351c4a38c1f16ce017448d8b05006a33dc2ef80b713b9005e47289470036251400a8d5d00f2007417c800d172e06f44c88593175a24ec5a380c3153a26a43aa881518ce32cc65b874b199a2d8400b8941127a351c00984df09361aec162802300962afc0108c471102161c0238b9a804725044a1876918f625143a58ccd196e319c4f789ed19aa307c02e8b67028a246c67b803504a6177c0108be0803700040068941007a006c0118087058217bc109807100020b0400e8213009e00ac17289e90126047408c80290536075a027c00105520b94244810113d100f6000894108460b044a18353007a25c402780010552122201ec0011286003400e894104260b0401880011282108c0438535058a076c2da8063015e024415e83ab07da0f4c17082f701c9007e6ae801b003e00f45f0891300ae027a026c001084613441bc400f8002003a004c00105820aa410283c50485000e0018008807b000c01e40498006020a020c003088900a60018028807f000c0e2403780063602019c003070500be0018b0a805b000c03a402780060faa012c00303f1007600184cc8033000c12540178006092200ac0031655004e0018c3e8023000c0d1400d9a46000e4a086fd1a76000400689431276004c4a08c67000632c40398cb30ed235743a5805b19ee31ec4f68ccd0596345c4e68b25006e32dc10880108027001c5cb81bd168e030c54e872b00c200645d640119282108c003852d128613a42288353004e00b42608025003a15341e48085030e0b3402a8c0904ee017a001c93b00060004006c9450021000e3d4800d000e004c3ec800d15aa000401789430005004e49b8abf03c22d6c0208b468007000c00b400d98ce00cc0098015007e32cc6ae800c807f319c4a080730001005665b80028027366c0038b9719c2338c4218849002624dc55e89431276085401f8013126e24ec6708ce31092210c500894112860d4c55e874b128a00546cd84dd0b3203341cf84fd042a2d1c4a0835307f2338c670869903ea1d2c4a28007172e1b2c0d38b5b036e01a4279808f05720ec425d403f8096035a009c0070e9625146718ce10d3225042118211002500ce00380330b262eb40008b9700de06f43c28061127500ce0008019800e2e5c0378b5b037a0b04026807d12762d1c0618a9d029200443958049034e2afc4a18017928a220449d86c50416366c2288551075e0062006c001002a25041f28d47002e250c1a980331b3626d46b88d73117e17f422882f5058202d401f8d711b3635cc25284a3009e2504018800d091204840c7847a807f2f844ee815d004100ce160894309d235cc6b884a10caa12942518941016a013c0f48033001e03d42378be1070e045c03d803f0b3629cc11e4015800e2e5c311860b17ae24dc108806b012d004600a8010802f016c67b894318f612c469f85b31226016c67b8035098900460d98011002d01860038593172e1d544d48a9d056501766788d8b114200d2017c007172e2f5c0f0802e80b30ea401f842d0725015e5b3849b164900be017893a80ab14b4184405181620032026c20b0fb2038c1238944806f27b45e48cd5160a05f45f88037123636c40d88034809724ec5a380c3153a24f43d48b5b034e20fc18d404195aa04dc084401980c2006201ac041006a13fa006c01b0019000e228800309b501265cb86b8805f2d1c0174041915222740018d3c801300244a4403d811a252201bc00301b9005e0018016806b000c2b4402980522522016c00304e5009e0018514804b000c0ad401d800609f200cc0030a35004e043852d0582211c05a8066801b006400e80b280132d1c0628b9716b6)) (q (ReplayFast.packedGroup 3 0x140008941058a250c007800711ca251c0048013004a00dc2ac800d06a6000c211826304d2099c2da8039070e00c402c8437009a2412002c01108a60b0400240118bf205bc0c081d70126070a006c17b01120832003c00911ca251c0098041004a00da002c001040a0aa401080050149000e00188e5128e25140248593175a32dc03c8b5b0936137c0038b97037a26443aa89a900fa24c41594003800223946a389450e9632dc6668c7b1286010c5b086bb000e04dc4a38d5d0092008c5cb8079127a24ec3d485930012004c025808b00050026000800d003a164c03c8b97037a26445d6893b168e030c54e89a90eaa) (ReplayFast.packedGroup 1 0x725042b884d50356270a000c0010292000400180871282108c4a1800911ca251c009800f000e009401b8559058a))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 5, ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1] = [0x440088050000000000000000000040008800040000008a0100040000000, 0x440088050000000000000000000040008800040000008a0100080000000, 0x40000005000000000000000000004000880000000000800200000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x440088050000000000000000000040008800040000008a0100040000000, 0x440088050000000000000000000040008800040000008a0100080000000, 0x40000005000000000000000000004000880000000000800200000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact hg 5
  · exact hg 0
  · exact hg 1
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode0 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440088050000000000000000000040008800040000008a0100040000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x440088050000000000000000000040008800040000008a0100040000000 (by simp)
  refine peel_all [30, 44, 53, 55, 59, 86, 103, 107, 122, 204, 206, 215, 219, 230, 234] 0x440088050000000000000000000040008800040000008a0100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440088050000000000000000000040008800040000008a0100080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x440088050000000000000000000040008800040000008a0100080000000 (by simp)
  refine peel_all [31, 44, 53, 55, 59, 86, 103, 107, 122, 204, 206, 215, 219, 230, 234] 0x440088050000000000000000000040008800040000008a0100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40000005000000000000000000004000880000000000800200000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40000005000000000000000000004000880000000000800200000000000 (by simp)
  refine peel_all [45, 59, 103, 107, 122, 204, 206, 234] 0x40000005000000000000000000004000880000000000800200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

private theorem collectiveNode3 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1
  · exact collectiveNode1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode0 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1
  · exact collectiveNode2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode3 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
