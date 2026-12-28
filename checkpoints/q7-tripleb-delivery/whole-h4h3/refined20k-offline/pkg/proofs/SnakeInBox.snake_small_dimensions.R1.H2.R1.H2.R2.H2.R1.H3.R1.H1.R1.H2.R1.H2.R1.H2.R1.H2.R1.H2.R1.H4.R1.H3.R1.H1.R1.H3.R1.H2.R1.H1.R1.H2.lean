import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e2344668c9)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x640a813024043084)) (.fork (leaf 0x1a625449883) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc758723e)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x114621440))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822844f891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf61cc3583b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe2dbe37a)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xca18c22825) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21dc39857) (leaf 0x1418d2))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd65a5348)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xb6d66234)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13a2444688b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12b826)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b635c698c3)) (.fork (leaf 0xd619c31843) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10d197) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239c54869)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xced96242)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x116a2b)) (.fork (leaf 0x1d21c434865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1da3ac728e3)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14622c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe7dc838e)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x134838))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e27c4781f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021e43b869) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xbfd782ee)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7)) (.fork (leaf 0x10d18f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf75e725a)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1c619c32863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1322240c809)) (.fork (leaf 0x16a2744c895) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239c72869)) (.fork (leaf 0xf61cc31833) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xcad8e240)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21a433849) (leaf 0x11762726c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1ea3946a8c5)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021f43d85d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe5dc4250)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c64859)) (.fork (leaf 0xea1b432825) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x20230440841)) (.fork (leaf 0x1be2844f88f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xee1cc2b837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12589a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1b43582d) (leaf 0x126645274))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbbd702de)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2744680d) (leaf 0x14a864))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12c8a8)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1aa34c4a855)) (.fork (leaf 0xd219431845) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1422741081d)) (.fork (leaf 0x1722844c889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1d439865) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd2d9e33a)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb2d5e2ba)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15226444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12a824)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ce19c31847) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf61cc35863)) (.fork (leaf 0x14227c4e899) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe05b924c)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc357f2fc)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x6604c)) (.fork (leaf 0x14224446889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e234466851)) (.fork (leaf 0xd619c32863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x105133) (leaf 0x12620c09803)) (.fork (leaf 0x16a2744a893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61d439863) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x120810)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe21a433865) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3ac568ab)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x102a03) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe45c124e)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0xea1a432825) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c4b88f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1dc39857) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd85a9248)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d639c71863)) (.fork (leaf 0xe21b435865) (leaf 0x124e42274))) (.fork (.fork (leaf 0x103145) (leaf 0xb8d6a236)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44688b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xf15db256)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e635c698c3)) (.fork (leaf 0xe619c31823) (leaf 0x131832))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722644b889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x140850))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd0d9a244)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61bc3686b) (leaf 0x138840))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb0d5a2b2)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe9dcc252)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110619430))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd219c32863)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x114a27)) (.fork (leaf 0xfa1ec3986b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdf5b724c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11e80c)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x5602c)) (.fork (leaf 0x12223c46889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf95eb25a)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b635469893)) (.fork (leaf 0x1c61ac32863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2744a815) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61ec39833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x121892)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf21a433829) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc6a8d3)) (leaf 0x10e1a1))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe6dc638a)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23646a859)) (.fork (leaf 0x1ca1d432825) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xee19c2b847)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23b4728cd)) (.fork (leaf 0xee19c2b837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xdc5b124a)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21bc3382f) (leaf 0x128649276))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbdd742e6)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2444788b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf55e3258)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(bitC h 15 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ca1b432863) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2744681d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf21d432855) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd4da2246)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb4d62234)) (leaf 0x348390560a814a28842024))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15623445883) (leaf 0x148860))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xeddd4254)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ce19c23827) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e821) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12781e)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021c436831) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11f80e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x79072)) (.fork (leaf 0x1a228448889) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xfc5f13e0)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 3 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c234466851)) (.fork (leaf 0x1021842e851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61d439833) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc7d8830e)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3945a8a5)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf61ac2d83b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe35bf37c)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ca19431825) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21dc33857) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae15429813) (leaf 0x124898)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d639c718c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13a844))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb7d68236)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x110a1f)) (.fork (leaf 0x15a2744688b) (leaf 0x149862))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xf05d9256)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b635c69893)) (.fork (leaf 0x1c61ac33863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x13e25c0f817)) (.fork (leaf 0x115197) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d239454869)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x122814)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1d21a432849) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1de3ac738e3)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14624c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1298a2)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b634c6585b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1b23542c855)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021e42c839) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12689c)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xde1ac2782f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x107147) (leaf 0xc0d7a2f2)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x4e01c)) (.fork (leaf 0x11318f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf85e925a)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0xd619431843) (leaf 0x1308b0))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x19222424809)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf61cc29833) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xcbd9031e)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21c434867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac668cb)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021f43a86d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe65c5388)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23646b859)) (.fork (leaf 0xda19422825) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xbe15c27847)) (.fork (leaf 0x1be2844f81f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1dc33837) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1b43282d) (leaf 0x13b846))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xbcd722e2)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023fc78881)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf45e1258)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1b432863) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xda19416825)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d632c5586b)) (.fork (leaf 0xea1cc32855) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214427811) (leaf 0x123896)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce39471863)) (.fork (leaf 0x1d61b43582b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11a804)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1922a444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xecdd2254)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x13583a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023e440879)) (.fork (leaf 0x1822844f89d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfe1ec3985b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe0dba24c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x108a0f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc4581300)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x72064)) (.fork (leaf 0x1a224446889) (leaf 0x14c868))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xce19431843) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x18620c21803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13466127c))) (.fork (.fork (leaf 0x10114b) (leaf 0xc9d8c240)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3746689d)) (.fork (leaf 0xd219c32829) (leaf 0x1368bc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10817b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x128820)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b859)) (.fork (leaf 0x1ca1a432845) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xf61cc1d833)) (.fork (leaf 0x1be2844f897) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da3ac728cd)) (.fork (leaf 0xee1cc33857) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd95ab248)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1e639c718a3)) (.fork (leaf 0xfa1b435865) (leaf 0x125643484))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb9d6c236)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2b44888d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf25dd256)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0xe61ac31843) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1422644a889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3ac658ab)) (.fork (leaf 0xf21d439865) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61b435863) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb1d5c2b6)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ea3945a875)) (.fork (leaf 0x15224444809) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xeadce252)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ce1bc33863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xea1cc32863)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3983b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de3a473867)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc2d7e23c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x5a034)) (.fork (leaf 0x16224447889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12e8ac)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e6354698c3)) (.fork (leaf 0xe619431823) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xba1540e815)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61cc31833) (leaf 0x13766727e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xcdd94242)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1d21a433849) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc6b8d3)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043c841) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe75c738c)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb215c2a853)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdcdb224a)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xde1ac3384f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11d88a)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12d82a)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c63857)) (.fork (leaf 0xea19431825) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x102139) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ea1d432855) (leaf 0x13be704de))) (.fork (.fork (leaf 0x106151) (leaf 0xd5da4246)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d639471863)) (.fork (leaf 0x1d61ec35863) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb5d64234)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023e47b8f5)) (.fork (leaf 0x19623c45883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xee5d53a8)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c22844f899) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e638c59873)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe25bd24e)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc658523e)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x610a212422843084)) (.fork (leaf 0x12e25449883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xfcdf23e2)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233464851)) (.fork (leaf 0xfe17c2781f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1a625c49883) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf61d439863) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc758730c)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da394568a5)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe35bf24e)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ca19431845) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xde1ac1782b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf21dc39837) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x124818)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11b806)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x10ea1b)) (.fork (leaf 0x19a2444688b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12b8a6)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xd619c31823) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbe15c0f817)) (.fork (leaf 0x114197) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239464869)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xcf597242)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21a432849) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3cc728e3)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x129822)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be36c6985b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1be27c4781f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021e434839) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12681c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13c848))) (.fork (.fork (leaf 0x104147) (leaf 0xc05792f0)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x87)) (.fork (leaf 0x11018f) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf7de825a)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xe61ac32863) (leaf 0x130830))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x15222414809)) (.fork (leaf 0x1aa2744c895) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xcb58f240)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21a433829) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba36c668cb)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021f43d83d) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe65c5250)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f23646b899)) (.fork (leaf 0x1ca1d436865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xea1942a845)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e63ac71863)) (.fork (leaf 0xe21b43282d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbc5712e0)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023fc7e881)) (.fork (leaf 0x19a2b44680d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xf3de0258)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba35462895)) (.fork (leaf 0xd219431825) (leaf 0x106605262))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x14227c1081f)) (.fork (leaf 0x1b22844c889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1d439855) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x123816)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1d61b43584b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb355f2bc)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19226444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12a8a4)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ce19c31827) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4e891) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe05b9370)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x6704e)) (.fork (leaf 0x16224446889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233448851)) (.fork (leaf 0xe619c32863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2744a893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61d439833) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x120890)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ba3546689d)) (.fork (leaf 0xd219c32849) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17a2ec5a8b3)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x104a07) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe45c1380)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xd219422825) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2844f897) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd8daa248)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e639c718c3)) (.fork (leaf 0xe21b43582d) (leaf 0x125643274))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb956b236)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x19a2744888d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf1ddc256)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 14 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 18 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e635c69893)) (.fork (leaf 0x1c61cc33863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b22644b889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb155b2b4)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xea5cd252)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ce1a433847) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xda1ac32863)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023c4778ed)) (.fork (leaf 0xfa1ec3985b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdf5b736c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1de3a4738a7)) (.fork (leaf 0xde19c2782f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x5702e)) (.fork (leaf 0x14224447889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12e82c)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635469853)) (.fork (leaf 0xe619431843) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xde13c1780f)) (.fork (leaf 0x13e2644b893) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1e61cc31853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xcd593242)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d21e434867) (leaf 0x13783e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1be36c6b8d3)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe75c7250)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23646a899)) (.fork (leaf 0x1ca19422825) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xde1ac2784b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ee1dc33857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdc5b1360)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe21bc2782f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11d80a)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023f460881)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf5de4258)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3646b857)) (.fork (leaf 0xea19431845) (leaf 0x132834))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1d432855) (leaf 0x13be70280))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xd55a3246)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb5563234)) (leaf 0x10f1a5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15623c45883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xee5d5254)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822844f899) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12789e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021c428831) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11f88e)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2102202402803004)) (.fork (leaf 0x1a22c448889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xfcdf225c)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e234466891)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x11620c05803)) (.fork (leaf 0x16a2644a893) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc8589310)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23746689d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x17a2ec568ab)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe3dc037e)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1a432845) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1622b41882d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd7da8248)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb8569236)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19a2744688b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf0dda256)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b635c69853)) (.fork (leaf 0xe619c31843) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xee15c1b817)) (.fork (leaf 0x1422644b889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x122894)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023846f8d1)) (.fork (leaf 0x1d21a432829) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc738e3)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x18624c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe95cb252)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x110619268))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144681286))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdedb624c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc157b2f4)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x4f01e)) (.fork (leaf 0x11518f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf8dea25a)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd619431823) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23a473869)) (.fork (leaf 0x1e61ec39853) (leaf 0x13666527e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x121812)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21a433849) (leaf 0x11862926c))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1ba36c6a8d3)) (leaf 0x340380600a113c26048020))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe6dc6250)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ca1b432845) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xde19c27847)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdbdb035e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1d2394628a5)) (.fork (leaf 0xe21bc3584f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbd5732e4)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc70881)) (.fork (leaf 0x10e18d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf4de2258)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b235c698c7)) (.fork (leaf 0xda19431845) (leaf 0x107607262))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x15a29416825)) (.fork (leaf 0x1422744a88d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ea1d439855) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd45a1246)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d61bc35863) (leaf 0x139842))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb4561234)) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x11e23445883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xed5d3254)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1358ba))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc698b3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x146685508))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe0dba372)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1021c436869) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc4d82302)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x73066)) (.fork (leaf 0x16228448889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfbdf03de)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0xce19431823) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x12222408809)) (.fork (leaf 0x16a25449815) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61dc39863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde14427847) (leaf 0xca58d240)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1d21a433865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da394668c5)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021f43d875) (leaf 0x14585a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1288a0)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b8c9)) (.fork (leaf 0xea1b432845) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2844f88f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1da3ac728ad)) (.fork (leaf 0xee1cc33837) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd9dac248)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xba56d236)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12c828)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xe61ac31823) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xf616c1d81b)) (.fork (leaf 0x1722644a889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf21d439855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd259d338)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61b43582b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb255d2b8)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19224444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xeb5cf252)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xee1cc33863)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdfdb836e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x5d03a)) (.fork (leaf 0x1a224447889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfadee25c)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e635469893)) (.fork (leaf 0xe61ac33863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x13a2540e815)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c64869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xce595242)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1141df)) (.fork (leaf 0x1d21a433829) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c728e3)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x12622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe7dc8250)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be3746d8cb)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da394668ad)) (.fork (leaf 0x106a0b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdcdb2362)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xde1ac3382f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xbf57723a)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x85)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12d8aa)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 15 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ca1d432863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf21dc39867) (leaf 0x141852))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd5da4346)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb6565234)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xeedd63aa)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3345688d)) (.fork (leaf 0x14227c4c821) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e634c59873)) (.fork (leaf 0xf61cc3585b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xee1d439863) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc6d8623e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2402803004003004)) (.fork (leaf 0x16625449883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12f82e)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 6 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18f22f8c9e90b9e255437645ef93d6059426f84c08bdb059423d426984de293413445eb87360e5c1de45e983a227aa2efc64113c9177620f85d58a9e147a2e2c8450b890d8e1b083630749171642383c48b8319144f245bb8a9e16e60448220822f045c08c83bc8b6f154404682208b6b154428f45b3901e204c1da45b18a3e16be1ae835b074914de29b8726869f0d441a783a48b5b39c474044c38986330a2d5c4c3198116a62618cbe8b4f130c65e45a5898632ea21fc43f17b5168e21f8bd88b4310fc5eb459f887e2f522cac43f17a5115622a8bcc8b1f11545e5458988aa2f222b8c455178d15be22a8bc488d711ac5d7456588d62eb22b1c46b175515862358ba88abf11ac5d3455b88762e7a244c4891699154e2448b4a8a8f12245a4454589122d1a227c44f1659116622c8b1c8a77116458d445b88b62c3a224c45b1619110e57f844308922bc2298c44315d914564f185de8a23278c2ee450b93be1752170c9e105c10b1e4ee82c689f7279c04783fb02110d5e1ab83a489f327cc26e84f785ba0c7a274c6810d062812273c9f50f5a243446f44d987aa183440c8604899b04344f344c599aa335c16fc2df13e5130e65b83dd197113060e689ea897727ac25cc05113e512d603d807489572c9459384a38c3227b2235cba307b62e9222acbc11786059e0b389ea88a32ec451b8bb2889b2f745ef8445833227aa21fcbcf080a2f4221ecb8f171a2d8c5188b6488772d4421d847709122e2421e8b3d169a2d7421d8489089e2e2421e8b8b16e22dcc5b18b6516b22d2c2518b3a887b2dec5bc8b33144a2cd221dc4ab096a12245a78477168211ac59884591646115421f8445089a114421e843b1cfe39f4559443b88762b0221ec43d159d11462288ad8889b11345734445888a2bda21fc43f160d115622a8b14896b2d445b044ab891211dc2278b7516ee2d8c5b28b5116ba2d3459f84a3965a2c9450f8b268887110c56d83c915b9110e2218ade89132d0c1ff8b4488ef113c2358b2e889f11dc244844f0892110c5808b0315f62bbc5788aeb15be082c56e448988b62c4223bc459163d11ae235845b08aa2c4a235c4591641116e58483eb1615116658b83d51631115621f844f160910fe222843f15e91116226844515c91136228844d15ad114622884551cfa39ec558445588762afa228c43d1599113e21f844915e510fe222843f15c51116226844515a91136226844f1cf639e4557444f88762af2226c43d1595112621f844315c110fe222843f15a5111622284491cf239dc556444988762aea222c43d1591110e21f8ad10886111473a8e731551111621d8ab6888710f4562443f887e110c73b8e751555110e21d8ab8887f2b1c21ec9e1158510ee4ee8ab48873002453c800a886b002453b800a8867002453a800a884b0024539800a88330024533800a882f0024528800a881f001450a8006880b0014509800687ff0014508800687d70014507800687bb0004506800287b70004505800287ab00045048002879300045038002878b278c4ef8a00877b27844ee89fe876b277c4f189fc874b27744f089fa8743002c4ed8008870b002c4ec80088707002c4eb800886cf002c4ea800886b3002c4e98008869b273c005433d939a002a19dc8a500150c763e4800686271f1c003430d8f8a001a185c7c3000d0bee3e0800685f31e6400142f78f2a000a17ac6d5000d0bce369800685e31b4400342ef8d9e001a176c6cd000d0bae365800685d31b2400342e78d8e001a15bc6c3000d0ad6350800285671a6c00142b18c66001a157c631000d0ab63178006855718b400342a98c56001a152c629000d0a8e3138006853f180c001429d8c02000a12ec5fd000509662fd800684af17e400342558bee001a125c5f5000d09062f98006847f17c4003423d8bde001a11dc5ed000d08d62f58006845b17a400342178b76000a107c5b90005082e2db80028413001c2da8004840f001c2d98004835b001c2d880048343001c2d78004833f001c2d68004831b001c2d580048317000c2d4800082f7000c2d3800082f3000c2d2800082ef000c2d1800082eb000c2d0800082e7000c2cf800082e31654004416f89f200220b6c4f7001105ae17c800482d30bdc002415785ea00120a0c2f3000904fe1788004827b0bbc002413b85da001209cc2eb000904de1748004826b0b9c0024133856e0002095c2b5000104a6159800082430ac4000410f855a0002082c2ab0001040e1548000820305ec00240f382f20012078c177000903ae0ba800481cf05cc00240e582e20012071c16f0009037e0b68004819b05ac00240a7827e0002052c13d0001028e09b8000814304d4000409f814a001204ec0a30009026e05080048133027c00240978136001204ac0990009024e04b800480e70254002407181260012037c073000101b6038800080d701bc000406780d60002032c0670009018e032800480bf018c002405d80be001202dc05d0009016602d800480af0164002405580ae0012020c055000900c60188000805f00bc000402d805a0002013c0270001008e0028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x279231dc63b13c918fe31f89e48e9f1d3c4f742b987ba0ae23fdc7fb13e11fe63fc89f092e30f6c0a244078832101a36bc4050dad25b61ea807481eb03d44f240f781ee279207ec0fd13c900ce1e4803292d7074c4f5495b88fa27da4abc48513ed252624189f6890312044fb417d880a05f20e7c1cf13d506fe0df89e8837306e44f441b5836a27a20ddc1bb13d106f60de89e88d470f6c35142a7882e0a9a190c32113e5237e46f89f491c323844fa46f18de227a2375c6eb13d11bce37989e88ddb1bb44f448e391c627d2494c7f313e1249e21a89c88fef1fdc4f84329865227ca48dc31f13e5246621c89d08e4f1c9c4f648d991b227d248ac10b13cd244e08489e684d709ac4f7426d84da27ba134c26913dd19ae33589e6920b0f54302466f8cde279a333c66713cd19b633689e690871d5c4f746698cd2279a3a6c75113dd174e3a689ee892f10e42cd44918922125c501456395261fda2a3c9f512be1f04348403f807e27c42e989e888b7158c22d8b9717322e3c5c6843d1086116c5cb843d171a2e3c5cc867916f6151a421c9e5023e2de42a3cb7f0a8d116e42189051226210c5a8845b16d62d4c2a281d1095614ec22488410a622ba450c8aea9227210c5b28546920b2d8c2a3cb690a8d1b266bc86c91af523ee1c685eb07320e540f581ed140506de0db89e891ef0bfc18283a491eb27dc2ac89f702ca2112479c0c1017a0e92477c9e50ec6185c2ef48db93d6064c0af84c091af27942e7863291ab219c549886c91a727ac0ad81db03ad234649f8a95126d21064208afc9003200472248cd9002390a421c843170912ae2558b2883a3074459b48cb811e0a4c11047f58fea27c245ece1f12ce388245ac89513cd22a643f86d310d21f4c1da48a58fb60c0443448a3881e0ef244ccc9d051a326a444cc71110f313c62b488587ba0d043f1486f8ec21d3a432c2dd090921860b2848290bf028c05084c083ab07544f5485d932e264c50248598ab2088242bc4e5030a131a2ebc6db0dc60ed214dc9c30bad0a361468857053627aa42bc78713cd0a3614689ee90a327c411f82570fe10c9619289f290971b9437383b4909311fc4fb484589d61f0a2dfc3c90b7d156e4f6872f150a1caa23bc6ab0e4d11ae40c8815076911564f384cd1446044a228c399072a280a227cd29067234aa21fc86b152e219a21dc451108a10fc22a8459177e11ac21d8b51089e2d642ad843d16d910ee2ad843d08ee2dc45c3843b174121162268be888a32ff45fd884517d611445f6484588b22eec2c785a30acb11345f344598aca21144218b8708b211dc5b94845973a210c5c18b7916f62e6c5c78a331719210e22c8b6f0a8f2d4422dc44316a91166221844f16b5110e2a38843108a116422d8841088521162558b2a9087074459c484193e627ac57d805315f120fe6548417195520a6671840f19c9202e67887db19e5201e6d683fd1b5d200e70a876f1c2d20064fa8e410f8238fa2a9ce61086a398a244ce69087239aa23bc44f16be12240e884771679113e2a988010956113a400c1d1167512ae5928b27095601fc4f2444d97ba11344f786e917bd1ffe4f6899b0d661c9a3f6c15d03b607523f3c9eb03be01142f441d19666024459a41cd93e21f4c43f85c70fe503364f581cd019a07423f1c2d505fe0ae2396c72d13d91f760b387cb812208823e4c9f511be2a4447047c7810e0ef239ecc6118c61cf44f6435786a60d5a3e2c38702720e323e1c2dd08f51bbe45c88bb07691b8637789e8888b111437089ee8f8326b44f647bb93ce19a415187ab8ce60f12321c64313c91e8605880b507491e66217842d07491e5626584d114051e4e4f983fd06511a4e401880b07890a8e4f386690546199a348c8db13e91a36348869314091a2e487890b121224341e2868b0d1a28123c0cdf5122237da3b9c937117a27d23b8c94d0f9e24e23b7c95713e11db64f7828f0ea706041344725905e219a11ccc610472318a38dc60b0c791c064f589f30caa1394313831f039a04dc37ec0cd077917e641785f88df326e42f789f68dab1f341da46d3905a1b3a368ce470aba3922367c7cd10d11b3641788688d971da43a746c990ae21441e246c79472074a362c8c7118a0ed2361c7cf0fe51b0619189f28d7f306461741118222279a356c9eb03ae28ec2f446a989d60c92350c6d90d521a8a18ece29084a38aa154c2a9063918664f782870c311a766bc839d1af51a6e1a18524821b279c510810c8d3335346b046979b7210646dd464b9c96192a34ac7af13e91a0e20f851e8d03297c293465d8ea627ba32ac9f309ca0c8a312c6251ca9192e3128e528c93242c4848a0487fb0ff44f94645936a26bc50246418fa21fca31cc9f106160c4c3f8463393ca1da431f463193d21da436f82ea8c5f26d43c289d08c5b1ec44fa42eb93d21bbc17586ec8c5318a44f4462b93ee23fc55389028c530bcc17786ea8c4f27ac27285e88c4b393c2198e508c4721fc44c861e8c431c4438783b48c3f1f4443546039056180a30cc9ef03f60992301c8290769075e0eb89ea8c030abc17683c4863b0c741e2423198c208c463145fd93ca1da42f9426584ca27ba2fdc48114b2120a2fcc82d076917de3e8893a864f0c9c4f9426f84de27ba2f8c9e90ed21b7c2f845f58f4a1fca2f9c9e510fe)) (q (ReplayFast.packedGroup 6 0x2b4e30a8834958b27944f885cb0fea2b1412b8a810c8528fe30489048dc31a4417788e284d727bc1328a3f04d509662e687f504b21b822e1c5c30b7d2b464f8894d159f1ebc125c92904961fea566c5cb0ce6190a565c9f5129a22b45604ac98c3a2412563c55902ca232a562c257049618fa156c727055a1cb2561c9e50ce218442ef4ac193ea299453d4abf816602dc1d24abd8ec22aee553875890eb21d4441864884ab27d44708a65047e09543754ab9844a28e41134ab7816602dc50f4ab594920752559c1fb03d52ac64a38940955f174c543865c955b171c2df4aab8122023c3334aa987e602bc1e84aa78dba1b641da4a9d8b9216fa215c42b153323244fb4a9782c225c2549c17f12e12a4620285ea951b27943b186710c2221fc2ef42a5854a0abc3354a7b93ea238c47087ad0d620f12185c8e106161a4253cc87310fa192253bc8b111660ed253ac7a70f3d29ce3b08a6b8dbe1d62421c197030a27a43b08445108507ae05c89c083cb07940f585ea94cf07dc0a24a65921a243c1e24a5f80fe128c4f24a59851a0a1c32e422b8452289c11546c793d61b1c2f44a518dbe253c4a14a49850a0a545014a45807602dc0c180329483154428f8a37840207fc1d24a33851a0a1c2e94a318f061d6c32e4a2d83b6077c2f54a2582be25c250fc429084e0e920dac1b5147a06da50cc1bf13a7076c0ef83bc93830a1c13b818104e10c263e089f4860f0c1c18483a4937b22fc46083b4936f1f644334881910227c2403cdf9100d26d66ea8de68b4337246d285a0936335fc6c849ad9aaa35ba4d1cd551ad1267e6978d44907f341468c480b907e202a4b4cc6718f522766338c80913330fc6294829987e31622cac595185d16965f88c0a889b1134602456197e23012298c531138635aa298c5311382355a298c4c5137a351a262c4c5113234c2262c4c51052346a262c4c50a6215842d28ccc898b13146834531913a14c44db8c92913b21bc4da8c7c90df20ac4d88c68905720ac4d68c54905720ac4d18c40905716544cf8c308b2b15bc2ca8c1a8adf11342b78c06896b0f54009834f096911362af844d17e5200e0cb89ef030a067443789e88e1f0ff444e46a187aa02c403d81f900e91796415860907aa1c3430e86048b5b0f6c460870f0d41162e4b485e485c7162c17144438886274a224c44316fe11244018b948abf110c2af85ad1701200618e8800939f0c744e74a159396273a509cdf31c0928466f98e02941f37c47014a0d9b9e377a505cd9d0b5128266bb8d8c940f35d46c64a019aee362a4ffcd751b1527f66a68d6293f7353c6b049f99a4a34ea4f0cd271a7927762cf8d108987321c26149db9912130a4eccc5f18e5275e61b8c4a887710ec61349d5887630924e9cb7f0abd110e4e9844316ad274e5a98b6a8913396424445a39cae12222c7ce591cb9159672b8e5c88b3116460744ab88b2303221dc4590876304222dc4ab17e911664e985650b46163c22d84591779274e2558bf893a312ac5fb44899cb61222312ce4d0c49200671e8800939f38ec40048cd9c7223324e6ce3711990c76709831c9397384418e48419c1e21024e3ce0d1081201e70585aa8b5336ac2d445a79b52169a34bcda70d2e201c6d946978d2e36fa4e1cd531383350c4decd2d1133345c414c4c51a05167e669859e8b1333442c44571999e15c2405cccb0ac113162d2880b105233242628cd8905320a4673480b901633d2261cc990985151664b85448a77325429d483f992214c22d2c9b70b4a20fc6478899193d20fe41f8cac936f31e44dacc65136331444d6cc3d134730b44cfcc170b2b300c2b7c44d17dd157e5c98448889b200c22685950ade2ed45c8855e889b11345f0480396fa16b65a98b6683a32bac0e8455395d20742244c5ad0912154c7334489891239ba2d6c5ad1006154c7324803891239b218ec31d1c4e200c70e431d863a38c2420c8411c4a200c70d4841863a38ba2d5c5ab1c46200c70c45ab863a38b22d4c5a9100e36da2d4c6971b85169e2d388071b69169e34b8dc08b4316844038db08b431a5c6de459f8b3e16842628ce08b4320a4677459f901633f22c4c5890b3e131466f459f905233b22c4c80b19f515c62b88589098a33722c4c82919d515c64058cf88ac315842b884c519b515c64148ce88ac3202c67b44c38986158444c8ca68ac320fc65a45458b56151444c8ca48a8b20fc659453b8b5214ec44c8ca28a7720fc65845318b4e14c444c8ca08a6320fc65744ab8956168422d8bb90b1112ae2268be4889311242cf85710ac22eda224c44d17c507462a281d1095614ec224853110811ade35b89ec93272304355870b0d4516c62a685b0828b0f6c0c9815f028921964fb854d10c913b649f84ed13e51f8e1ee87e28d1b0f54054808900e91a2e484890b0d1a1a2a4c8c3d500f60d1403a498b87b606440b081448e371c6c4f2462f887218ba1afc35f0b69158e18589f10626158c31c4989871a29641c7457989c210e41fa85790b35261e04c807107152616039809d0715260e1c88a23071504462948a4d0a450436086811088f711ec4fb472b8e5627b2394c72913d91bd637a89e88f3f0f743cf48dd91ba27d247fc8ff13ed241e48389f6920324044fb49818866270247ec8fd13ed165e21a859681f703ec4f2497f8c7a) (ReplayFast.packedGroup 6 0x2f544f8414d93d22ee40a64c05871a29541c54bfd97722ff4601862d029a27a45414c038a2614645e4462d8c5a27c20a6c14d11b92ff628985191792145c283816f17be2ee45fe85170a0e05bc5ef8bb913e227d43d78a8297fb27a40a689f511ba2fee3d789f097bf0de450e837282b327dc0ac8bdf02b225c45e24bf997f22ee65dc89ec97f316044f785130a3227b43838bf513d206245eb814d17ef27d446e88e1151e27c25fac17702e62f8c4f74bd792e22f5a5f9c0510ca92fc6440886895072a0c4fa4bef811e0e32380c9eb0e022fa64f989eb0092139436080650c4d039e05080e704512f9e3b1861712fd2f961f583bc97c71d84553874e97c31c1c4ce898c97bf27dc075894909be27aa541c8dd1506238a5eec16108f505be0b789eb17b713944f94a218f721e7a0f9c99b131905be0b785810ad215cc289851903e522fe45f8a74844b08a4510822497a721fc434470180a21c025e7c76313d929d63e68a74936f0ab449144a990ce26dc25441f383e62f160c989ea83e72f5c4f7897103e607d64f78b2b13de1b7c3a78b1c83e727a45e289ed0e0e12bc0f981f508a112be4f78bd90cba1d8c5e7876689531f5c310416f8b0227bc2b485730a26146425784a917a627a45eb816f163a2f6c557416f93de11440b78bd9155e2c725edcbd903ca27aa5ecc28d03a92c7638389ec937b27d41da89bd16392f564f787610e0e27945e3887f0c121d3c3698aa697a72f4c5ea8bd781422f225eac971035627ac4b5804913e52f4e5e289710bd62f460aa89ea979f00f44f24bcd808e246a5d7cbaf13d92f2e14984c0979305144f54bc793ca173c2fe4bc5828e17aa5e1c8af137226325e0c8af17552efe32e828d03ad2eee4f6814d17752ef602b81d497771c9c5dcc99b13e92ede41881ba8ecf1d843b381b8976b023c48a4baf8e0e1ffa5d6c4cd00e6244a418c6b713e901fe418807f06e92eae4dc860313190c363fd824b061a0f125d4c1fb0b692e9e19f80b907de2c7a5d2c3fb011e0e1a3d5c6710f55047643f886a8237046c08e8a02974705ac1de4ba193d21acc4a786ec932302344c8405380a627ca5cfcb7316ea2e765908b788a8f27d43d38546973727ac0ae81db12d52e664de8a74917b22f45cbcc0113d627a45f68afb08b6302460e4adb8aa62b6a505caed1415168656e8aed0b41201e2a98806972b2bb434b4b93917a27425c8caef10152e2e577857097132bbc2c44b8795de27725c2c8bd08b52e0e45e8458970322f4415c1d110552dfe0e88aef117a14c25bec1d1117a2bbc262c4c51a8911360e888bd08992dde0e888bd10df21bc63d4595917a07442ca456f917a07442b74b75917a157e0e8855e96e722f421ec1d108792dc64ea89d6942b154c50a48018aa620024e7c553139d21062a9884096df154c4e34a0d95ba28325b6caed0b4d16a65768d9f0b512dae56e8dca96d32b746e6488d911a249a5b3c16312e12d860c8819507492d7e0b28228945f27bc1368a2f04dd2d764448c3b18851cde39d8737078903f61fe889513e60b741c340fb81fa285c07d4b5b903a207c1da4b5989be05842604a43839e290c0eb4b5792661d3a5aacb8f0cf22e32221cd510d3a110a111c55902ca088a5a9c8af14ca23825a7c9ef032e2d36143826c969737fc70087811bca37a25a4c7750dd92d1e0e888bd168b30042ca4b4390ee21a25a0c9eb050e2cfe0b281d4967b345469c8b3b9a3a33fc6844b399a6a33fc41f4b378c4a273459ac64b1659127e488849f13ed2cce1fe891a9663139427987d1165f25344a04b2b8ec227b24eac8bd087727545978bff15fa2cac21d4b2f895610ea57ecafb17d52b766e2842b1b8d22f65d889f50d6e2eca2a9c8bd13ee2b744f541d193e2074457e89e50ba2154a577caef13e12bb66d18da115da223c4f24b2d9cbe1222595c45b08b12ca64fb82dd124b137423d4845908a27da491c92512460f12593c197033224e2592c3e507a11db64f780ad0ed91aa64f982dd0d512c8e1fe8895072113be27784df12812c865c7811f17192c7e1ec83d0963b1e9c3484b1b817221a258cc2dd07de0e4258bc04d16252c5645b898c962700ec0194b118cd608d4333431393ea27c41e28a7b0f5a0c4c3fd4b0f8946185c1bb4acd93ca19cc2e58acd15032a0431f46758cea19dc5024acd959a279217dc7f505f624a2586c9eb009e27ac2758165032a1302176c72705da1caa585c2d705712c264a689f4960f27d41608691160b25344f8488f911e27c233ec67d0cf62812581c47b12920b4c580c0f307790cbe19783bc8103020403b4ae393de0a1c5714aff982607bc60a444998021582221cd591ada360a21ec443087a1122575c27715d627b257ec553007e074207bc0fb01ee261402d83bc95f7304c0f18c14874f35e41d38d7a909327dc4248a5712912be64f3808f12252bde4678af295eb255449c4af38f4a1e7a578c30305fa0e92577ccc50c5a331a576cda107c6368a575c6b313d104c608b8114825b2e3c5c6812d02620ef2574c2ef0e592b9e6b88d8680ef01dc4b64ae593de0a3c571c19704c92b860278a4485b30b6415c42418dda09043794adf9bb637b46ff43af875e0ef256ece1f09de388256dca15138e18944e68ad98aca192c2d1476d93de09dc3b64ad79886315a56ac95513d1))) (q (q (ReplayFast.packedGroup 6 0x32343bc8c8a97072e0c671cc01181133866a083471a7d1df63be89f299bf27d435987af19bb236454f869099b70c244cc83748cff19fc34283c499b3015c66bc041037d2fc61ec8bf0827304d409c837699ab05ac0a0837699a701f407a809d06ed334638387090a9e0d2c2bf8682999f27a43b08ba08bdb27dc2a785ec999b1f4c2e1418f831e2c5a006c0a90019332e4fa88dd151e2382664c9eb030a1302661c70913d933064f9805107ee246a65fc1e103ba280a65ec8b70c422632171c46b05c532ee2fc886698cb12ec2604b5b96b605ea548ca9118c932e66fd884083cf079c0f685ea996f208c44a8866996b27dc2a6842b108932ce4d0898093b327646278c5a907320dc41c8866996316043cc851e995f27d44cd8690995b0d1c19f88d499571f6449c4ca993da266c1564a918c7e0aac4bf48098022005c1ab82d507de0e1a3e0cd291a5620244f847b184ae08f433644e7958227d453287c1150a26ac46f84e70f620f145488378956b27ac1cc8395145a2ad2653c9f50c9228144d088dc941b16a45064b8b8a762e2a5c1cb8318452e265b58d7f1b2d2bbe5c48aef0b3f167c6894ca59712343a5cacb891a192dae5ca8b6a98d3366c5b64c67818a319a3bec4f313d51de63bc89ed0efa0a044f2477993d21de44f647ff9656297c3ff4b03960627da62fc19f18bd30c600a8c6882f705ec6184b9982f62e625a9cb5313e9325e1f783fd192d328e40b8be0990f222c6434c25818e02d46124b1781562c5a5acc19316b12bde3e78af6858327c41608b090ff52ace2c18ab299431c1c38485b4946328c44f74c9f8e0a3276306890490c322b44fa44b593ee153c430400d801a12d263cc2ff18f12c4e0258b129937209456448bf905a22fa5a1cb4313dd2a5e2118a969487290c4f5461b955e27ba23ec9f7026e05a423e46078e0a186c303890499332e4c2d24c9790f621b258cc33f163132563ec87d70769324e4aa82fa99231ebc4a68928991f108421183a499131e642904c878c2e31f2640c799057131f63d789ab106931ee20f89f698f310845854c739b322db262fcc5f13e931c6027803298d3287c5854c67818e0e92632c2fb0789317e53286b111b9316635586a28f6f27dc48687b7120131562c1852498a7182c4824c1b983627d2628c3f707a1312e05d80bf0749282e5058a0c98831f444f84b138156060c5894c3f866630e4501405380a627aa61ecb6b1b2a2e520f8cc1303e230525a5c1230cf2279a179c2f307892cb64fa8dd11bae37bc5098a150c4a2cb432589cd16962dba4d2c9a5124d30e669483371a5530c637787a98f521e7a199cd2b1a520ccc4f94337866e27ca4d8c9b10b4130be3eb884a8dab1f4c36a4c2d80a227aa293c52114c2149a613c9eb032e3042347c11f0d1e2792612cbd313c92e7e5cf8b5116e62dec5bc8b55015a2d8c5ba4b9f93ca2d945a88b9e81f703ec4f24c1b8d66253c3484c1982ae0ef25a4c9e90b9e2d2260bc9e516ca2e7a56fcb6915bd1fb63f689ea847327d44cd88e2846308e41188a0297fb11ec09d8948978b208441283b4968709b451582649093208c3b3c89511a91ca64f9832514aa1b0235bc9e50eea0bda257c81716850bde4f2887f0b9e18fa171c87b10d10b26630873718c50b1e045896c815302a405583a4854b2da46ed414d85ba260a073c08f180901fe073814d02de15fc2c089ef0a0e144c286851713e22c745e28c030146028417b89f50d6e305c4f4814713da266c348876f0ece27ac40b8bdf13e20f6c2fc87d3104627b44cd801713de01fc09a82df077a0b1c4e982c9095e0b8c26f84e505c101fe4c183910716303c4f383fd012228c4435888114f201fc3c2872913e62c4415288488ecf27b44cd89ef11aa1d9c4cd898d02b227ac1fe8bfd137230361c88c0c8ecf0ef41f5803d13d6274c3b382ad124629945fe4c178d6e257c348893098231394260495d8eca25744934bc58a1a144c60180a113ea22bc59489f2975718b45ef40e7829a05bc2bf858113de144c28685190a2e039c58e4849924629944fb81631091039e4fa8bc901ce24c64cd89ec81cf27bc4f28bcf0cba0a344988bab01ce27bc4f28bcf0cba0a340508bc507d62ef44fb86b713ca2f3c1568a6481cf039c1de4bbd93d6137c5de8b58981f27dc26f847a975727bc5e7865d051a27ac3a780a107b6103c0ac8bfd121e2eac606c2cf13e52eae60682170bf22eac4c6839113060cf41fe89e7181e21b2606cc1110460e444c18c0d071530464c689b904420e444c18c0c981f1e0c43a4c0d81220ff44f38c0b8f5619b25fec9f709be25220acc49d122227da0a6c57f029a24c428b85190a1a144c28385810afe05bc0a68159180524c64f2897b13e224c45e94a29922628a448a4a9783262a5a42fc88110ee0dd20acc97d12f625bc05080a313e227bc4f58bf9110221dc1bc83750c5a297c4f689f50d2a22bc35b895f0ede27dc0ac872713d2137c4a48141077a274c42f4bf98fa221a242fc03d0ecd1a564fa86b711b10bde3168bdf0d2905360b783db0afe16044f785130a1a146428b8bf90bf22ff44f2814d178a27cc5e480a1179e27b4383865d051a27ac272885f03aa014402480e513ce0ef41108091147e0ed417b8867180f0b3c591414d97fa15fc2c085130a322f240a68bd593da) (ReplayFast.packedGroup 6 0x33844fe469999c21a62574cb5118522e024eacce118522d446458b7e939f2d446148b768b2b2d4461485948adf2d442b7498b96a22dca35fcc290d7d255e6148b7091f330a44ea87ff986e31323d8c6d10c49192e368864a8b6333846a444b3985230d21becc2918650d966708d4a85df212c4a142c18a52292c29041a9810624520b1cc2919c22d4468a8b7c81e71b444e78b368197032c62040df922220c466540cb816a02c412d85b106fa037c4fa80cb0ab202e405689e7196e27cc2d88d7f05ba094412f89ed0e0e1ffc4f488f90bd60d0c1c883e913e6098c12884dd1b0a35fc12d825f13d614ac4328b4081bf27cc2d889f5019635fc128824704be27b449880d1116e137416e80b102c61e8447b8885160e20c435981bf19b2019419240cb86ca156405c80ad13ce32dc4f985b109ba35fc16e80b104a2097c4f880cb17a6188c43f8347105e20b44358b2319fa212c1cb88f9077a037c1ed85f919622ab206fc7a111ee1f8c3c983390581032e2ac89f30b6213746bf82dd13ea032c05c80b1015a096c1288263048e097c07a803f01be23dc07986df13d627a44c58161035103ce47c803f015a279c2ac89f30b62094407982dd13d62d6402085eb06862c8a079c3db04a234b465885be81bf279c4f880df129a22dc65b84dd05ba0bbc65b84dd05ba2ccc3c9804109662ba407980e303a912ce68c834285df219c3928cad105a212c4a188f905de010402e86ac85df27c44a688b705ba17ac1bb8c0519b618b40488d1111c61fdc17788ed0ac61ec44ab83c507fe05620b1c16317790d962ac80b9015a279c65b89f30b6213746bf82dd13ea0944123825f01ae2204434886b13e20d1c417882d07fa25345918cfd10960e5c1b288f9077a22143d083db0bf233d42598d910642014c02b8a9d037136464f8833900ca1fd42e481b899eb0ff43c9805909f106a60d481d4996327ac0298b5891f313744f5815d19ea03cc0ea45b18ab227b46bf826304b602d405889f513e632c42d7852b061216c445b8707160a250449c89eb0dce1b942fc8b1511f223d26c5c94f0dbe24e2658c2dd1b2220c40508d8b13d613ac4f68559108a121c658891113362fda6c8c98b13d5362e4568cb513d535fe05a80b1143d28660ac895a930b1564607444d98522d4422686bf15fa16522e1c5d90b85227644e8b8a81bf15346bf40cf8ede24e2065c25f13d6037c06780cb019202b44f380b9016a02c412d8263048e153450f8cb1130a32c450f89eb0fc20d0c418854d0a560c2468889f0930b1e842d782db0a560c244c28ceb13e126161bb89f50c5a0aec4f688b713e2306c583884913d220c44c28a189a2333ac1bb89f50c5a22dc4a686909963287c615c54d1a212fce4a7893e89db0d1c40b83768847253445b893886fb15341a18cb081bf362c5f9825104be1b7c1be842b084627d44a784ed1856037c2f5437d9b16156404e825b04a2097c6ce837d042a27ac6158d91090e339a6cec2211b3705944f54d9182d6363608083bc81bf03c406f81d49b17096c1288c5d13d536161fc84969aff12bc688c3430a3d31760b2822a97e7094412f8bf31857015402f86ac97e727a45f985ea8847108c21087a097e727ac3f68ce695d33444243488998ba2222428cc2b0b81079e5f989f283cb07940f384508b83177c53e85c085eb0bd4574425793e2214412b8a950ff135de2c1874e9aeb061c4f54c2b8e4e18043954c29985207f46154b5d989e316c5ae4d6f824e24526b5c2a51bd92a0e4fa890d11c51a864b48b90868b02341a286a0944f27d44868a82871f0e3c51383909ad331841198c629ac727bc14480c304d535861da8bc50f3d330e2a888ca982f2d444f38b7916aa15ba5bacb5116ea305a53fcc4518ae29fa0fec1fd198627ba34dc5510d35355e43b8d5588d621a2679c08f19e5354e5ca8d209a9f1f3c3ea83b49a9b0e946a3c08d070d35164fa894d11c5350e381870507692dd65ba8b731a832d545bd4bdd93ee287c16e8bdc8fc3287c4c547df8fbe1f844bf4d3f8dca1a8a69ec2dd0ab22e9269dcb8b1a6331ac63f4d2f81e20ef21c4c38714ba0e220dbc831036d02661b8809906f12e2e6458b8a9723322c5c84545991615124edcc8b13b5130e64584c296fb322c5be4d2d817232ea4c7c98f0ce9349e43f88709a4b1564043838a9a3727bc143826490cb14bc2998cbe88f727dc16e886501c611ea2cbc5330b2d28ae4f78581145534661fe8b2319fa306268bc06b00da0882689c165090d34460ae89ea9a0f01ac03783869a07014c2604cfd872202541c34b3d93ca222c2e7897e93f734246918b3d13c2352c4fd8d5d13fe35c45058d87141e31cc56f8ada967b348c59e4cfb93ce014422a415982b2127c1de44bd8a4a12f429147378e6e27b2515c9ef169e28ac5714a9f98261bfc60a4a7f98da30ec44c42f384820bcc379476b93ee23f454f88fe889f34a4695844f065d1bd637a8a7f0de51d763ae876b140933e643b89f099ef0a2411380df044124964fb892509ba038c4ab4cf589ba121a679c2890441249649289f6981f27dc0b28c0e8e1b27bc0cc86188e171c2c38683b499e334a43498d2a99df27cc2758051123533b658a89f499d71f442574ce9988224e2672cce513ed339e27589f299cb13ac2f64c8d93d60a1c0cb85ee9917)) (q (ReplayFast.packedGroup 6 0x148a42cc16510b12cf63058b3c9d1f279c2668e8f022d385e2d98e169d1f3a3c0f34e918d823a3e09b891a9d1b0a346bf4a4382b6290a66fc9ed13ea26ac746841f13ee337a746c9ed13ea26ac47a8cdf99be27c2745c08d1ce13a260ad83bc9d0f32fc0ea4e8593a60762741c18f07493a0640687668de71d8435986f29cff0a5473a48b580a222d212cc25913e139f614988da8d0f2e3c3438b8c959f2b3c4f84d8585be3302179c2f311c1337e4fa895f19bd155e2ab8d84854719a415184e89a271564689411b82360452689c2dd1a251be614986f89cf7064c1d2804f0bdd07a60f483bc8b730a4c2dc449b93ea253c45b8690892b126c24a8a029cf30a4c2f741938336064a6bfc167098111262248afd1a9911ee4fb854d08f514fe4f38051052635fa24cc53f02ba12642434a4383d2290a357c9f50d5e243c46f4e778d5e1eaa192c135027a0c922a4c54914052ca64fb854d16511e4e1fe84e513ee1e4c27c44e99212242c2744e758a923612739c05300a2199a725c9ab1c9539c62a78165044139be2a78d1296bf153c5af4c5f8ec2350c3a7479393ee013c024854d05ba2f7423d87930b5e317a224cc9908923832734c0231cd139b64fb854d17b939ae09a813d064135fe4f383fb1afd39a609f87c68327064c1d24e6787de0f42177c94d115a0bba732c7630e9d398e63585449cc31f546f9c84b1be5397e4f285cb0ce618fa72ec7c1082e30fa5fdcbfb1251396e22783ff19e1396670984889caf1d8c3ac4e5583fa1c1c28f4e4f9c9e27b2309c61314c920f616f883d072137e60568df89ca71eac12b495992b224244714c51815e3142728cca51a411a36100868c9c9f185c3b182ec8b2f09fc2cb4ad38f322cca423c84715a529de53b8a750769184e3098847106939362a88bee9c970ed453b89fb8d561a422d1c55103fe27ea2b2c5650b45351e2a88d469c932e3c33f8b8c9c8f279444585c717cd11d623a846d0a3d38ce537852088ef27b4381876308ed37e613b81811bf138c64c585609c5f34dc6424e2d86c617525a6c9ef03022d32715cd731b0d16ee10085ba8107020c62645bb852616ea714c83f0b612f76009800f17b9334e66989e48fc3080c00987e0801b004c00a800c96b705dc0c58b5a9c0705cc70146a5918e1c0c3524aef93b62bba713c4c315dd2e1e4ed8b869c4b130c5c34e138f62163a2b2c7b10ac927f61b289fc990b0d946ae4b83970612ca2a2cc850a89383660f837c90a321444f24d199c1a279262fc8951a3130961e485f918492cde59b89e4930b26144fb4b99835a317a5acc39b0ab20cfc1f7808705ba0e4a0bdc17702f517060bb8b9884af17044f2423f847e095a2fdc5fb13ed2bde5ac89ea903b207457b451180a614425c8ce131721385e3628e169c47212c6a7893a9c431c44425489d972a226444e4e1f85960ae270ec77904ee1d3a70dc18302fe0e924e7c9cf172106a64f38b4b035138661108093045129fe6278a7e97cf2f9c4f2473d912a34b2399cc6118c61cf43994e179a9e32dc1da4c878b8a321a70ac6bf1051384e61d89ce9c231f4444a88709ac727bc2c181fb1ac537266e48aa09c1f06f450b81ba9a6b024433548bd917a0df22d8cd350b6137264a686e50dce353c6e4416393d6300457d81629b7f36fc1c8488d92a21dec4464e0d8f56190a705c7d1116e2cba6ddcb8f171a36ec09643e587ca280a701c17905c537e61478270849b09342e94b7793ea26ac5bb4df38d8a23426f5c6750b8113ee27d89e6927f2534456893e858f01ec1634de7837e20c43484d7f9afe279a5b8cc6118c608ce1198b709bbf0a4c4894dd5972208c44b4451580a614526dccbed13d227ac6008afb1b71372637789409b8f21dc5fc4dc5867e11441c84c83990615126e1cdf502b237da6e0cce713d536fe67e8c1980ca30626a6cc1d06f92a8649d8aa1126d0d5e1ab8d4c9a8f0d746a34c318b5e30c41d24d339a6616c26dec32d080d13ee14984fa9b77101433f44e989d229926dcc5610d7d36de049809f180936d601f892893f7057c465489d913a27ea6d9c6bf188936c60438ab89b5f1afc44c4dad867e20162f587c68f8334a469587c1100a2812466c8cd0c95084e69985b11ab108461088213070d36ae4048c66923324642d84da98c8a26326d3c7af1a89368e1528e351b451f1e1c8838d059e1f1a5c5cc7f17152e8e1c88cfd1745369616a83869b4737b46d0cdff1b3f2dbc0794d9d915a2cba3fac5cb0fe9294645b8a509b2310cc65f46bd9b2227d2352c6a50d7a34fa6c8c9ab15952cce59983a49aff023c5144d2d90ee1f444384d118c3a327a67ac9f519b71ebc4a689ab0d21336667f816296ef2ddc4fa4cb9907e267a65bc7a5144132c63bb8926989b28a44f34c378fa2250a11bcc61046e318a61ac9ef0dbe1c1c3a742eb93d2173c4aa82ea95cb27bc0618ae48b6b0d542da47338e662812619c9b314092ef64f786df0e9d2e064568a5096ff07f45bec1fb0e9d11de30b89ab08ed2dde5688aca96e72e245a9ca0f054a2d4a5b8c2370779246668a8d0b1a3a2ce244dc89b12312d4e6f68dd71bfe37a465c80f2968f27d40cf81ad0d622d4a59bc5c712fd2cce2d787e2939b273432549fb99c21b444fd4b2d8da22cb2583cc2916a22d1a56dc6d115b5267e670899e93fb) (ReplayFast.packedGroup 6 0x11f44f48b5913a53b5e76b830313e53b5e51b82fd13e53b564398da89da70c044f94ed18bd60e3a6d4c85d1b513b3e46189f69d9b0ca402c891a836b06d44f44ecb93ea22bc4cd8ac098bf27bc36f8c5e932b317c4f7498f932a263a764c91b098204840538c669a5f07545458d2e9d8f27cc1938a1b06511dfe3bf8926809b0fdc026471593d225542e786308e271c5438982568d4f27a42eb89550d4d0ebe3168370874f35ec1d383ae9d8b06144f44ec193e60c047604ec3809217a23f3c9eb051e1f9a760c4e519813afe4f486a78d4e2d2275dc9e707ee01445d64a7d94fa1fda66bc9d3077a335c2f44eb98faa212c55647f5878a1a4c3fa4eb793d6065c27282871d111cf6406873c96072c0c4fb4e898d8e07540248e889517075402b84c08ba71d3454585d29d5b3ab449d4ea39d1a3a0e51e81ce9bcf0e6c1ba4ddf87fa0fbc46a4caf916e362a654c9f50d66266c1854c8193da1c1c4f686b30ec232a261acc8107491a3603d868c975f297c5d74c0793ce0fec48a4bcd8d66266c4704b3393ee287c581c2d119c92bd636f8af4952f35cc5048a0b141e285472c89cd16de28866ff8ded054a31cc4c2c69d1b0d25d600b80110b5e15441c348558612266c160484d909a215450248dd8f4e2882452c9e510fe2b32006c00d03eb27a42c081f48fa71d8461a46fd8bde075402b8b02892b26145c5431982b60754078822a83df07bc0e741f38e0e07ca006c00d13d9089603286fc820b0e5c603400d801a27ca07bc6b3195d00364f58c0f166618b42c0857f14e203dc006831912f620b4417810513e212544f7870713ce28c43b2884b0c3e174c43988f50f0a08944fa449593de1c1c23dc84b0e9d0c6607b82c78afe020a117ceb509ca06146da88050bd60c6460288db011a23da112c6491d7504161fd82c6810723544f8400d94e215fc2c085730ad214640828b33181e1434411847b13ee139431689ef0e0e003403fc84913e100364f3800d00fe058454b89f5129220c44cd808307da089458a408393ce0144041400d93ce003427c422592ea2374112822f092911ee4f787070f2503de2c089ef0e0e03dc23d879386d227d227cc8f71d0511ee28c8c0f01ee27dc44a89e700a20ff42728e6d1d6e13e2041c293010503de1fe84e51666145c28685190b0215fc53889f10fa625ec5e68ea31bce36c43bc88c30f2639b423d88a511020ff44fb879305ba03f447b8d0700ce03da3e9c3fd181e2ccc2c085170a1a14645388ea307fa13940c2862d13de1c1c5188897112236c43bc87650fa627bc3b08779030a18b4734803d03be27d40dc899b1bbd3a8e60789e7058f041428b850d0a323a8c006807f11ee0b1a75bc00d11ed1f4e0ed847b13ea19244cd8ccb11c61dbc3e94ddf8ede377a734c3fd1009379e09f8135164536c6272818513de1c1c32e8eb5051a39a46da83bd1b6e36c26dac1db1d71303e2c089ef0e0e15fc4f28e65179a20b4417884a979b24944f787071cca24d44344b3390be261c4f9885f13d6220408285170a0e15a42b98cf906e202641bc807b00fe2c4e0f283a5009e13940c286c6930f2794492c87f13e1217e2c0885f105a27bc383882f13d6205c4f985170a0e15a42b9898717be07944258924930f27bc4f2898390963992492c9eb09ca06142e9828d03aa3ad40ad85ea90bf15fc4348c40801b022c00642c781522c4c16383a4820b29c408284dc8fa720c435981bc89bb005c0088015166627ca1b4c99b1bcd04162c089ed0a2e141c286857f0ad215cc5388103020a27c44fa84dd13da27d44f882bb020a040c2c085170a1a15fc1b4898713e5137626e839b13e6266c4f787070fa621240438c048fa7279c75b44dd93ea266c4f882bb020a040c31689ef0e0e0f7426e82bb020618b41ee89f10fa227ac4f984e51b6a303a26ec85f0fa627cc1fd89831bce27dc49284dd179a0ef23e9c9e716462354435897b105e1f4c1da86ab1d7b25346574db593e20e541cc89ef0e0e27d40c2894d13a6266c4578caf10621aac3598ebd1b6a132c3ca887f13ca09f46ef8ebf077936d64f88869125217e42e3820f13ca38746da4ebd93de06f4707877913ca1d3c43f8ebc9d7f056c55a4de790462f0a6dacdb51bcd3af6366884a9d7727d44cd8d44854f09f41534987930e266c4f787071d6f260c4118bc31d6e27da4c3c9e710922c8c4c38c05012227ac0c289d309ca1b1c0248e73077a0a3475cc15b03a93ade1fd8cef13d53ad64f5818509ca269217ac2ad05ea0f1273ec9eb09ca014473e4eb38aa22e92758c9f10f5e19064f8894d0c813abe2fb8ead954a24e2755c54d143e0442754c42d0fc53a9e04e807307191d4e4f782770ea53a963e8811d10d6279403e885e9d0f27ac0c08e8688932e4c4f58c011812112208ec7d102393a8e00f8019010a17ac1c64ea193ca185c43d85de97e711145f94e9f953a0ed2026c9e7074a23cc0268bac9d3b0b7467e4da79b4e27d274dc7db084627c24c2cb75172630246a68a7e884327dc16d84211309127624e8cca98a30f646284e99929e24e26efc9e903be00f46f349cf989e273a044c9e70112377a707ce0f13d12bfe60289f283d3304c60a89eb15fe07a2465c15b1195384643f88231c213a5e2f58bde934b077c02486c690f321e44d24e959a9e05ec1da4e938a9e)))) (q (q (q (ReplayFast.packedGroup 6 0x330a6d0c2371dcd2a1e6f68a111b411bf654386ea884327ac4fb816509be108404381930df92b564f5819b00962b52775c6d510d53ba64f58a2d14350e4e1a185eb07251a0e2a686829dcf0b241f58d6907793b960b986d50db91c0638089f28dd323143744ee38fa23b8a50dc9eb03aa286c0eb4ee38dbe3ab2770c9ef03fa2cac3a74edf905a20bc2fc85d719553b760fe87070ba91b2636483eb074d3b6e697815d07793b665e2896a990f16cc6434eb991ee215a754c309199533be4f983fb05ba33ba74fcde311da379274dcd750efa2692744c9eb03060a4c02588d29cf70d2c2bf88549cf327d4359894f06152b6e6ac8d731412282c5078a2115b501ce0398ab89ccb11cc26040f781ee27d2719c167184d2a7634e8d828dbb1b7454e4e219c661492676c30919d9344e4f38551011e0a4c3e289151d4e0ef2688c9e9154e1bb266bc7070ec62962628c34b18a10766149805103b12cfe304825694fb27ac26f8b3e8ff727c453e87fa87e30fc424b45498a82152265ec1ff040223da65bc74f0cba27ac1468051098211140c389e89947081c0d68b211c92279a5eecceb1da6205c4f9842f085a2afc28d800d1bbe2c7a285c9e5007e142a5e6ccd713d12ede4fa8bb70d2226ac4f641eb985e07aa3fac7f513e12eee74489ea975f1b5474f45959cf627aa026c04d13cd12562ca849484b309644f446f98df227aa5b3c34b0afe147a353c18b0d4d2d6e0b98eb8964f2cac5d74ae1979a27d256ace7913d526964d289ea956b36d44f54a4386023a6a4b5c8b111b925662758d12901f290c4f547e19cca27ba2cbc3e10b2d1ea64ac89f48dd3203c65b468d885207fc5b346818d02147a2e9c5d313dd0d461a8868c8cef0d6c754430586062b820c7c305031d14064098d108973003c3f043a7874e35e21f2c3e51b8911f637389ed1096350c304853686d7007400c81e8862f27bc18ac7071cc900be01789f0842327ac0c08b4083d71b9c42586e508d61ea20bec28d044105c64178a3e805f27ac1df83cd005e05b64f3808f0526244c25c402f9dae3b4c4f583bf076e0f2c1e183cd0fb600bc1b5802f1dae27ac1e583cd0fb6230c42e89f308fa3b4c3ed802f11862bd44f48ed713d60efc1db83cb07860f3417e83030dd20e940f582fd06061ba41d2847d1da61f6c01788c315ea27a44f583bf0786384433b816d14be03b4077807d13da1c1c3b18bbb037e274c516817c82db1f6c1e183b7077e3b4c017847d06060bf437483a50cee38441ed821110c605c43ed88c315ea27ac4fa84231b3a253459889310dce05b41bb838f0c5a0b7c47188bf11ce32f2108cd270bf23b6a0f5c9e503d6084441189b913ea108c46e89311c422c52108c7db11862bd44f489e5062e03ec4f5815f04220c5404e8ea70aba27b4651850106e908464618af513d227ac558838f145a27b43838a31042121764f78d1b164e060456a436b8aa227d429288ad129a0c2442e8af51b3a2ac475689e913e61df44b286e50dce35d41b589c10f250dae3c9899113da2bc41b58bc5112a1cf437389f5115a2374438884b1a8621cc43e8c9b1462297c3248a05199635144d9871d0c5a32cc1ce837686d727ac0af89e9134a0c24402801f062a0e3c1b5836d02d921764f78b271a351e4e4f6849f951a2294565431793d6057c3ed88c315ea27a403e89ed0e0e28c418a879313da230c57a89e9156227ac1c78a2d04230844584431593d60c5c18a82cf13a625aa108c70713d6057c1ed862f11863ab44a086e70efa17e40ea896b0aa20a3452c8053070e1d9455588911b5105f6167838e82e3230c4fa84231b3a26643738da711ce23a45ad8cbc82db27a44f589a513ea057c51685eb03aa25ac0a383171c1e08440be849f02da351455a862d02e20dc233bc87f07b6217444886771a4e17e42e3863f179d217642e8e1111862bd44f489eb0ebe2f743be89a513da1c1c52c85511b6a20125eece0b13e9217643f862f11862ac45e78e5f17ba19c44f6885d15952f7643f83db0c5e18fc2e385f913da230c383885d111a36a2317c89712ca18ba558c96315611ba623e8ed30fb600bc4618af513d23b5c4f583bf07960f0c1e682391dae0f3404683c312da004c18182fd08fa3b4c3ed802f00f3230c57a89e913d60efc37286e70bf22c744c880790aa227944f68d271c221d8c082835714b21ba211cc93704721df414389c1134a36d44f28e111313154440246e993a60c54744447d9da61f6c017831b91862bd44f48ed713d60f340c0817f1aea27cc5788239963a26443a78bcf13c900be76b8ed313d60f2c1e183cd0fb627dc0178239063627bc37489eb1da627dc01787db079a0f0c1e58ed704723b6218dc7db03323b6211cc5590a3e10ac4fa894d127203f6374870c805f27dc2ac8ed71da627ac1df83cb07860f343ed8d1b08fa00bc07e847d13d627dc0b285590636233c4fa894d1b8222fc3d382df12b627cc0248b5902b208e44f6431b93d60f2c1e68ed31dae346c23e8edd13ee15643ed8edf076a0f544f9831b15e22f7207ec51f0a4a287c21589f5129a24e437286e70ab2023407e896d13220dac4f28989178a349a76fc6e51db13b763ed8edb8dce3b6621189f488fb0f2c76b89eb079a346c76983bf0fb627ac4fb81650ab227cc42282dd09d610ac190896b15ea) (ReplayFast.packedGroup 6 0x30c4338725105a212c4f98c2d0ee50ca64f387ab065227c2254c9e5016a02e405888670e4a20b442587730f3111be23684730982014c3344329885625346ce8943096e33243a489ba85cf1f4417742b38a1e0b9c4f9877d13d627d412f82510566006400e80491dfa17a44f489f1044a253c77184bf0e510ace17389f311d625944fa89eb08560d7c15989e506520d1c417882d1096056c40289ed1b5a0fec3838c591cae279c64a8783104d0ca62158f46856727d405c82b305ce27ac05387a1021e04cc0ad85eb17be1422159c999102e0aca173c9f30efa27d4486890f13d6097c12d82511e561304632802d13ce143c33487ab13ca02c43a08e730f9503c607889f0856712a458a40f18566108c21589f50cce108c21582b313d60d7c06280f1014e11cc6338f130c562404090877d0aba27cc1f7815b05cd03c621182b304be0944078877d1e563cd428780c3065103c61af825f04b60944315846d08de0754545822b13e603c46d64667823a187c46a87d1117e2794439887d105e02b406582ef1096279c480896312ee19143c187590eb627b2173cecd1b590ace21189f504be096c1288a8305ce199c3ee89f1023a030c49889e713ea25340b3842b11c2238c15b82b30f5a1e9c3d5866900a6130425b8e2311a2250479b87490fbe263e12e866a8fbb199c05c8f208ccf108c54182e7085627d412f825b04a2279405687dd0cce1d244c789f08ccf059c4fa866700a6130425b8a439c1627c24c7c94d186d0b9e0b389f504be096c128877d12c625946328f2b098200b417389e501622a8c3a0c7490f323c9a173c1670cd2279c4c78a430e8e1d0478d822b1a5e103c17387aa9487059c551432984b6094412f835f13ea146c55189f307de07543a48a431e3608ac0788d2f0f8e0b3c1944aa38cce1f2a334c6690cda02440be4a838846143a194cc190651108e21189ea8d2b20c434a8aa311bd29564fa88af0f5a24c4541489d987629fc44e442393e2108c4f48bb913ea098c3e8811d195a21ac4f2887310fa02b406589e713ee2e044b1896513da27d445689e90dbe333c65086b314e61fac3c18ca688472ee44f989f504c6096c53088bf0aa208be131835f04b62984656852b0a5e14cc12889f511ea22bc598855711aa20bc12f87d1023a212c21189e5016a02c47a28efd045e20142f5885714aa0fa41c58edb186a32fc04387a105762eea530cba914c21a025dcc9f313ea098c12d89f1129a23d42da8bb913da2d1c47a80c313ce02e44f289ed03421eac7ac89e510fe2b344f64f599e2235125dcc25b04c616d45dc4d4593ea22b453283c50f5a35127a2c15b03b6286a78dc0870442154276dc15f144a06ac0ea48759d9619c4788482790ea21aa1afc9ed104e279405c89f51db627dc05689e7112a0d7c43387d70fb2350c1b48f4486bf3c6c131825b06bd3d262e18aca9db7209c06589e4981705945458b5f1ce2024c76d48279eb2279c44a89eb1e920594413825f04b609444f9855909d608841148d9b0122024c6978053081e302a7acc0c31eaf3c1c4f8435f90460d7a788c7631e21366e6cd89ea94d71da45354e338f5a1fea376c6ed13d130b66168e328343081c0d08aca9eab27dc48788ad12013d4e02889eb02c2366e27584c0904f096c1318f1b1b36279405c80ad13ce3c7c0d6819f1046209c29085d5061227dc4f68f51959627c27a7c6e71789366e5e78d9b13ea1ac44f64d9b9e92366c7a48f1b04c6096c7a689f51e9224c4104819f04b609442a782290e6e3d2a7a6c54f0d013d2e4f687070e593d264fa89f7115a3d144dc88231e8f07cc4f64f459e363d0e131825b1e8315443404f3f8576387a76cc3b50daa3b6279ec7ad07893cee4e989e8819f10ac25680ce9e73029c2604f078fa23c1a79bc74311a13bd63ed8ef49e6b1df45454f3389e2125a798c84b1e493cbe4f98d15089e27e278dc9ed1e3627aa795c0531e531df42604f1b9e5210ac78d874b13ea3cac6a1877113e13cb64718a8511bd3cae794825104b63c6c1e48f1713ee1d2c4fa8f268daf1ac439a86d6953721ac54d88689e533c6c3828703085e10b46338c4b0f42279c4f288951dd627c2791c6b30ded3bae43f8eea9e3727d478d89e5016a02e405680b10f32287c4fb8f231e4f27c4792c7d1129a3ab2791c9e70dca1b9c5e28f1f8ece27c278dcf1b1e3e3c8608e89f09e3f3c6c54d8f0113e13c7611082290126274a78dc0c313ce225477d8f1b018a031c50f4f1b93ee3c6c37286e7185e2f1469389f09e37310406280c70f3227d47568b049377014c334489b93761e144b2889a8ceb19d44fa4d7f9afe316233ac6710ce619d44d08aca9e3328144d08ac098cb1df46324f17943e01ac7384d7b909a35ea6d6c3ef1b593c56697822a9e2704ac01883a4914735a445182c88beb222c2fa4f118c22095a787c61107893c364f48aa71e17257c3598b489adf279c0228d6e9e1325547714f0790fe3c0454d886a9e0b17e45e94f0384c6096c615489d8a8a2272780c7d117a53bfe0f28bba9dfb27ac0ef8ec29d7f27a436c8ebe9df7182464d46ed8b9e1bb277cc3ef13e53bde2e38c909deb36744f84ef38fb216fa46cc95f11b10b9e15b82e68d9727bc36f86ca9bcf01f46f342e785ce1cb2778c7d108453bbe3598d109ddb09ec1384ee782be)) (q (ReplayFast.packedGroup 6 0x27d45e789f113da21fc4a68e5f0781108e2a68d07006210a4781403187fa0e940188422970f27ac7a98c4a8ccf199c47a89ea8bdb25d451b413b93d627dc25a85ed0276302a57fcd7b1af12aae45781f293c3278468a8d2095530144272891a95470aec4c745af874a16bc6d2497587f6023c16a897495232dd42b04a8382ca366a4ddc07d07560f7c1bb499993d605945e5498f8046007474b490d93ea1eb4486889c92ef07ec32e413193d6012c7448293011e04c2483c38705be29da471cc091a99227679689f490eb0d2c62a48278afe16d240dc02f15511f7e49c8ead19691f7640d835510d11f2e0fd8b4c8f6715d473f47a399ba27d23c9c57f146e16d23b9c9f10b9e324a3b5c9f709d639b2338c9f10fa227a44f889550ce11d0e3d987a31ac11d0662d8c6e8d2b15341a181108c5727cc16e854d0c5519ee1a18eaa8ce327944f8887f0b9e0bac12c8a908ccf27dc3338dc08cd313ac4f5409f8126027c1c6466786be27dc03283fd13e60b742ac862b9a0e10a450f8f13084700b448d415793e60b744f58ec709d6055c76683bd078f27ac011815d1e290e2e34a89f4853f0fa41ca838e845f0c0477a4065845e108c4fa829f115e27ac03282df06be097c12d825113e60e2c1f783cd078e310476381571b1613945f485eb0736056c78a44a9867e3b421c5c29f045e108c4fa88af00ca27c44af88d505f220bc17388e915c227b2117c9e9053e108c4f5806505be0d7c12f825113e63d142a884a90c563ad41a185eb071601ac4f8855100ca020c17c811d045e279405a87988c57108c14f80650952020c032829f13ea0be4417884b0ab73bc44f844a993d627cc1af825104be27a47a289f5115e0b7c1f78355071e27c42f58b311df90f1e1f783c7071d0f0643a89e4853f094412f826300ca108c1e089e5017202b44f9825b016a02c425489f113ea22b44f58f091e4a1f4446a8b3113d21d243a587430dca1b9c1a1886b05f23bf41da83e3053e0a744f68b110cd6156c157867a89531e6453043c1895227b41e089e70686108c131825b17521544217842d0a4a1e84237c30908dd13fe30b864688df127c4f843c1868627d421183c10efa0ca21e0c46f07823c82237c26317510f06131825b0d3627ac03282df06be098c12f825109fe14cc1f883c1072233f41cb81e5177627ca211c42313d611b647a89f2884727dc236406580ca27dc211846d93d6096c1288f17161a27ca1d0c7ab1e210ade2368e64845727ac4f984e504be09440248a8b11b63c4c4f589f309ca006400e80491d6e089439440f193d627cc1fd805112363ce4789406580ca279c05680c30ccd01964fa825b04a2019411580f1070a1e0c2748551044233cc69a422b80ca18ac21189f504be096c128822b0efa3cac260802d0b6e15443cc822115561d24793422b93d6108c215825f04b60944483846d098200b478b40f193ea03c4211806504560ca412f825b04a212dc260802d0b6e1e62032c55113ea18ac211847302ce1dac3be835f04a227cc4b2842b1202029c078825f00ca03c4790406593ca02d405680b10b5e3c4c11583a10f0613a433582a30122014c60285e9019a1ca403285ea845725944fa89f102fb1f4453c886a81e318ac21189f504be094406380c50172287c4f286690efa27cc1f7855102fa03c40b380a71eaa3c4c3d58ec900a611ba078c17d01e2096c1aa855118aa0c2433489f304a227d4211842b0c5603140638a1f0172279412f8f2b08de19cc33887ab14ca3d5415b8bf682fb1544334877d04a2096c4fa8423085618ac06280c7143e097c207890d1202059c3a0817d0456021c697474184a219a412f825b13ea108c215862b018603140638a1f121a24040b38f2b0aa22a8a33dc9f5129a139a334c551017227944fa862b084610ac06280f1018e287c483890f121a1eac3b5816704a2096c1af80c313d61e641aa825f18aa19a402981d709821d040488ef9071a27cc278867a8e8302e44f289f5121e24343d580c3085619ac3a4872591a227c233dc53303c918ae078825b0c560d542ae8c55061202e43c989f08c5718ac333c9e51e4118ae05a80f1084602c43cc8e0706be032c6f18b9f17262e0c47c8d8f0aba38d44fa87811aca3744131825f04b60944627862b0efa11244f98c490aae27645ae89f119fe1f447848b87087e0d0c4f48db91aa2149455a8efd0d3a17ac40285330a5e227457f83e91d0e0854630462b93ea02d421180b10f320ca64f882b38fa23672078c9f501e20acc4738329017227c43e888bf0e4a0bba194c2b301e2239c2ae89f5121a243c21189e5065227cc3158f2089d30e8433d84e885470a8c4f3462b8fb62794215825f04a2030c1f789e70f5611bc0298ec9096e27c43e78e6110fe234479b85df0e92263a237c0c306be096c334866d014e11ba194c9e5056603c4473855d084627cc19484a981863c82194c9f5121a243c215825b04a2279c3d58329014e18ac1af87490dca12a2315c94316090ca611086690122014c3358c27065112a6373866b197611be0488daa86531d2455042b393ea03c4486890f13d6108c12f825b04a22a0c15980cb08da11cc4f284c113e601444f387ab08dd0ace620842301e20acc25489f5084603c4159876b02ce310452889e9121a243c12883291882108c07882b304a2) (ReplayFast.packedGroup 6 0x2e4e5ba8b929317262c64c47439db627aa098cbcd13d503663a183b4802b005406c40ab815604c25c3cc0b13d510860468420935f26bc4f247c38f8627da2c2c3010b09216642c89ea8f971f2c4f747b389e21eca28dc33f0a3517d62fa89f096b73c444f2495d934e25724a9c1fb1dc1220e0ba8ee48fa71f4c4f7424b849627c21aec55104020d740c64107851a0244083866e8c87190c4f2477f92a6220c3bf46e98f9e1ba2451c17716b51a9e0bc86a68cd3067c334444d912a2f14438444998ea2dd45c98b8308922e1c7138c83089a228a60ccbc50ecd25ae3e6882112d52fde4e986c6979f27a43b08eee889b30044f589e716f62c842264bcb90e6187a5e3cc0906d635325dcc7d11e092ebe4ec83191c4d2e7e4aa8b998fa224e254fc98b1725228e6248c4511110dae11b836b153e228a5c3c8f9165331244ec43ad875a27a258eccdf1d892c6e4f380851d4e245202cc05907792ba656389e68d132e3c3448b8c955321fc54d46f58dea27a2044c9e707ee0222550c4bb0efa27ac0e78a3d18c9206e4f5828d02ce3a8a201caa913e50a6614c84031e6502264f380510111138e4fa8ebc892f138c24b451b87b2206a011c0230a352a3e4f3805109f5236e0c788da8c370a34143861a8aab155424b44e989d21922388c9eb050e07ec0cb8710950f27ac275816511ae0a4c0288e8295030d0c74b4a679aca110a3e1c54d0f85296e6a88a55935a2a72528c9f5133622bc76583c5151e2e624d7c9f10b9608fc31d410d86aa15fc294405980b2018c0864793802e003c00987990f2524fe0c6800d083e14aa47dc295036d236e1fd85ae91af27ac02884eb133122fe0278b9a8dfb13ac25b46f193ee0b5c67243ad8dfa1bc21d4c3ad075232fa442c9e50c222f1a42cc0510c4d1d7663d8b288b0b16145d346439502190a39bc9e902ee05cc4af85c91a211c464f589f709be04ea366c55d13721a02361c963128e250a334c2090e6d199e3be84df1541175674184c08b83107c7a6452793c233fc5ca451b803a0b3c1c9450f854a2a1a09bc77d09761b1c48d89eb0d8204dc4e944f7912a1f447928d270dca3d3a276c0ad051207ec759808f0aa20fec1678cf702560ef4023c119008e045225bc9f307de13da211cc9113e10f1e4f98ec106020fdc02881370ca90e2e4f982d505fe246a18ccb5d19050b6e4f581811e89092e4a687a70d8508ae4fb841f027506362928a710a45055e51b85d4825321fc36640d989be323c16d848680cb35a416483eb038500b64f689eb13ea04a44fb806507fa0d7c12f8251005a22b44f88f0916620c62016c26304b627d4016824b005a098c195802d025227dc0ab89f513e22534115862d110a1eb44f587d110fe139406c815704be27d44f8894d045618b43d389eb0fa221fc27282510172035406e8b1b0d9a13b4786839b145a0e5c5dd40d9958a3b2c383876313d627d412f825b048e09440c68c810c220ab44f48851106203643d08edb03690cae1a18ba884970c244cd8526845704a44fb815713e21f4443f876313ea07343d1824b0d5608ac3838ecb034218442fc8b1b10a108ae0168f4282af096c131802d14c208ac4f584e502ae019412f835f04560ff412d825117d2033c0e14157865627d44a786df025227dc01689e5015a279c11588af01621f6c52d88f7078e294458d89f112c627ac43e8157135e3d1a0abc3db00ca224444b89f50eba28143c1875914ce057c0ab85c10f4e23a41c543c786562794416882f154e08ac058825114b623dc4f883db175e014c46d432b93d208ac032825f04a20d7c4f584e51dfa0ff4018422b84561df44f58065025227dc1fe835f04be09444f88f09063327a477e8030845727d409489f7065100b601689ea81e330ec574406b9b8e206440a8f3080633d140e1402d86be04a44fb806507fa03c44f4802d1a8e089c272842d006100b61af82cf01e227a4016855104c609440db812913ee01941fe825f04b60d0c292812b044e139475b80cf077a14cc115806b11f5089e78489f081e30d7c03283fd04a2097c7a280f1038500c6217803081e3097c12880f11dfa3ad43be812913ee27d449f89f081e327c436f825f04a227a47a2835f0aa210ac4fa806507fa2cc477e80f08387154407841b789e239d2095c087013e089a078c343100901be7a289ea805b27c401689f50efa12dc705402d80ca00b405d89e70162279403783d5025227dc4fa83fd06be097c12d825113d6033c0788019003a2a2c77e8049177627a4112876906420b7c4a789f110fe22fc52a8aa7025503c61fe8988819f0c644f5402d93e203c409082df163a00b407882cf04be096c12880a7038500b621589f504be091c1288c67074a1e84013802d13ca22fc3e8887f09821b346128167109616b469f80cf036d070e78d8f1482af097c12887110e96340c5d7412b93ca27a43768e7711ad03c6287825f04a203c403283fd06be097c12d82510a3604ac4f380650a360412095ccfd13d63c545dd80a70386056c6df8f13065504a633489eb0ab2108c1af82dd04be096c032825102560ff416e885918ba05944ac80871a5e0f1c0b481291d8d04ae12d835f00ca0ff412f8251026604ac67e815707210f1e67e83c715162e8a211c35f05ba01941fe89eb09d6108c128825f170e279c33380cb13ca))) (q (q (ReplayFast.packedGroup 6 0x66e029828d01aa07f438387030e0a2c241e38af70bde066c38b89f11dd6197c5744717883e15fc71643c7961227cc27289f113ee035438387450e0a1c0c0fe828d0ec6014c2a883431b5606344fa833b030a337475a886507d200c445a89f50676014c14689f319ba21fc36a83c70c9e113410586470e2e184462343c793e60c042bf84e513ce0f1c6c283f718a2274c0d48a76986727d443f8ca70416176432387170c222b2a19ec33d186536ae2b9855696130a340298dab01aa27c43a287030e0a353c4fb8ead161136ae4fa89f315b62b5c4f84da5874a386c0af8f1d03ad321e4f388f301120e9223bc4771c9e321a6cdc30110ad35fe4fa87af1c9535ee1848ac09af3299456583af913a0c241d74d6190ca0b0269ac87f19ed08be4f3808915e2057c4fa8aa1045d33de3e8844c98b327cc1808c588ddf0d7c3a746c1929a1bbc49c405993ce1df45508e910d82056c02c4545989e315c41d854499df15442954ce79ca22cea186cc4f0619324668489fa8dd708ec11686ea984b061c0c0874e964b140470b4adb82ca13ac2ea4ad793d21acc2f849fb984a31ea186cc3b15ae1c52158c2b10619035606a8c4086d7313c62b8e630a8a0dac41dcc3b1b5d1c565c5836b1a751bb66a88ada81ab035432bc9e90ec62ef44f486df0ec627c443f87150b9e25543b98cf704b23c3a19dc9e90d661bb206ac9f10fa2035443d833b046b193c32f865711de136411a433b81aa21ec09e861713e2125c28a858b113e27d43d7894d130634b463e834d067620ec387498393ea26ac40c846b0dde27ea24bc763042e171c67b87e0846b21ec4358871156620544c1413d846a08b465640d581aa04364f88347067e3c0206ac9f10fa21d8c06a888f164a27c41ec83d707760ee41e983b7076604f451e81dd03c20a340298497021a0fc6029882310e2197c5ed410d8a9204344f88a3d051a0fc44fa8c911df637240b28f2a992333bc4f3410d93ee2f6c327863f041631bc019810d10c2113465a8b08892f035459283d707a604f409ac1dd03c2076c0ef85491b5a27ca086c49710ca04d40864bdb851a2be2592c9f10fa227c409e81db03be0354428c88f00a6047454d83fd0cbe344a320c68f16b50fc651e828d00a617ba190ca9b10d60ff440289f2827b0a3402989f119e6341c69a413586ba1e62070c54d083e14a206ac9f113ea03543be8bdb056627dc67340d599f627c4320822d04160a343b180530baa17a409a828d00a633ec2f48d7b13a6103c6bc830913e221fc3b18a2d0baa19041168c6f02be03544f8887f00a6324206ac377161e2144070807b01aa115432f83f110d627cc3ed8c7115a504d609a83091ac2274c20787d113ea21fc3b1855102ca27dc7928acb13e61b9430888510a7e197c22683a3023904d64f88a2d00a60dd41bc809713a604f409a872906420efc1fe811c87e315442bf83f1005e2c944324d7b9af235843204d798ec627c4146805319f617a4516887f06ea0de404b89d3192327cc735832507fa324204bca5f051a014c6f38071012e095c3278c07980e27ca67dc18719f53586184828d00a617541ff822d02ca27dc7a84d079aea33ee0c087e08c831d8c4f88ccf0c8233ec4f8828d00a6341c0c38d358d5a17a44fb877d1a5f0acc4fa4d07851a1f840c086ad13ee340e79289f499f71d8c4f88ccf19e61906516864106ed33de43f828d00a617cc323864f13ce047c056845499e70a3402989f319bb06143134ccf90fe0a340298a5f0be6191c06a80e10c9e1152320c9f110fe18b432089f48413067c0d6820914a133264f58181145a1ab202ccbad00b12cee59d8c368a1f26b452a8d8918d228342874cbb98ea27ac4f48afb117a026e6d98887171501ce04d8072996b1b9449c4b3f8ec62cfa2a0c5410a5e0442658c9f306021c02656c76309fd329e1da8bc50f7229d246cc8d913e929de43f82570c86171c5e2860914ed32964f3828f19f532662b68eec8d2b0c244cd869498cb27bc2c18c6494df003c51b814487430e844f247f7845a1fda240c9f712b629bc2404c9399be0c144f44c918fb60c044354c8f92be269c43e8cb0833b06744f54c8d8a9a3a72642ccf113e130b65a08c2c98f730dc5a0cd151a3928664f886d50bea0ed202bc9eb032e2d0402b8c8c8ddb27a44af86ec91e323c450c4c6f8ba227c2126c1fd051a09325bacb751c1a30045484c6593de030c14782648bab17544f54b8b98762e2c62ecc4f1b5d04e666a813912b5316e4f584c10d8e0a541d489d2944f0c244cd85248f5b27d43d68a2698b3279c1fb89e713e627ac75d8700975f2ebc4f54bcf93d6014414780cc976b353457e898a975f0e6c1cb8efe955737ac4f24995912221cc438498193ce0a4c5da43a383be076c6d6439f93a60e7c1d18cbe916b1b54554438393d2257c1c14853916a39ca379c6f313d1213e39b89948bf72c1c5ae43859302214c42783c4870717245e7436793ee05942fd435987060d9c1ac83850c8a2aaa4c5c98b1c1a3004718495792ae2eba62ac8f9160e2eba018c03113d5311e3ea8f48916722cc6bf4c379a723212616cd3913f9309e65289e0984b32946914b95972a27822a2cc6d0a892e2e6368b8a97072e0c6234b079706312247ccb8311f120a6583882898172c1c44c4bcd960e31125bacb751931) (ReplayFast.packedGroup 6 0x36fc1ea861d0a3600bc2a88b1112363a4414682d51b4908be60c832481e311cc4fb80b701e23c244f440f188e627dc05b89f3115a253402987d11e4a32d410b8187065a2d945c980b708e627dc78488bd160e2bec5f68c01152236cc4448f25042e22b43e8894d196a27cc6a88e0713ca36fc53b8bc517e203c438288ad129a1d9c56486070696297c6bc40f193ce2dec5908df90bde31d422485270d3208bc6c78d151aa22bec24a8e51167638d44fb87811bc6374448686ed0592246407886a0865b22b459883258d8e076c2dc82950aad08be4f389f718a202bc11742f58f5e21dc17a40b7816e0c944f289f3016e1cf429f432593e6337c4f48b1d09ca014c1928e2d095d0c964f98cdf13d2014c43042f5847a08b44a687d10ff902de05b89e90ec2257c35986eb0e6e11cc4fb83430aa2289c3d187a71a860c9421582f4864b15444af868119023b2a17aca2705e902de4f2884f016e0fac0c2805313e6139429f85d90d8e076c0e183e907f221942dc83db064902de4f289f30a7e213c23989e500a602dc217832d0a120c92196c9f70d3614cc4f984e50aa20d0c5138185097e2b2c3638eb50e520ffc0ed89d303860cb440340b793ca06144f98c3318ea213c6e885510686289c05b8d8f08e6378c4fb8b650d0232844a688af168e30ec3ae8cff121a39245f682c9189e20045bc8351011e3b9c46d432593e613942a88343030a1b1c75a81db145a2a046028087011a274c47b832490c31a6c29984e5068606143638eb503b6070c1f4880787f22ba2400c7811aca1a746a88b9311f22e0c4ec8e2516ea2d746418b950d3227fc5058a0f188620a469d8c911ae2361c63982a51bda37fc60586a11232299c61e8dd71bd237ec42088010aca233440389b51362058c4d1484f816e11cc4fb818513ca014c4f984e510c2213c215842d085e237462389e70bb222c63b3882508e921864f2818513e630cc27280b708e6014c427842b085a10bc623883913cd213e23989f714ee3d0241cc89513ee23743e8876711362a6c412887d10e6212c36185d310361e0c19e817d140a24044d088391596211e39c8cb28ebb1d844af86b305e913be3c18abc871729e44ae8648816f27941ec834b08e627dc02989f309ca0c0405b89e5069627cc27283d908e627dc0298a7709dd02de2c283ef1cce13bc1c580b3016e22bc0c98e2d13d21d8435986df0fa632242a3884e89df27cc18083ef1cce1e4c1c58abe88eb350c42583b5146622ca239c47308ea1f444a681650a9e014c1898cb51b1624e427789e9042e061c2ea8b9b13321b1c14a89e7183227cc2dcc1df03860fa46ef88650bf21a6a23ac47313e617044cd8707083e05942a7805308ea1c1c20f81650a9e014c424836913ce1bc42dc829303262a0a23ac75d06862564456893f1222200c299852f19961acc4f482dd09d60a7c23a4563878a158c53d47f78ec21b7c7914717847a1fda37ec92314f51b3609c8bf6862710ac45b8680861726ac3d786e110ee2034567884706250bce4f487610d660ab417942f599960c2c17a447380a600bc23946839c323a12315c4eb1c590bce4fa89e90dbe253c3598e7905e512de38b8dc113d111d654186c703c22922239c6fd13e503f6039886101fa27c43e889f5129a13bc0398053005e12da238c5f910d103f6366834300e6153402989f1023a0ff453581fd0e0e1c1472a86831c4211d4239847113ea3c9429988b1072233f431580fd18b529ae3b1819b00e6014c5358a5913d22b6c4f946cd9eae01cc36689f519a21c143818dbf13e11b361a5819b0ec625dc32e828700e605942a7819b00a60f1c5358e5713d2085c0cc85d5178a0adc23a86cd19da14aa183c799060e2912619c28704ee00b40fd8270895f310425744a9934a12a255dc3d9157e0c0473348b590fe04a43698aba908738545c540739086154438287030e0e07f44f9834313e227dc3b180531a8a13940c689f51bd622c4039857f116a3bac1fe86c7134a076c0e1407390860d0c650842b13e227cc6a289f70e0a1c1c0fe8551031a22c43b189f51bd60c24272870300a62534486819f00e61eac61986c7134a38b40ed8623100922c64fa8f0d1162379a6f5c19d030a0cea6a2c8430e0a1c0c4f989f113ee066c4fa8ad71b822f966a78d9d0efa014c36381db134a15441a1887f1b7e0c86716832080e715444f3853f011e0fec14988cb122a008c320807317ca3512421cdeb03361d8c42185810cb9210e4f889f31bd6066c4fb855110860d0c3b1865d12ee00b414389f504e22a3c56b8a2704ee127a6f5c9f713e227cc3b1819b0cba1f444fa8d9d15ae06047118e2707de014c6f58e569c5b15441d186c69c4f1d8c0cd865d005a33de4f8887f1cae0f1c10b8cf7151d2aae52f8aaa9c4727cc4f889f703361d8c0298f07023a3c2472b83fd0cba27a40cc89f5056637ae1a1855114b23a6c4698804976b30245da4de793d23c343598546845f279c149822e909b21346594207840e0e826dfc8ad1b7e3c926e0c181030e174a46ec7cd104223726dfc217194d0d7e0fd835f138136ae02981e30d8d311e1a884f8833f067c0d68ac095ef2a7c2fd85ef15f627a45f58bcd06d525de0fe897695d3219465f85430a4929de3838368870b1ce41c247178dbe174a2f7cdb30a890f1e38186e51cad)) (q (ReplayFast.packedGroup 6 0x1f4479282b3129a0bd4598830b15621d244b2803108920ff41f4809110d639cc588866b07c617a42738d910cf9041e4f8806513e600b4547850a80cb27cc4f4806513ee23d40b28427020e060c25b8e1b146e0a342db410793d227cc0f5834300ca27dc2a882dd0c5623d4275816509020a7c4fa8473134a05644f884eb134a10ac4fa894d0fa2227449c8cb50c5a1e9c37383b507aa287c0278adb0d8e2e6c14a8865150101964f889f513d201940c38f2480cb07ac34e8d651aa231d445e8bed170a31544fa85fb1906149c34c89ff189e34544a68781115a374460089f30c5614fc1b1834313d22bec71a8e070fa20acc17a8ab112ca19d40328d8f14161a244fa82b312ca22b43e88ab105ea27cc315853f00ca17b43998d8f1e4a1b9c4f48e9b03d6354463a88bd17da2e1462a85fb1906149c34c8c4f1a2a25343c08dd118020d8c1a1855115f638d47038763023a188c0828031015629645bc8d431c621e9c04d889d19ce3a7c61d8a971b5e041a344cb651522026c6738d711b0e31cc1528b2d142230f46cf84431bfe24643758dec820f3564350891880cb18ac4f9853f13ea22b44a682f50fa22ac415989650cea3c9437389e91d3632d459881eb0d3a35946a88c75117a2fb45c28c550bf6320c293869913fe313c68a890d1ba230041b183430aa211cc57d8e351c0e0fbc0178e2d1b5a0194018813700a610145bc8e310136339c6b88d87141a1a2414687630f761eac52c8863020e1c14483468996ca2e4448c844318d20a945968b8913461a1e61d8cd88ceb1a1c4fa8b8f171a328c34486851e3117b6448887310d502ae2a88051052625d405583510bda3692315cc7506c607ac1a1869d1aa22fb45c289e915f627cc7038d6513ca2d8c3b18b750cea27dc6f288f50ed634f44fa8dd1084e279c5bc8c1716aa026c57b8c4f18aa309c34c89ff068613ac63a855108e638d43158dc30092269456d8187051a1d32315c3431a7a2de416e869d0aa22bec6b28c011722342c4fd8d711b0e28345078d9f1bfe37b41528c731b1e0fbc1ab804f030618aa33ac9f10cea142a375cde3172234f45bc4207835a081a285ca8d13ea142c792467593e21f444f48675030e340a33ac9f30686279c1fd89e91c9a28b42a8808f0f8a0a4c2398bbb0efa36744fa46678aa2080410c85ae853701bc1cf8a1a83d727cc0f5828703f60a6c24fc9f711ea3a2c5868a1e873f077c1cf429b8cce07ac4f489f113ea26ac0358ab3093d07ae1a189e913e607ac4fb88f509d60b740b289f5085612044d589f113ea1f444a68b2f1b4e19a449c8e9b191a05620f5c66713ea27c414d89ab115a1f44159894d1b4e3c945588cb512ca23a448586e703d611ac3828995146228121cfc39f0f8d19a61fe83ef087d199e4f9853f13ca1d8c547802d0bc3279c4ba808f05260fec02889e91d4206a46b783430bb3279c04782930aa21f1468989d302b6232c68b81fd1c362efa285c9e513ea22b424f87d1129a367443f8acd05ea2a14558896514ca19d446f8b3f0f4e212a254c7030dca1f821b1c36313d21b7c2544473810e0e6c60243638e0e0d8c3b18c250a160d8c66b84730b730cfc4f983ef00de2622285c47313e6006c285855b897e0e24767450b93e6006c239838913ee3a6c4f88d2e897f26943be872488e711cc254c9f50ab511ce1b183b18dca1b9c1c9cbb913e105c637286e70bf201bc383803108920ff4048886702e230ba1c4c3ef09d60b74254436393ea156c4f289f106c60e2437386e5118627cc29f85f90fa218bc55889950a7e1c1c5598a3113ea0bd46d4438993e60fbc183436393e2061c37386e513e6279429f87070bf21f446ef829911aa21a444b887d060e230c5588da90eb628c452c82db03860c2e4d28b3113e90c1e0c389f711ea13ac16e8559134a0e240e1808d117e287a14cc891179503c6631866918c102de05b81fd01e207ec4f4824d8ec22ef2078c9f301e2139405b8cbd030a07fc1008a4b049a22b44f2805305320c141b18307146e310442a8d9b13e21dbc3638325036206bc404830b07b23cfc4e983ff19a62b043168716853327cc07884e5030a02dc0ff820103f6292c12688ad03fa279402989f11d6a1b1c19281db08920da446e82991162085c2ec8a3315b620e214cc9e70526063c14c8c4d069e1e641f68d60865b32fc43289d300fa0ec41ba40f193e2253405b8a4b13e6093445689e500a61f4415980f116623c9465a8e9b030e1b1c0ed8325065a0c1451b83ef05aa0e4a196c8ad16620c940c386c703b63a6c525853f18321122192c2190436175217ac87d12b909364fb80b713ca014c4f887d1065a292c1008165049a085c372818713e613ac54189a51736086422482f518310936126832488930d0c1fcc5eb18090cb64fb89e7150e27ca192c0530cce175217ac305143e1bc451b429b8eca252c43c423b929e1fda05bc0b713e108be01689c08197032c4e040f1842e32aa05bc0f108e627dc05b894d10ee3c243e88f25042e0bd428885e10536142c5fd40f193e6279429f80b701e208ec4a6822d0fee27a423989f71e4a061c10b87d1115a32d44f98b3100a608bc05b80f10476253411687f708e627dc4f48f25030e22b44f98b3113ca014c71689f307de08ec4a6822d0fee27a418288ad0fa232d45988053112a) (ReplayFast.packedGroup 6 0x16b42b182e91995076600a81d900ca16144f941d993ea27c44f28ad703b206844f889e50b9e005403284df13ea068411d81e3042107664f289f5034227c44af81d913361c1c359876113ee22bc111821913ed088e1858609167e088c3984219802a01940d081d90e0e065c53989f3051a00b40db8c5883b300540a28355175106862368169034227a40dbc01503f627cc4f88015028a27d4117894d114a0f020d0c16902e3310407089f113ca21fc4f989f113ea266c4f38015005a253465281a1158a05c20b4c145002a0caa0a2c01500ca1602083c6df0ce103563b0870710fe22d423880d5110500be24a8d08802b019400a814502ca137c20f87c313e5005600a87d313e227cc0328107002a1c1c017824d146227a44fa829b115e266c1a181b70c5e253414c838b11c220c4032814509be27a40c289a505ba0a7c2ac8107083e23ec237868d06c605a414284990f2a08620dbc01500ca0032017c9e913e600ba05bc073016d051600a87d313e227a44fa89f3005e019400a870713ee041c1268a310536378c00681d916f20514417882d1b1e37444f882f5115e266c5f689e919fe31d431782990fa22534177884b168e24344b183171c921ccc5b28c4f187620020a2c065020e27cc00a89f7049a27c44f48707146227d4017899b115e0d0c2a8847309ca0bd40c2835911aa22440828da90716274c3d48ccb0c5a1e9c41886771c1e1f444b184ad0d8e0bbc537804f07aa2b4a017c343020e0f6418283ef005e00542a8847300ca13940c2800d08de1ecc73380b3036e269417b879919de070c14284c70a5e051426582d507c90a6e457881705361ebc1ac876f188222744ca838a853700345ee84af1b3627ca126c10701c314fc4f94015870600540708065083e0d0c76e824c802b27c403283430706107c2a684df01c2005414d846c802b03844fa86b30ec201942b4857307c60d0c1c18165083e153426f810714b2200c5458a7d03ca12442828bdf093a0aec0818011002a3494580449d840207fc032859513e512464fa8b8702763a4c16988ad0612127473743e380ca038466f89f2870703844f889f7068615443b0806513e613945de829b93ea257c359876103fa1c0c382818d0daa0c243d187a71a862a9c36e83830b9206146d586f6843327a40c282dd12b23ad4239829f0922274c1de80eb1c1d0386032829b083e27a44f883e301c20f8c03289e90536107c62089f3043223d2070cc2b068607fc10080e10a5e27cc032810708de0d0c20f82dd11f63ae414f84cb14920d8a249c91111390f8e4f98065053627a40c283e303ba0a1453e43e38686019414d841f12b20b7414f854d08e615a42b984df0922124c24c83e2892727a4240ceb507790f8e2498a0282d315341a18473083e256422483bd011a05a40a088f70d52013c618436393ea019420f88f512b22444456834305ba0a7c0838165030a253453e8ee9113a21945d54333883e005c53781ff10623aa4749429b93e6019408389e905360d8c2378afb1c6a23ec0ec8b7907c6363c63a8bed170a262c2fd8c83189e33fc4fb89f51ba2378c19943e3820e01942a88343030a0fbc182879305ee2aec33383e288df13442cb41d98aa20d0c0738975145a07621f1c42d104d0d8e032857f1b1e15a42b9829b13ee27d46e88de317da2e144f48afb1c6a041c63a8cff18762e0c4f98c4f06c62de44c58b5d19060cca0ecc4e5030a076462343338f02345434e8d651aa231d45f68b8511f230ec5c189d91c4a2e5434c89ff141630047188cbb1b5e34246488d1d1ae2361c6398b53187a110c6998919066630e46ea43638b4625d462341d982be076207ec0fd016d0a6e4f989f10fa20d8c47d80650aa227c443b89f713d2041c33487dd04320f8c1ff842b13e221dc4fa87af13d20614758894d095a336c01f8831176e06d40ed827f073d08664f888770fba19a4032855113ea1ebc4d58185020e253428f87a3197a1aac42b83e309a20ffc0db83c91926355a0dbc20103fe154433385af036e086410d829a87c72ddc4f8436380ca041c4fb89f30aa227c443b85690ae627d43d789e9030a1f444568eb1129a2b4425886690fba00fc5db86bd03b60ffc1cf430b93ea1acc4cd876312be1cdc75f89bc85ef0cfc1f78eb500de2012083c9f3020e0194157c9f7083e23d2083c10713e5088e157825483d708cc11141718c8229420a3c4e513ce01441fd8293019a189c4c0805f1009041e0328107068627943b186cb028e1f4c0fe855113ea0634359894f115a2e0418488e112ca1dfc34582f713e1041e03289e9030a13944f287630952041c383865d0fc20a343738efd0bf227d44cd8b150aba01bc6d68170820f27a40328eb513ca1d8c1a1810713ca0d0c4f481eb07de188c4f841eb80ca3ad42a8818513ca1d8c018828d12ee12f423741478fae1f640f54145874a1e640a3814483d724d46a187e0820f15444f38a8f00a20fec149897516361762032c9f300ca041c0acc76b13ee23d414381fb084e2c3474583a480cb041c4fb89f300ca23d40b289f50856253c36f8cab0fbe1f5c62f4107844e01964f4806503020a1c2a889f305b6056408389f082b327dc47a84eb161a287c4d2808d0891041e4f983430aa2019414389e905b6041c4fa88ad09da0604619857703f600b464c8ab3151e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x313c77e806f18020e9c72d8c091a9a310c62b80fd0d662fb47188b8b1a1234746998d5901e6290207ec18500de139477e8d9b09960d2c160846f07b214dc3d1872d14be18b41bb80fd0aba152c52588fd02ce286c0d981af03562ba41d489bb026103f618283010a5e0d2c5b38579146e3cfc1de82331376027443282a7140503563b18b650ec22fb43b2875b031e05041a589f308da06c44f8894d060a055c6f18cff115a30ec5598c751cf6354400a80d50e421c6463188dd036205045598c75031e0d2c61d89f319fe279c4f88185129a11b4456890d1cf6067c7248d15060a055c6f18dd11c6a00545bc898b179a2bec2b788431a12347454f8b8316ba320c47c89d91c4a309c7288c2d1aa232444f3889b115a1e0464d8c011096273c6278a330d8638a466c806f15fe356452d8e5b140235cc4c28c6913aa28345b940d59a2a2de44f388ad121a067c724876117da262c3b18b65179a2bec2b788431a12347454f8b8316ba320c47c89d91c4a309c7288c2d19221d943ad80151136374407e8e350f02332c484890b0c922bfc3e08893140234cc1518d59189e1cfc6b9898501aa250c6008a0d18d226544758b53104a34fc5c48ca713aa333416440f38f0235445bc8a9f11f22e0c4ec8e2513f21a646048d4d16ba320c6a98e2f140235cc4c28a0d141e38c46d789e707ba3cfc6d086a11972296c63482a51bda37fc07988411bf637a46eb8b8913aa0b9c5b28efa82af09740ab41eb925e1d3a0d8c1b1028227c44f487610d661cdc4af8e7b0f461e9c6a18218836305044f889f719a227a44af86b30ec239ec39682ad0dbe1bd412082f11e7a27dc26f86b31cf612d44db88d8831f146c0a0c1eb13e200540c789e70ece208441289f30536063c0f5801513ce06c40a0829f851a058c2e9429b929a1f444258dc912723c94360877d085627dc1e484b516061bc40b2854f019628dc130828d050e174a130ce191b1a08a20a0c9f10fa2050412a801503d627c40c789e7036227cc3b388251042225417a85ed02c622b444d86c30ba61e0c19e817d140a098402981eb002a27c40c789e702c6095445686c30bda06c42e9878305ea225444d817d0ece2084412894d15360a6c50289a102fa22b44a686ab11c10a6e1da8ef30fd62272130c9a109ca061400a847504c206b62e181ad0709098645684e5030a00540f1ccdd08ea206c0f185c30f6e1b5c1e2414193e200541308015031e279c0f589f11092095445689f31d021d9c4128347104222040a0817118f22534173862d11da2272130c7d11535097620f88ad09ca0b5c63c8e6f0c5a124a0a0c41f09ca0b44737891119aa0504199807b18f2165212ac9f3055d05c6272818502e106c62c0835e831f07ac4f88015045e07ac0c2829313e2005407ac35113e63ad4037818f1cfa216447b84f90f320d3c79f83bd022e01f43e88aa9153613940c28877110203d426385730ad206c4196422f93e62a1c4fb8f250dca1b9c60c853e83630fb44dd8103080503d60d881af01e907ae4f487610d6627c436f87d10e6e257c09d89e90dbe1d845d089f10fa21acc39b895f05ea00540f588ad12d62e043618d4312ca09344f4876113e21acc39b801503d625ac6a18a590dbe1bbc111c6f513e613941a880511cfa23dc407822318322f1411788d4849b279c44a87670bda2a6c41287eb09de08ea09dcf090bee1b046578d8b13ee1df4382842b0a9e2dfc09d8680847722b40be8a05134223920f5c9e913e21d8435987370dbe27cc00a81d993ee076420f89e718321c440f5422f87fa3a3a111c05109ca22cc0cb874e83d71c0c3a741d993ee2b5473e8351034106de028829313ee06dc0b285ba836f2ccc4fb81a102ca153c275817f03fe1a0a0d0c9f7143e1bc41d2413b8c362ef4130813a82e32a0c5c3804f146d05a65b289ce82c7225437289350dce2f144334145875e238206acc4f15f6295461d80d480cf153c0b28a371ce204ec5c38a1f00ce04e207bc2fd0606321a06acc0102c62e446308c6301e232e439d8c84819713ac02489a515b60a346e040b78dce24b42264057802a015c69a406593ee2a1c4f340578ec61b9c4518b090e9900560328057083e032c4fa80d5016e2c9c02b842b068605140328015032e27cc272802d19be253c07b862d050e155c284851d19322ebc1b940d580ae0194065851d085a10bc00689e9002a02dc3d089c08197005405b805700ca27d4143819703f629c4216842f0f4209c45758779138215444fb80fd08560d0c1a2869b144e1e641e489f113d227d44af85471a861d7415685370b9a090412a8d11075a1d2412e86ff0cde21644f940b793ee032c00a80650aa207ec02b8a7113ea27c41a18a8d144e02da065c01500ca015c216842f13ce312c54789f2816f27c44f2887f13ea253456587d11589015e032801513ea06843b086b302d2266c05b84df01960a1c0b2855917fa3d2c210805703d5032e4fa80b7002a03540b4899b0e0e05140fd80cb043102de0d089f502d2051464081d90e0e154400a81fb068614ac4fb88af016e266c359876113e2257c3e882f51d96220c66585470b9a242411189f702d206dc0b8422384820eb468886d90df620bc23883591da9086645682f281ab07640b489f5034231044cd89e50d6627c44af85cf110a21fc06a8ac51182) (ReplayFast.packedGroup 6 0x121a0e0c5eb1d4a2a8c1de414180ae27bc04d813193d20a1c3a9411b80ae026c4f489ef021f09dc3e5409b9882015c4f781fb14560a1c04d830b015b27c44aa82a71686160c05686db04c102b613086e31aad026e185805713de04c4215828703f628ac1a2809b0a262d0c0cc8b6107ba27d449886b3129e0c344708cab11d6239c3858993062d026e4f8805713de026c2c18d8f0262140c2bb830b06860d140fd8a2b01c227d44a786b30f02374421582870aa227cc1788d5104c21f4415982c9191e2cc422289651aca11cc5d782b717be039c6028de30c5a043c5bc809111be1abc67f80ad02be3cac2f684e90cda041478a40ad80ae0bbc6008bb5160e086463b8e251a2a27cc4f781fb1456381c14383a50f42013c3a980cd17d6396c79782d71c621a6464181410425026e4f880e100ae0c2c098842b0aa227d41a189ef03f6289c73c894f0d6623844878e4912160a1c515834513e60a8c16c8d8f16860c3474f896503022fac1778c3b1706066434d852f11f630043c08dd11a2a0bc4703869d1aa231dc64782e7169239744ab8b5d18862d944fc8c8315221a6467f8d531c5e28045058a0f03de15940db8b6f1bfe35ac6398e2b1ab234cc68e8d090e2a210c04d8c1303e22de40e080ad07f6023c08d42b78cf6013c15b413180ae27bc0fd8a2b13ea04c45218131061627d44a7805713de07ec51586b31336126c4568ae111ce27c44cd894f173e1e9c37186db0e160c5e76f8b14826327d4185805713de07ec5158329061627d44a788ad00ae27bc0fd8a61145627cc35983430aa2148c18488e1122225646f1813105de038463b89f112ca1df44fa88ad0612253c35988e10b0634544f9890918762e0c6008d8f0aee07ec1a1855105e21e046e88e07050e1a746a887d1191e0b241538d65175e039c2f68b790e6619245da841712ae2d746218c3f190627e434c89ff1416283c0f78e59036e2dbc6ff8d6b18e62b9c6738d3b110d0b9e17388e316ca2bec785430d832e2fca185c9f708da10a402b82f393de27cc1438345161a0682178c56d0a6614920f2c1e51d8617aa177cb85153e0ba65f5876d16f10b9e12e8b7485b32bc45d342d7989e17ec5e387408593225479286db05590aee3858368855b235413086e317890a9e0cb81991d59084e6738d0904250a8e4f7819104062d0a130c9550fa23aba119c933125e23f202bc05713e9084e68e82130465097657e88e2846708cc6b68a0b0482283c6398da2848335cc6c442339ae2281a10cc8f913b107be71a8a14836f38d44e641af80ce27da0a3c14713d506ae38188b2828b1f240a2418f8aba23c20acc15913d5050618689ec82630d0c2a040d5895227ba04dc82916ea2f3202bc9f10fa200540a0809b00ae02bc4f380b78e7a27c202bc0d500ae27cc04d8131028202dc4f8413993ce0a4c1fb805100b102de4568015129a367465a89390dce2c944f3829307ee0144550805902be03da04dc0d502620504559805707b203844f8801511360d2c04d88ad129a3674792896b05ea32d405b86e71096350c4398c9b14620e2c5028a5f136622740a2862d0e3a21341bb40d9929a22b45c78b8d194619d434289a71595026e456894512c6250202bc01513e2015c098806593e61cf4032405781aa04c40a089f301362acc18281b713ce12a402b89f0813727dc4f984eb02620504182834b07b206bc0fe87051566153c0b280cb027206ac00a80d502820f641a589f302620c140d781391aa22d945c98ab318ea2bec0c78c011812353462a8b0716ba320c293869913ee032c0db8b790e0e055c62787030e0a325471a8d1509d6381c6c5809b035e035409887030e0a32546ba89391609026e5f680671c620a3404d85d319ce1b9c06c8dd116ca35445b88dbb172224646ac8d73141207bc34341ab885622e425a884b0356174a09cc9f702ca153c2758b3300f604e20f7cde513ee143c5ac8dc2835f27cc0d781eb885623d20d7c18f13ee27cc275813102820c1406a801506960f640db854f02ca055c51b81af036735d45828ce8835f019c1468a59146627c40d781b1956e287c03d808112da024442986cc835f253400a86e50dce2f1444a89f713e613ac1b38ce505be29d44258c9b0c3a181c3918b110df906ae1468260831f05044f3813113e60c140db415793ee109c378413181aa27a436f8f2713e627dc27580d513d2253c36f86f3028204c4080c5830a9e05940ab81fd0e061c1464a8d8b085612d458185d3051a38645af8101077a01240f741578dbe1d846bb413181aa03f64fb89e90dbe153c4a983131d32310206ac1410afe0354216814101e710bc1a58abb13e503560c789e7002a27c439e801508da29dc0a0834b1942035400a846d01fa34543dc818f13ce05041a589f3060206c40c289f1129a0c140ab8de3115a243473d819f1c9233fc6cd84e518762acc63a8dd11c6a354457d8b79153e07ac32e828d189e30040378c090d92396c6a68c43035618b43488c1b10622fb471888431a1234746998d5901e629bc09883a483570b7c16c8a370e8630d4098c3d505cd03f60a0834b1942345407e80d59882035207ec18f13ce06c40a08ab313e60c040f5846d069606144f8894d060a055c6f188ad121a39ec0cf8e4919fe139461d8c751ba238d46a88afb16f22a7c00a865d051a)) (q (ReplayFast.packedGroup 6 0x1f444fa89ab0f5e253456881cd13060c4c1a1869b06da325c63e8cf51b4e1b8441e82b105521aac74a871309b101ce4f889e90d4e173c4aa8a1880af1f444a687af130635fc44e88e902f500b64f887af135627944458617129a05140a086910dc21aac2e28d4f106a108c2e385b2801b27d402b818d13e200b44f689eb09ca266c00689e510fe1b4c05c807313d502e64f78b4f050e065c3bc8147104602e415d822a828f0d0c2a8814708e6229456182af115e294420787ad1e763ada0c6c9e513e200b478389eb13ca27c443f805713da00541a1855113de06342c08197061217045a7814713ee1de44528ac3159505164f889e50b9608fc32140739e0e0052016c057060215fc4f689e513d61394039802d00e627ac02b89ed13e2279470880150aa227bc4fa81af050e065c17b402d93ce2b940288763002a1c1c01688030cba1f8446b86f91d1a3614119407380ae27ac1a5857f13da27c44f285dd13ee27d40a289e715ca01cc4f589e7052627943b18deb07ee21fc02884e5114607bc37281aa83df27944f587631bd600544f382931db232c430481a90bbd05164f280570afe27ac4fa834b0bba27dc4f689f1115a253448681ef10fe22940a28207002a01cc1e288a30d4a34d20f7c0570afe0d2c2ee89eb13da27c44f289ef002a01cc0f2c8a30383035469a41458bba27dc5718b4f018a031c3bc8c89158635ea02bc9ed13e2279402b89e90eea173c43f80df028a27d20d7c9e912aa27942e787750d4e0cec35988b7133627ac22286e318ca279c57089bd195218a43048e52828b27c44f485cf0eea0cec12585d681bf2794304863c80af27d40d789f7115a27c402b89ef13d6060406f8343036e06bc4fb805713de27ac0c0834313da27c42c18c6513ce346c5a68144836f2cc40db89f1115a27ac59889e50302188c14389a5006106de4f383fb00a22f3c3f38d12835f015c4f789eb01be0d0c4f889e50a9a13ac0a689e702ea037c02b819f93d627bc2a684eb163228b410841758c460474646810513a608420a6c9eb00a20a3c664814c81bf27d44f689f113ca05d44cd80df02ea27c4778805713ca27c40ba89eb13de063e0cc8c65023738444f340df81be046c3e88ef11046279c4f4812901722a1c4fb8bc3056a3b620bac9f113ca3c1c4f589e513e227b40c7819f00ae27bc2c181811a36031406381751e4a27da0cfcf0b13d1063e4f589f113ca3c1c02b89ef033231944f385830e1a0314063817513da27c44fb834b050e28bc0a2c779115a27944a6887f0fa20eec45282b315862ac45658a6512ca2a144d089a7155605120baca1f1e99015e4f6813900ae27aa09cc01513d5015e02b89f102ea27b402b89e513e204e44fa41759de227d209cc6df13d235d437386e50c061c1c4a688b7133607cc5e0855d13ee13ac5438165134a279c2f28cd710962e1c70c87a705a2063c44e405793d6041c4fa89e513e23c1c4f68763129a015c456819f035e04e40d789e7052601444f8805713da1b9406441399d5a23443b887db1a861bbc09c40c993ca3c1c4f383f7129a22b40cf87630fa23b640ba8609019106be4f8805709ee279202bc9e513e23c1c4f6805713ca27c44fb8d750dca1b9c46b8d3513cd015e4fb854f09d6055c1a581c1050e0604586821110ea015c0db81ae83831d8c3a7874d0e061c140cd8d4f11461b020dbc3d310c9067e37387d5127105d64f589e70526250449c8aa11aea057c07b83f7026d05a63498e330fe905064f8888b117222ec1da8d4f1ded00b64f589e7005a0a240cb8c58823722dc4f885cf10fe2e7c3e8824b0252175a083c9e513d21da408340df912a047206cc9f10f9e17d2064c1a904ad02e60ba81731151026e59e89e480af0fd42be8554805f3104064802f00ae27bc04d89e904ee06044f8828703f628ac5598269016a02c443b8869143e27d44fb894d0f5e108c05c8f248193310402b89ef0236160c2c0802f08da27d44f88877129a1ebc7928869084602e61078982805f31044f88057013627a44f78277017200bc28987ca805f02e4215830b0d3a354402b82ef01362fb44f4876d16f2262c583821913de060457d80e118ee27cc08d85810b06140c5588e071b1e050405a80b1049e287c4fa8dd11bc61e044a68d9d166225946008efd1a2a03647188db31112320c57785270d3201bc540862d113a243c72d8cff1aa638bc5008a0b141e07bc72c81b716de37fc6b58c7315ce38ac6b28d591e0e34cc5b2802f1a3902e6185834300ae27bc04d89e90302038408d85810b06293405c8507118627d4705877d13e6050412788491dfa01bc0e18a8107fa18b40e084e30f4220c40af8a928173015c4f7811b0b06363c2c08e070172378c18583430d3a3544177809b17da27a43b68b7913162c1c57d80e118ee154408889f51ba20c2461d8781115a25340cf8b5d1886255c4868c011c92320c68a85271c621a6470a8b8b19ce28045058a0f03de39640db8b6f1bfe35ac6398ae71c5635946ac8895123204740b440b986160d0c02b89ef013627a413b818101c215344f984eb05ba050405c89f5115a1a5406f87a1023616042bb856d049e36744a688ed1dfa1fb40f2889d19962c8c316883110d60704440837700fa032406883bd037e21941f48dbc821f27a408740df93ea22b40b084b901be) (ReplayFast.packedGroup 6 0xa762678856852f135c263428f93ca222c2e7828e852319cc300428f93ca185c3ba897e84d327bc13a828304d106fe4f481b9146a06fa144c2c3072e0de2140ca2d13a601f40d741bd82a206f2133c2bf0571099613b82810cb9093e20e81478a6a14aa010c02113ed000e00182f911f903fe43e84350eee051a07cc9e501fe287407c424b9a0a347a104c2070412364a103c531040e360211fc8a10bcd08ce4e285e282d30c740b44213863a084a114c9cb0425087e6f88e048433373c6f041699c7a05a2109ce3b02d1058671c8160842338dc0b0420f9c1216aa104cd7d040f359c4e140d986c2036201bc3d5006d079e29a81e6840b0d0c29a8007149a14a203ac3d5011a01d2101c28d0f1107ce38284d883e318541ff873910b618d20f7c72f13d9079620c88aa81ff03fc4f240f981f227920e9c42509f901a61f58068833b1fc44f8419b8eaa27ba084c9e70526012c084418d887215ec2cd406393e60c7c19182cf00c60ef20b4c19d1c8905860ce8e4282170a3420086650215024e11482210906024c01a411382c227aa073c20504060e9206cc6090c1a183c4f2853507b20afc1b840399bea12846fb4037903e182c3024035891612341de402984ce09c45278758804f14d4209852a804b00942088936804b24dc54c4021890a28ec23f4007868607c2002c025005200841e48035007201740028037000e009c4f489f101b225544f589e501ce160c0f7887f0fa2018443489f3064613cc2fb86db076a0a740f240e793d227c406c895513d627944f787690dbe1d4410785e90d5a27dc4b385f6804f016c010802713d605a408940d993d627940cd857f0b0227bc43f876901b20ff432a40d993de27ac435886d0f9a0a744f983b50c4e1b64107875080c327c403086ce80db1f3c4678938800f009c0128035007227c401b89e9004207cc4f2895510fe01741f583c913e627ac4f289e9031a001a030c9f101b2039c3f940078c3227ac4f489f113ca18cc155800714720a1c14b81d309d6139427989f70be21b7c3ab806100da0ed44628208800f27ac0eb85e902ce059427989f70c620f1400388c5118e081c1da41e7882614a20e6cdf51bee247c49083c48227279c149811282d3073401b89e913e200d44f28005007200a401083c913d608644aa816903ce08444f489f112aa27ac36f89f3064613cc2fb421193de160c43f87d10fe621a44f9829d01b20c8c27983b50db624ea0f3c03713d227c401a89e50072079a0b4c05d004a00840138211007200dc01a89e513d227c44aa86310dbe1da41f58021005200940e689eb042600140b4823313e60c8c279887f00ba087c14382970ea1087e4fb89f112aa075c3198167043e086c15583c5000e2324340423383e627a2115c4130a41084e0108029000a00dc0e689eb13d227c410982198052073401080050caa27aa109c95513e605a419184f313ee230c3e88940842327bc4f5828703ae086c132410389ea0b92003c0070c72040a107c787052227ba104c7cf1279040e48189f6800f27c408180070fe1073601a89e5039a27c44f983ef0c45081e30489ec83e7079c4f241f18a6a148a0f7c5830c45079e43f81e5831a25fa0e6ca2313cd06be1ba8a5306ed06ae6fa848f1bed067671f853d1c81066e2c085fd13dd06363ba89ec82f7118c52984648017002c502416993e60c9c52b832282b310cc2b34147932e25844e4414593be1ae20a1c9e30bb504e65d886b51765002e4df800a8237229c00540078f7e001a081c7bd000d000e3ce800281cf1e6c00140d98f2e000a064c791001502e63c7800a80db1a7c00140618bfe000a02bc5bd00050026004859d001501362cc8008805f164c004402d8b220022015c2a1001100060a18000800b0184002402980560002012c029000100860128000802b00140108006801b27b4006802f13d500364f98015009a00b44fa89f113da391c4f287630c2e222c00681fd0f5e26bc4d58476805b27b40268138802b27ac4f289f1009a00b44f680150ec600340fe810719f6015c06a87e10cba1b9c14681c113ce014446b89f7019227d2026c9ef00ad00b64f289ed00ae003406c89f1017227bc3b181fd1e0e197401689ef0cc20792016c30106960fdc43f828d16ae1f4406a87e1033a24ac37389eb178a100c3808c5903ce139416f83ff00da0eec65b89f5014a29d4016804d0d62040c23e809881b327944f6805713de1d8c00681fd13e202e432e89e713d6066c0f240b993de04e202bc1fb001900b60b489f0801b27cc4f8800d13da015c72389e50ec6222c016809b93d2173c38d89f113d2173c353895501b20ed2016c02d13ee27c400689ed00ae391c4f28763013604e2016c9ed00ae27d409c800d150e279c280802c813727c44fa87af135627944458617129a1ba44d788ad113a35fc409861280af27944f8800d111627b430b805700e727a43ba809b166e01ca02bc9f1001a015c67580b900ae27944f88d63023502e602b89ed001a27c44fa881713ca325c4458617068631f41ce838f05ba27dc2a88c050122039c4f3883d041222bc3d789e51116185c4a6881d09c6243468c87ab0b8e1c4c6298d7e80af27c400689ed13ca27bc05c85810b061f4470189f10fa227d43d7894d028207344a0805702b102e62a889e513e2003444589ed0c2e))) (q (q (ReplayFast.packedGroup 6 0x2bc4522448d840216da243c7631aed1216372884b1a9e2bca241c355062d11fe202844e881f103c33f447788ee279a211c17f084511f60fd8583062d11de0478293145111c66f682f71426375c6e9878108b106e60ee81b888df0f7c6f644659bda31a4152432793d6300457d832688c73474699443d93a606fa1c3c43d1bed0b863e2838705be0b8222dc1610c95105620a899e86b331fc1ac44599bfe084e5b7821285730b5415c408b817a022c489443d894a129c1de443b9ab635b454e41b984fa06e2211c1ff084510e665c89a2886b230c4dc8be0885f0d2c11541cb8396244a212c87b12fd09b613689ee856f150c15b4283922e2474502426d84e60a0c136440393ee378c6f4840284230844325413999c230a45a88138841333845a88c2904110bde36882f685f31b4467082f8861330a45a8830885431b44150432796a230a4193432399c230a45a88c8b06450c765a88c2906390c4e5a88312861b30a418642e798520b9c3ff431f911617444bf42ef985233845a88d15063d084e368821305dd05760ae84868847052c512442186aa154418bc3170a3d054e6c381528833104c20bc551000d105641f827b92d20d7a0b7cb5104f605ba208c3491a4108ae29a84130456292c294415398e6054a18bca6d0a4909ee18b83131a8108864f281190821081e1ac8d30814f029c11041d1888630f209ccc8b16d604e413d81d1040e365a1accc8b06b10826645820886bf322c1af431f99160c7a166c2cd0571012e060804b006510464f2803d01f1100e6fd8dfd0f02374c4da40e39bea37dc49080e281cb03944f640eb81d6119a200c76f19d10ca61948ce281c737d40718df687db2504544893687cb27dc42284eb05ba29a44ad405580aa017c0e740e781ce0e3c4b843e397da0eb44f48c1d183e2bec5ff856087c31e94235879e82230e3c29a81108127024c4fb402980521d3a10cc5a904310d6629d8358865b0cb461043298652308a10ccb6904310f7e5b48ddc8413168413d81d10272082219dc33b04f6167a1e0c33b1a1d0d2619d8d0c83131c2436f876116f905e60bc818885770bf41a482ba837b06f44f443af881a0aea071c4a701c50d0620a8341057e1f8a1d6c3610b490e9e4d48926856b07ec15a438f883610741d24147828e093c20d83a48247360c61e4015802a007c5c78b8d025a048c4f28b5513cd0e2e0d581cd13ed0e1650184db03c217a21b4c6e5118e24da0fccbc5076a1f5c43341898b6632720bdcc5718d505be4f28b6506d1054e5b78ade804f0d0c2a88026829f31dc1318c74822727a413b81b881cb054c35a89e881c7123c25289f7077a247c1c240a19b0e37fc6cc8ded16da0a92041c5170a0e16042bf816f0106028460140a385862f7a050c97d12f625bc4f889ef17f2220443b837514be27b40a5814f13d21d843934083810615fc2c085130a322f245ea89e90295020e1d3816f0afe160428385130a1a145c071808301ca300c4f689ef0e0e028c1ed85f90292052c4f487610d6a2abc14680a10e4e297c1618375077a220443487db17d1039628985191792145c283816f17be0e9c2bf858113e227bc43b86d30c420e2a050c9eb13de1c1c35a876107b617e405087270c1a0ed43eb886910661e7c0bd884513e5020e1ed857f074e17e41fe808281c715fc1d3816f0b02141c289850d0a32145c4b980e3133a27b2071c3db0bf227c446a83fd01ca27c446a83fd13de1f34369888106f20b144f6879f13360b0c0718b2b0e9e27ac222817b13ee044c26f838f08962522072c3b503122874440837310d21f6c4f689f313de266c16180e3155e1d84146874f13d611142728be901ca0ef20c4c9ef06ea0de452f89ed120a266c04882c301c62abc14689eb02be08820bdc7b903f1038e4f48189099e052c0bd897101c60ef401e81bb13a627aa1d3c58113de144c28c89ed0e0e2fd44f4818917ae052a1c8c9e717dd0e2e4f7838b029627b43068be313d10e3e08989708717053c0a589e913da1d84383899d0e4d0e161f583c481cb27b44f7870717a225c40728bd9155d0e0e440887706e10dbe13e845086db27a40a981ba852f132414b422b8a6a08aa1b4c313062e2e721b3c36f14ba0dc21b1c139172d0a862a982a0841f154c1074361827227421afc27b10150d6613d8570867709ec2c4433384f62772196c13909550cae09c845a865304e422c4327827220aa191c1d104f604e4298431f83a204e413d84c4863b074409c886e862f04e42af4313827210f2186c2e713ad08a62a9822882d3154c0b442138aa6084a10ccadd04310c2e1ec81ae8613074409c8b4485f32b745768dd31a2a342c68e8d391a9635746b88d871b32169c6e68ddb05ee375c6e586971b2a360c6b68d591a922ce217bc5531bde0ac45098213138e0bbe312821116690a8e4aa82a285cf10ec09ccbb117660b9c09c89ec85cf054c4f442e592f625e447e40438086001401942d987be0f8450141bd83b606f216bc2ab05120ef2164c4a30c2e06ba15dc2bf16150ade296852a856b153c29542b19bfe38040d58de31bd1056629c8158855f27a40c082a8855701f41cd81ae855327a41de89d3007a06fa0fcc2df072107de0fb81f9074909ee66282c5198d09d613d8275140507b60f681d28547175c49c42a18452271c312821115b1) (ReplayFast.packedGroup 6 0xa9422e42fb9bda1162165c46b10e1096e0c28c10846f2bc4628417b82f62de411b417b82f62dec11bc313046d05ee0bd8b6502de08de1f18db904b505ee263836305f608dc0fd8c7506b230ec4f483631b72310c0bd89f303fa07ec52589ed13d605bc5b184bd052627bc3b1842514362c5c4e98a3705960f743f0884b06b63bec5d244c786c6096a25ec1870fc111e60b78560884b0c4c5bd816f16ca07ec0ff820103fa2bc44f8865d0cca0472074c0e908a9103e2b5857514050cfe223844b1c1d0bee62781fb187631d425e417b989e08340bd4251990609420bdcc6102f5096e53f835904a307ec63a424788a22f7a099c42513c904864fb8901154a23fa063c54d08160812062c87b09fd007e043801e817f10fc43d87d908d621b205dc75b08f102c63be8efc80ff24dc794400184b600042658a6d04c61a6a000c00100fe02c406280bb13ca279c4118895124a21b203fc4cb00fe031c1c7407f899602fc000807e817f279c05f838e8003000406384cb018a0e3a000c24713ce132c128808f0aa20004625813302422e944f942478996098c12d824714da1a6a123c4cb048e02d605a80b1071d097e6b4840e848f27b412f824713ca1d8c4f589f10fa221fc263862313e60cfc35b863f13d217440df8a2d03b6077c17d425984b20f12265c26304b6132629a834319dd131e383811d10fe194c2638e5682ab0afc0aa44c78dce1b942fc886d10d2193451f8c2e892b076c0df42bd857a387a166c2bd059911e63c18758822714d416b403d877a274c01e81128347073c0d184c08317284c0c5445d9bda284422c43ab875632fa21ac58313de1d8c6a18d768517378c23c8de4831b0a2c270818c87f323143eb8940879b1b7c2228d1b13d5011602284548797059c69f43c393220e921dfcb8f002e2e32194c53508163a4a18dcd591ae60a865048a0b141e2884150430396ca03745b142fd877a00d424a40d181a2035c1b8413f827e05ac22e42fb8aa21f1a11cc9e902a2076c707401f803e00641a383f8841f0ca4609831f06562fb45f58a471829052617d89f0802f19e40a4400f801e005a0c5c20f02c105de408843482db265c446407982ee062a009c9f113d60efc1e6816d1dae0f2c21084c71dae27ac1e583cd0fb6230c42e89f31da6131c17e830300260e944f587db11862bd44f4840c80270c6c76987db098e230c57a89e91dae27ac1df83cb07860f3411c8ed7079a02341e1896d00260c0c17e831b1da61f6c263807886373b4c3ed831b098f27ac259436f84fe0dba259c9f702ca15641f289f2814f274c70740018002029a24dc01d053b104c14e41438406126c0a144958586118217dc9e5076a353c2e382fb0f5618fa201c3d900f60dc219cc35508f907d61fe83f310d5007600e81f4858f283c24a405b80b6010448a4117874a02a615f845e8107205c1618338803b27b44f989eb181e160428b85070afe00740418817105a20bc4f889ef0e0e13940c2884b0c3e28cc4408eb51b6a0b5a041c2c7003b1394607808308060ff400e889513ce0144735840d0152279c1498185022d007660780830b02145c286851907fa27bc6d887790ec212cc4f787610ef20614734801c89670614259408390be261c4f9885f13d6220420185170a0e15a42b98cf906e202641bc807b01062c4a169c07b074900864fb81db03be274c1698020880729c415f84dc82c3378c6ec8de9080638040b044c5992a3552121c77903fa090c3a744b3899e06f2010cba3004106e60dc89e887eb313c18e4283850637d21a9c09112290cfe1a3833f10d10ce61a3898e865f27fc25142b986720cba075c0eb08bd06361fa854b0319072602783a482ab0d4c15c414993ce06a425940178292055400b41c5840207140e485b689873254438412f825e01a225ecc4302f60d6208bc9e7019a045a24acd650876261461e8c69092912e64f380510aa213ec047880911e512d6131874e8397279c47981ca8967049c1de440593ca222c20244b18036007600c801d05510ae617e82b8880b2cdc23543119a5233c418784051a52113c1888cfc895f360c63444ad8782348223fc47f19e110e621c8b8889570db439344158d7e226420a448999fe32e2232c3130ac1116e2328dfe841f37646f48e0116de05a4709848908b6083c6fd81aa894f33fc0a944a5868611441c6410991e604221f0cb411a65054e12585b11a2a20fa073cd7302a5005e00b801301cd062e3e6818b07c10cee4ed833a8847130c19d433393b60cca1b2c4c306650cb61b28d5e86530cb4259431f865212ca045c08b13cd05e618f89e482e705cc0bc440d883a108a15dc40d0575051607281448287014c0a14499807a04640ef804500d10d7e24c835e8947282c17c440f971e2e34207812c85070a0c6fb44a193ca222c5f385c71a85045e08b84cc8397279c1f9808f0396042451b41cb93ce0fcc0e5449d870e37fa0e5c9e70526023c0e58cc2863b0c741af4387870e37d21a7c535069e0b020cec7f9152a067224dc58b0f150e9e4458951074d126661d831c874f1dec1d34495854a375c6f68de91bfe37ec0b0cb6f02c10df652f807486c70d8c1be43e387c60df2249c9eb18022bec1774467971e049c5c6416182d2083c3d881610b1e192c244446188ce28d423044918f061972247c41d071e)) (q (ReplayFast.packedGroup 6 0x17e4438865f15f1009629a828d00a62be416084210c9e106c51b80330c7d002e4f88cf300a60a3468386ad0bd21f44001888f023a197c0228025005a013408e865f13ce0ff454d89f70efa0a343b1805311a62be42a889811a26023c7268001096a002c0928587042e2cfc228858d1be6136c08183dd05c100964478053051a047432f86ad13ee3c242f4877d0fa2009454d83fd1b1e0acc6e98de303ae30041b1820f15f62fb45bd84651b66222429a89e71c6a381c6a8828d00a6234c57c8d1308ee1a6c61d800106060fac0058467041a09440bd832718ea108c5ad8c61078209ec1c586991a1600aa019cc6f0065011606e80e8805710040a94025918621a449b8369042e17e2001c76313e2000c0ed8070800714d40228c6f19f627c42e78053051a06fc14487d10ec621fc04b88d3077a002c0018a5f01de095a001c9f110fe33cc3e88053051a33ec35689f702361df415982890ec6025c46983bd0016000c2278cff18020b9c02285cf06c6083c4ec8b5d0666075c0af8c4f18de06fc6e98e071bc62fb4105869d1aa22bec0d78367004a029416282bf0e9235944f98d151e5e31d426d84f10d32320c01589ff082206ec7178c3b089635c46fa8d87141a01a45b18257167e11e438f8df31b5e0dcc6318d0904f6129c65c8d59058e13dc6c78e35039620b432f8d2680d306e413f84508017014c32789e703ea049c4c0400380a60a3467d86ad13ee27c408d877d19e60acc144876310fe025c46983bd03ae057c0228c6f0b9e06fc3e8836902ce08b41058145035e0d9c1ce82c5057e27cc26d84f100560db4255872d0c1218dc05c8df30d8a050c1fc8ab10f0a197c69387e912a207940058002805713543b784510ff600ac15c8068828b297c07782ed0e4e095c0a2864f04661aea04bc39b012e0dd208dccfb13e20a343b180530bd20334038ca2d03be0a3402981af059214d4089828904ae274c3278b4b00e2301a06dca6706f101163b189f1199e081c12589f10fa21d8c667887f023602e41468053004a061c36f86e50bd214d40d7837107320e5416282bf033a08f4469840d0bd6011430489f309b6050c327865f0c7e3bac258827d01b6103c18e404590fe0a342f986470962036c3278044863b004c73341438286072c1a6886a804b1f4414687e103021ab42f489f70efa234401288c30a050b5e1f4840684971d8c4f88ccf19e6081e51684ff06ed07be5bf869a82371d8c4f88ccf0236029643f828d00a614d40d7837106f60e041bf8a2d057e1f4455481ef030e085c37281d7089a279c48988f3079e029412741ef8ec61f846bb800100260f4208dc763049627c428282d70ec6333c0c3828d00a61ab42f489f70efa0acc29a8dd31aca1a746a887490dbe108c67f8c7506c630041078c3b16ba320c1a4869913fe318c6218887040e34242008c7b1ae2361c50680530ec60a343568de313ee27c43e886e51c0e21fc10b81af06e20e6c162819d125208f43b781ef0c22038c50789f31a2a144423f8d1d0b1634cc44f8a6718d20a946f68dff042638d42fc88710cbe0d3408d870e846708cc28a41ef83de0c742f945058ec61414125ca2d0495141616b8187051a014c31389f285af0a343b180530fc2060416b89f719921ab4125c24b09ff27c443f82c305020b244bf42d789fe10ac3f08181051a1d8c02989f10826234416b89f289ff1f8428184ff0fc20604146876300a6230c4f989f105ae2342281c55104090b5e3be8535019a17a477e82d7145a0b242f944ff8fc213a2125c76304962c3c29e872a89cf27cc57884e689fb00045de449b8602126a27dc817131913e62bf842e85f728446f182fa8143028410944f7935a29546c4837998d228341ad437398ea27ac4f48afb06c60c6e6d9888706b1092e1bc8bdf06e6279452f888f0ec625fa0a9ccff0496054c61b831a89eb27a4267823883a3074423844f393d2133c11c811287bf279434786110c75062e1ef8ded031513be6ac8d5b1972354443b8d008523279439587270522095a248cd650875113e22789f280bb1d7c248404180ba01040e744ed8aa20ce2274c1fb0039046631189e6808b279c08c804489cf1df4066806282df05bc7068c0108f104be4e9812f07790d6661d835918b9138e6a68afd062511c61ef8470865f1a6419744e1895a0be21f2c31f16b90c661f289f686270c4c7068c0108c90c36186831889bf0eb418f83188347068c4f5432d9a720cb21e0c3c113c110061e08d2286930d244f0435998da0d62107c20f18910b9e10782e6863f0c7c62443ad863e0b9a184c309188905be0b783ac86c305bc1b0431386260eb201ec1810079096e26784008323096c4f5401d803a106200fc823003d003e0c8800e89b30d8c600820f09bd108e600820f06c6136463a842309be320a18cc9d90632108a26fcc4916b91376189836087cb05941f244d985ce2ca226bc301044d13460bf815f03ad132e2068af0898f353c57a41a381ca1a8c0b38293034506760ce89f0822f27a429a823903060e3c08b44bd872e028a18ec0e51c1d097e21588c30b6903ae07583bc81e3300410782e706c631244ec8b6502de36e4622888919060cec4fc89fd1a6e34841e08a7f06b1009e13d831d01e2097a00ec01d004d116616a88f2884b17ac1de8c0c87c7278467f834886b7) (ReplayFast.packedGroup 6 0x385c0528651016103263b1874d0cba085c38187050daa0b8a03ac55107de27a4182840d157e0d5c1d282cf00ea020407780ed087901e62a883dd00f20b7c1ab840c816311ac696409d800e27c400180b1013a14fc723409d878e027201bce470162185c3b1855112ee120c12f8707133a00dc40b8759090a212c3da829081631f4405c40239bea37dc01181cc808738541ac4023923e24841d0400780861c1c0fe841900861c0c4f887051a9e154438381fd13e627dc001800708562bd44f48dc117ca374c011810b00861c0c4f887051a9e1c1c2a881fd000e10ac57a8bed065627dc1b1831f16ba000c4f48dc115f630045588e071c6a34544f983430d3a35446f1876300a621fc08f89510162160c0628c750846085c641844d07c635947168cff0d3227fc1e781031cbe036a058cdd318020b9c38187051a9e2bd45f6832b06c60c7c4ec8b5d13d22bec70387071c6a313c68a89f31b1e3c1c08e86231aca198c448889716f21ccc2328db30a8a0cec1f1869913fe282c0938253019202c4018412798ea0dcc25682f904f620ea08fcaf513d215441a1805312823abc3be8e9b042e1b1c22681db0641040e4c8848e81b70cac18f8b5d190610446b28d5116c62b0c23c81cd06220c6c7178d091ae234746c38d3301b5008e001810b00861c0c4f887051a9e1c1c2a881fd000e10ac57a89e91b822bec4fb8c0106c62fb420d841d1c0e38d46278d1513e61a746a8805313ce2dec547853f011e0fec14988cb11e61194131814f16c6008c1df8d8f1e0e040c18d842306be2f946b283e3095a374c197410b8086154438381fd01130d0c18b40438086000c3b1865d09d1010e0018763008602242c1865c8113010c4f989f113ee000c3b18f07023a395c32e81990002094c1248f0913d20ff443f8053021600c432881df096206fc637863e808727cc044811f13e21d8c00189f700a63c244f48dc10067197400083ef068625dc2a88a590f66004c1d1803104e217a4021827304f2136c0198146823f1d8c001865d000233da044c9f10006395c1e382171772000c3b1853512ee1a6a02cc9f313ce0fdc149808900b1046e6a8802b1ae20a82086c1fb00022702085c9e705262be2081c4dd07ca17bc57d89e917d60c241b540e98e061b940cd40c98e9624da062c5830e9902e61e382e2813b02fc43d86510cb232b40f9820b09890136180857f0539000e0108003004b07f400e402180061c1c0fe8021158e279c32f89f101420472010c0030e8e31d402684dd1802302427183e51906137c4f8874513ee1c0c3828d4f1d5a25544f48afb17da11946278db318ae0d641e0802103fa0a343b1805313e634542568025014a1e143c1864f0cbe03140fe87070e061c146a783430aa227cc1f7812b1a2a27dc756895513d225342068dd312a2378c6b28e071c6a354434e8417005a0e8c34c8b3b19fe27fc2158d711a1223446c38d1d0efa283443f85d50bd2056c0c18e1b089e0234699838d013a299c1ce87e918d20794152828308b90096001874718ea013426e8c011812138c1f28c8313e21d144fb87030e0a353c756895513d22bec5f68465189e36cc62b83591a2a12b44f984df078225346e9870700420d0c2a88d651c0e38d40fe828d00a6363c08e80b910fe0ff432f8d51004a11dc4f3869d0d320e5c5b188cb13fe0efc1af84a2818b3254062887b04160b2a05cc0030e061c1464a80bf05c621ec32f820b0a7e2f9a052c9e71dce12e2050c34b0651008600180210e0e07f402bc343065100864fb80030e0a1c0c146805313e63d5c4f880571c2e1ba4250820b0042193c4f383f7015e029202bc00313e21d1438381fd0172000c4f880571eae103414680530192193c43f80a101bb1c0c69a40c9881a27cc4f380c915e202f404440c993e6279c1fb877d081a330402c8458817323442158416814b047c26640a18792082c04ec535069607f43b186430c8e0f6452f8371057e0e9455f807480af000c4fb87450e0a27a404e86c5154a015c49d895513e102764f480030e0a1c0c26389f0812f05ac230408b869614d415a40898112132a042c0010e9d005e00b835280e302740d7400b9bc6002a034c4ad167500ae684802a809b2dec3308b78808b27dc2ac8318806702342524015802a113a016c41b02a900ae2008c7a8043222c656400b941e0282001cc410cae27c43e88343000621ec11a800310f6279c0fa8053051a00b4005813d0c2e27c424b8515047e1e343b1802b10f6279c0fa808b19f621c44068815103211ac42583db0fc2000422a8bad0042139c1b4402193ee1ab42a6840b0041002e016800310f6279c0fa8053051a27c430b849719f61d8c019800b196100ce26784130afe21ec4f381f5011621c423583db1d7227ca016c00313e221ec09e8617092e145411f878d13ce07d43b1805310d600ae1a6820308ee0324750400b93ce0a340428c4d02162d2c7504003821a27c43e887630006223c01583d907ae0eec1e983b3001607740f08053005a0fc42a48bdb0c9e18fc105844d0dca1f8419c402d800600ac1eb83d3001604d2015c9f10fa227c400581db03be000c4284025953621ac1fe865f0721002e001888f051a1d8c02989f119e6341c3e885e90d5a1df44fb836900160ecc1db83d907720eec01289f7051a014c4618937042e)))) (q (q (q (ReplayFast.packedGroup 6 0x35c4005403597da0cac1b1831f13d22bec60084791b66222464183430aa211cc29a84bd13a601d46c7869d1aca00bc6b88d8718e600cc6fa8039070e0cfc4d284b117be13c41b7402f9aa233fc01540238192118a009c9f3008a27c401b869d1aca354463a8bed06562d8c0b789e5005e0f9464184df13d22bec600847906360f0434c89ff189e2d5400d83430aa227cc71a8e07114a008c01a801b006e00bc29a89e9081a27cc1a1855108e62a3423f869d1aca354463a8bed06562d8c0b789e507ca320c26f8afb180211e418d83c10d3227fc6278b550ec638d470383ef0f66004c016805b030e060c25b8e1b1e4a2dfc0f78357010e0a3404681c50b6e374c68a856b079e30140ad828b038e33fc1ca83bd00c61ca40158d0918760cd408a8d711a3a08c45bc8d330175016e01680130aa227a41f7840d068611cc23f8c0116c61a746a88afb17da381c6b28cff005634246b88d8700b60acc07181371a2a03bc2218b791bc631a41af8219087211c202dc40d1ba61a746a88d65005634246b88d87141a0d0c2a884731a2a03bc68e8de3010500d66c7811d0c46345408284ad167635c46c38c73043200d40c384b71e4a199404582f8806b0d0c2a8847313a610346008afb1c6a359401988ad16621b1c5dd8051009e199c5bc832906be378c48c81d08067374c07684eb134a00d2017c9f113ca02c43e889f3003600dc1a189e71b1e15441fd8a8f12ea01445bd8bed06562d8c0b7831f0ec631d4239869d1aa227a457d8e351c0e35946008423006611946d9888919060f0434c89ff005e061c7928dd3189e176450584671a2a0d7c270402f93e6006c01b834313ce34f41fd8051130219044f48e4d145a0e541cc8de30aa2023c3e2829308e638d47038d6500622eec1f5805b024a1df427881cd070a36746e98cff037e00bc08d40b193d20d0c4f989e707f63934516829300a212e4268406b9aca047a01bc9f3006e0a1c0fd849f13e204d401b801b0aa20ce44f4818103f627cc3e888771b8e19a421f87dd1032205403c831710960924756876f037a01ac082803c80d7279472388ef0ca602e201bc9f3008a00dc058806b13e102c64f4801b026a108c63a8bed06560d8c1f28c83006e0f8c6008afb017e206440a884b0162174a05fcdc713e102c63c18785103220544258dd31a2a363c19583e51906313c7038d6513e233fc3e88411087e3ab4448865b0ca6197c3328951128e28143998b790d3a07c4232831b1a1230b44ff8a0b016234ac64287e90d4a16fc23540b19a3a374c71a8d651a6604246b88d8718e60a9417b8dd7187a10ec069403793e600dc4f48074813f0cc4097408787de1544167810308360d5a01bc13513e6021c1f78013013e27942548036813f27dc47a876b084e03ba043c9e50ec63a8443d84a9017e194c32685d303e61b9c2624079810e027c55c403793ca185c09a87631d4221ec4f4803719f637043828653098610144f8403793e2004c4f983ef13ca185c09a8763026631bc75089e91c8e02c420286530c9a327c01b86c5076a0f3c6388078826b27cc29f89e50ec62a3c00085e0814f110421b80a6823f26140848d708217359434e89fe82132d0419640358a6a13ac16e854d08160bf401a815c81c711fc1f040839aca038c23f8082817735646b28985141a0bbc21d84f718d20e1c23880c90271020e5078d330426110c22d405d93ce023c1f9810880672fb4600846506e5006e4f9801b13d20114113401f801e044a00dc707003e1d8c612801b003e335c04185b88037020c4f9801b0ab627cc00d8083071227dc461801f19ae077c02481d702be1b9c37289f10bf21f4455887d102da230c3b18707097218bc4ca8da900ba1e0c2c180328107007c3b189f30e0e33ec52c80830fc2000454784b3118612fc4f886230061020e1d8801f93ca27cc03a84b31186047c4f989e50a7e2d9434e8afb1a2a1c1c6b28d8f146602ec3178135147a05fc6128181189e1d843b28c7517da30041b184d9084611e4641831b07c612b400f811f09663c9a00fcdd313e2096c5cc88d102160a644a3877d1aa236a4399828316761a642a885351ae227fc00f8083141604f45198afb1a2a381c064804915b6378c61d8daf04f6246424482c6827b0ef40ad8151039e071408b413593e6279429f84b30c5e047c05d88c30e0e38744f8825b17323c2414c823912a2251c6d485510a6a007c04182a8823f279408f812682571354269845708a6091a093c9f300eb0c14016840d146e01d208fc9f1030e1b9c36f86e513e6279429f87070bf21f446ef829911aa21a444b887d060e230c5588da90eb61e0c5188a5904ca0b6c0e184b08217230c46889630e0e267427d8817017634b45cc889112a21912081c3ef059e0b341ab40ef85ba13ac48d8d470391001e2c1800681db378c1ad40e993d20a040df40bb8e0e02ea06dc325043a3012069cc3b0829032600c801b089d031606981be814b124461e409d9a861aac69f408b96f20d7a013cb6508f227946d7802680eb2afc1e140078816022a001c00713e2000c08580750afe03242c04075814a27cc04e800302161d8c4fb89f11e1227a46e0800712ee2acc53180c50cba03a410b87051a86385c1ee8074814b1d8c00189f713e2042c003888b11de391c4f9809d12ee160c32e80e90e0a) (ReplayFast.packedGroup 6 0x103418280af046e2bc41d283af04ce0f7415f80370a6a061c0108ead004608843b780ea806f00dc36383bd061e1262020c76715362094410884b1d5a1dbc3f7804100021f4454d8767104220944258ead0fde1dbc29a8dc11c36198415f8ef308be30646a186c51be61df40d14041806e0aa401e8e1d0ba6350c3308ef2806f01bc4f44033858600ca014c9f7081611b2012c07d00e203ea010ce1b034e0694054401b8042006c20982268037038400d800110463c7c01289f30ec2006c383808d0042135c38387610dbe1f4c27e8d770696062458f8029052e0adc0c683e704e90096113802193ee008421584090dbe2e7c4f8402181c2006c00088231e3e006c38389f701c21f4c539828d13e62c3415d81f709d605940008823112a1d8427e80210ab2024a010c9f100822a2c02a87d11a4e00da00dc9f10002038444a80570042006c2c088d5104a20845f180248037015c00d409781060ac45b78065012e3962051ce591ab2039c0324057844e06244fb8056804313e411389f70dbe008204ece5916de019204bc169043e021c0d58de2811b065c222874e8117360c5c44087854a2842041c2a51bdd01d61d689d880cf38d411440659c6a0842031c38513d5017675a84be80b7032c4f5403d807a27a2029c70502e50046008805c807313444f54037848a03e2011c0230869009e61d8026806b0b0c05340218a6a0d2c2058007004100ce04b80a280431f4c4a98e92802700cc01a8021002603844f9830513e20004792896b0dce212c6a18c9b07aa103406c83a4805f02cc182834b07b2103429a838f157e2bc479f82bf01a202641b889d30189004e00089f1002600d4032401380420d2c4f98035060a00bc4fb8707002500be4f981eb13ee27cc275803500420c14019800106960f642a7816502ae28dc0d98067051a28cc4f881b100021b943738bc513e600d40108ce505be29d442583d5005e103201ac03313d21b7c79389f313ee13ac01989e9129e1b7c3798021020203f4019c0210afe00cc216802101e500ce000846d14ee0084217402f860a0682010c02113e2000401789e70ece208441289f3053600bc010800113ce00cc14f89f10fa200d412a8001004227c401789e7006627cc3b388251042225417a85ed02c622b444d86c30ba61e0c19e817d140a016c02989f309ca00840c2800113e200bc4f3803502c6095445686c30bda212401985d30f060bd419e8895113605f4502806302ce07543b38821104a016c027894d15363a041a38037007225341ed86ab04760b142098535069e2f7c2b98569075100e61da8ef30fd608ec0728413099e14d4161846902d62f7a01bc9f1000200bc4f38e810042212401981630ba627cc75a818509ca2ad417a8255115a1b0c2f6889b0f062814219889502fa0cf454d8881006a1d9c412834710420ef41ff807d006e013c01c816703aa104c206834f035e15cc2b483aa80c71d9c0908039106e211a02dc9a109ca06140008475006e06b201cc767104a208444a81210f6e20dc6598735078a170c04e81f8806f22b427281850002078a01ac001005e279c01089f113e61d9c1a3803502e20bfc1d74035883e13941688e6f091500ce2c0810c805f00844f88001045e00840c2829313e2000407a402193d21d8435989f10dbe1f4439b895f027627a436f8761174227c43e886b30e6e257c17a8001004222b44b58b810d86350c4b2824d13d21d844f886b30e6e0004010896b1a86296436f8085044500864f489f10ec21acc39b86df13e600040ec4013857628dc194400b8ec61b9c45180210e990006005800109d1002e00987d30015008e0018aac8027004c000801b8aa2008a009c9f30002002c3b0834309ca15a42b985510a6a0d0400e835d0036064c0fe8012801727cc000802f0686002c29a84bd13d2061427283410aa2006c239804f17ed00be4f9800113d227c40c287d10cd2002c27a8eb50385008e1a181e6803728dc00e400b801627ca009ca59009e2ebc260821b1809002e000800b13ca1b2c3e981fd0831002e00089e913ca12a400587070fc21b9c24d8392801727a41a18001030a13944f2876308320d0411581fd146e15cc2b48a59009e2ebc06d8190800312cc113803713e60d0c2a8847300160a1c4f482db000200164f48277068614d425e82ae800327c44f28763001627cc14389e905b600045478181003607ec1a1855108e60ce418b86230aee15b41248031073e06fc63780050be60df4088400b802627cc01b83430aa211cc4f4804513e214d425e89d3001622b41598f251662061c74d8bbb077a0a1414a812b0471002e63a8bed06560d8c00983e5190627cc29f89e9003600dc03a89f10fa217b421183430a6a12f46c7804518021544239869d1aa22bec71a8e071aca374c0058dd313d227cc00d8013006e01d421189f10fa214fc1a18535097a363c0228363180231d42a884730d3a35445f6832b15f638d47038d650ec6047431183e5112e224468a8c8307c61a644ff8a0b01562de4232831b095a2cec6b88d8718e60a9417b8dd7187a110c0118187096e3ab45bf878312a20ca414182fa804727a40198cff070e3424011400b96ca11e418d83c10d3227fc5058035030e12dc756828d0f0a1e0c3b78951001627a4206815b02a2123408b400b85060ef4024802f15b6)) (q (ReplayFast.packedGroup 6 0xc4f789eb030200842c183ef04da15443d9828700de36b41d18d1b169a01244d2803904f2136c63382d51b8900967058ef10aa20a1c03784731d361124212808f0231008e01289f7115a27c400189ef13d606040108343036e008a012c00313de27ac010834313e227942a684eb029a279c0ba80210006067a010c9e51eae27ac011800313de27b40128021000627bc0c08c6513ca279c4f88e11004500864f889e513d21dd42e7895505d600844f889e513d21dd44aa806d05d61a9c2f2887f029100864f3829307ee030c3e88051099a21fc1ef8020804b008c00189ef13e227940c74023800627bc276400393da004400189ea802300044f5400393da000c38389e513e23c1c3b1802313da000c38389e513e23c1c36f86e50dce27a4301840d0022279c07b80510526005e00b8a8e8047021401189e700a2041c18a800713ee230c02c88d0804738444f240178dbe27a46ba88d313ce0fdc1a589e50ec602f406088f3071e0f7479f884b0c1228fc00b825680231b9c3728d3513c9000e4f5800313ca27c47838a8f13ce02f4008400393e227944f68f070696008c4f289f113da3c1c1a589e513e20ca400188a30dca34d2011c4ed13ca27c4194800311461d8c3a780dc801735646b68241095e08644d1808b001500863b982588023279c20b85a300220e3a00fc2bd077900566a8869d0029003e68a8cff1a1234746008b6311a6003a00dc87f0da61f4409482a2802b374c0348d0915ce347463980131ad6375c10f812300ce35b472c8d5900ca34cc5b780c90939003e2538d33002a0fd2005c209031500264bd8bd2800b0024620800b13de00942c18a4d000a27c443b8869102e105a002c9f1000a002600589ef004e02d2002c02500461434283800b13de160c2b685770686006c4f482770302038425889f3003e00840048399048e0afc01387a11092003c0a58005022636dc06b8159088e06d2013c00b13de006c0984023801627bc281401f93de0d0c4f48277030212c4010802704d2077401181bf057e035c00f87a0804f0d0c25e89e9030209dc258856d0aee091c16c8451057e03a408981af0076003c169402189620d0c4f484db09a6078411c8021037e044c54081d3007e220416283370339008e2588343004627a2012c00b13de006c087402381a21254540402189620cfc540401b9882002c4f781fb14560a1c00d80210159006e00589ef0686006c14381fb0aa20d140118513168606540a3402381c2002c010801b068610ac4f782870aa207ec515834513e60bc429a841d083611f418b84bd071e2d843d08577009e27c4134826f04c21f4436d83ed0efa2ebc2f484c1019a2f7c2188437004611cc6028225077a08540f6805f02b209d416c82d680472254156401b801627bc0fd8a2b0aa2008410288c3004a154400589ef040a07ec26485830ada15dc4f880211802258c4b2877d001627bc0fd8a2b1a2a27cc6c783430a6a12f44618e07050e1a746a8801b18ee25543e880ff173e0a9c37186db175e17e45dc8bdf17e221a45b282bf055621cc00c8cff03d22eec3998c3b063e0c345ae8c430502320c5f5834908f21a64021802b1a12280468e8c4f170e3c540678daf1bc6057c089812d089e09ec3d08d3309de32e471589ad18e6048c10c846f043e05844d8832300462de2012c3ed1881008e1fd808f008d00864fb846d0852002c179401b86561374174401984ba05ba009cdd3012d002e000800b01c202da005c00b0826000429a80e1112a004c4f883430046006c4f489f30686004c03e800b083a106c55f830506160e3c04a820100ed004e00080e1002614d4005842b003627a44f989f10fa20d0c00c80e1000200a400d89e90026002c4f887d108560d8c6008ab11136102c6f1841b1c0e2bec5f68d511ba6061c0c08e1b1b8213647568c4f18ea108c1a8878312a2320c5bc8cff15fe0d242328699063634240158a01006e363c42485ed1552282c1418a0f004e019c25380a2803300645ef80210a6a0c14201838e80431d9c54d882510420e0c425807b04b601741c782390792013c1de8c191a8604fc51980e5079601fa00cc03513d1002e00d89e9000227cc4f8800b030a1f44026834300422a6c00c888109e50086005801b13d206144f9801309ea14d41a180330901002e00080e1112a27c429a83430042008c01e802101c2000400d89e913e627c41a183d9156600bc012800b095234d201ec01b000227a401080e1112a27c41a185350046060c206853507b2026415f8a37157e020470d402387363a92010c013003627a400080290a6a03844f989f10fa20d0c019803710921d9c412882110963ab43b7802301c2000400d89e9002627c43e88037153600a43b388251042212c75687e51a5633fc4a3887d155217b44248d8f17da00845bc83131136381c1958afb1aa2374c0c08dc1189e0f9463a87831906300468a828315fe1194013841101e232e418d8d0b094e38bc6ac8a011c5626b45058c730246021c6eb806701060102011c23905520ef401e8a1704fa09fc12180490ba6008c291828d0a96150c03140418562027201bc01b13d2049a011c3bd0092027a010c013003627a400080290a6a03844f989f10fa20d0c019805105260d44020802906a20a4c4f980510026006c4f4853513e21f441a1803313a6) (ReplayFast.packedGroup 4 0xc6c6848401185a042c505802513de27ac0c0828700de113c57d8dd313e21f446c78e0718ee33fc2f688971a2a1ccc68e8d3300d631cc0098dd701a60292007c04513d5002e4f887d113ca25340a08941127227ac3be8d751d360a1c55a8669038500262a88088800700744f689f113ca000c00589e90eea173c004855113d225541a189ef0b0600b412784c918ce10ac3e883cd1271002643f80df001e002400d400f93e21f4443f89550b9e105c2158061054500263e88008801700840018c7713de27b44f58027081a005401489eb008a27c43e888c3156227940b68287030201bc1a1855108e6113c43f8cff16c60d846008019063e01d41b28afb0d3a35947038d5116aa188c434811d003600c468a8f2f1122225c5f681df0092017402d8e9b0d321ccc23c8a1b1bc627fc6d9816711120b9464182df1876104475980431c5e2de4627800f0926002a00ac9eb0046000c0108027081a31dc4f784170856106c01280c71bc60d0c2a8847313d60a1c0c0806f13e21f444f28d8f1ba633fc5b183611802006418f807506ca2bec34e8d651c0e354431180311a2a3cbc02e8e9b0d320fb44ff8bed141611e461d8db316ba010c64180148053279c5478975189500964f38c4b151d008e00189ef13d60604010834313e227940118025004f))) (q (q (ReplayFast.packedGroup 3 0xf54029848711de05e432e80911aea27ac146840d1ade03dc028804b00de06a41c7801f190d00664fb80a080171ba4425808500150056280847a802727c44f6800913ca003c2c18420801f3c1c008400b93ce1ba46f989eb09760162004c9e513e2000c44589ed0c2e01cc001800913e233ac4f7858306aa1544016824f18ce27bc135828713d5002600189f10012002c4068dc6801700244f880031ac61cf44f34009882e2d8c1b08c7713e2000c4f689e513de00242c085830fa2380c005800f051e2fb40b784df19fe0f9464183490cd20d0c08e8dd3074e363c62785510856106c20e8ab113d6300457d807908f2) (ReplayFast.packedGroup 2 0x27b40058003102e27c46e389e500221d8c0bb89f70816003c0088177000e27da007c17713ee1c1c4f58a8719ca279c16f881d0029002e4f8800313da002472389e50ec6222c04d89f113da00244f2800f13ca27c44f680090006391c00980110ec6222c30b80190dd2350c00a89e707ee1084531857f0016)) (q (ReplayFast.packedGroup 1 0x1d8c00181fd000e03543f0865d0dce0a340e08bc513ce01440ff80f7002d00264f7800783f6000e4f989ed13e22794001888b00121d8c723809b0012) (ReplayFast.packedGroup 0 0x193da000400289ea800327cc4f589e513e200244f680011e0e))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 6, ReplayFast.get4 done.1 0] = [0x40008000800400000404000040000000008001000a010000090000000000000, 0x40008000800400000404000040000000008002000a010000090000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40008000800400000404000040000000008001000a010000090000000000000, 0x40008000800400000404000040000000008002000a010000090000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 6
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800400000404000040000000008001000a010000090000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008000800400000404000040000000008001000a010000090000000000000 (by simp)
  refine peel_all [52, 55, 76, 85, 87, 100, 115, 154, 174, 182, 206, 219, 235, 250] 0x40008000800400000404000040000000008001000a010000090000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800400000404000040000000008002000a010000090000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008000800400000404000040000000008002000a010000090000000000000 (by simp)
  refine peel_all [52, 55, 76, 85, 87, 101, 115, 154, 174, 182, 206, 219, 235, 250] 0x40008000800400000404000040000000008002000a010000090000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
