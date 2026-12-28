import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1546a128e)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x1201c02803))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x19226444809) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21dc33857) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x63e)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfa1b43584d) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1fa1f43685d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1762bc568ab) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1706d95b0)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xe21a433849) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1a625449883) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1f43d85b) (leaf 0xccd92242))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1fa3ec7587b)) (.fork (leaf 0x1ce2a453887) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x19a32462845)) (.fork (leaf 0xe21bc34851) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23bc74871)) (.fork (leaf 0x17626c4981b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x11621441803) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2023f47c881)) (.fork (leaf 0x1da2b45282d) (leaf 0x13ee764ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 46 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(finish h)⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(prev h 54 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 125 [126, 117, 61] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1626bd296)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xda19431825) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d2394718a5)) (.fork (leaf 0x15a27446885) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f22043c877) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d46c879)) (.fork (leaf 0x16a2b452825) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xe21bc3584f) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1161ed)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c698cb)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1857032aa)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1d21c434829) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23a4648a9)) (.fork (leaf 0x16a2744c895) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3646b8d3)) (.fork (leaf 0x10c17b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1622a452889) (leaf 0x129e4c496))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ae32463847)) (.fork (leaf 0xfa1e43a835) (leaf 0x11c808))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6b85f)) (.fork (leaf 0x12e23c43883) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x60040)) (.fork (leaf 0x1822c456831) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(inc h 50 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x15b6af55c)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1c619431823) (leaf 0x6a0940a805))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1d639471863)) (.fork (leaf 0x19a23445885) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1141f7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21b42682d) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x10d197) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1f23846c899)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1d62b45582b) (leaf 0x13165b4b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x153876)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xf21a432849) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1b235469895)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xd0599244))) (.fork (.fork (leaf 0xb214424809) (leaf 0x110a1f)) (.fork (leaf 0x15229c52889) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xb7567236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23b458871)) (.fork (leaf 0x13a26c4a81d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3744e85d)) (.fork (leaf 0x3105209411822042804) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x20238460881)) (.fork (leaf 0x1822c4578a9) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 48 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1696cb29a)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xee1bc33863) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15e27c4780f) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c234464851)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xc958b240))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x400608be1782c050040)) (.fork (leaf 0xfe1c43782f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1762744d893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1021f43c871) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1622b45288d) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x18ff182b0)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xde1ac3184b) (leaf 0x15229444885))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1aa2744a885) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021f43a85d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xda13425845) (leaf 0x2023f47687d)) (.fork (leaf 0x1d22a444829) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ea1f43a835) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1c629c528a3) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x19226444885) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x7c078)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 52 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 63 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1576a7290)) (leaf 0x1762cc51893)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x9211404805))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623c45883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a23346288d)) (.fork (leaf 0xfe1dc33857) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a29451885) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1822fc5b83f)) (.fork (leaf 0xe21b43284d) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1f23646a899)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x12581a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1762b45588b) (leaf 0x1306594b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1776e72a2)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd219c24829) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d239c648a9)) (.fork (leaf 0x1a62cc4b893) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1ae34c49853)) (.fork (leaf 0xfa1ec3583b) (leaf 0xced96242))) (.fork (.fork (leaf 0xa212423845) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x19231442845)) (.fork (leaf 0x1e21c436831) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1e23b4748b1)) (.fork (leaf 0x10f19b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11a22442883) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023e4788e1)) (.fork (leaf 0x17e2c45788f) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x165ec4298)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c234466891)) (.fork (leaf 0xf21d434859) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3483905a0ac14a28842024) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x2023045f841)) (.fork (leaf 0xe21bc3384f) (leaf 0x119882))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3c4778af)) (.fork (leaf 0x13e2744d893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021fc3c871) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1578fe)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xf61b435863) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1aa2644a885) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15229444829) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1ea1e43a835) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d45a875)) (.fork (leaf 0x17e27c4b88f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3846f85f)) (.fork (leaf 0x15226444887) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x6604c)) (.fork (leaf 0x1822c454831) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 51 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 82 [81, 86, 90, 66, 114, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x15eeb6294)) (leaf 0x1ea2d459835)) (.fork (leaf 0xda1a432863) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d638c51863)) (.fork (leaf 0x15a24446885) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1be3446788f)) (.fork (leaf 0x1021e43b875) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc74879)) (.fork (leaf 0x16a2a452825) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda1942682d) (leaf 0x2023f4708dd))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1b22644a889) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b23244c859)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1548f8)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xf21c434829) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23c4748a9)) (.fork (leaf 0x13a25449885) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea354698c5)) (.fork (leaf 0x102a03) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1d22c4548a7) (leaf 0x128e4a492))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x10f1c5)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1e234458871)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c237c6d85f)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x105159) (leaf 0x54028)) (.fork (leaf 0x1622b454891) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 49 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(filled h 19 (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x16ced229c)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xee19c31827) (leaf 0x16e29c1b827))) (.fork (.fork (leaf 0x105133) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a22c44888f) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x10616f) (leaf 0x11a804))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x10d1ef)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2022043c841) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2023fc708c1)) (.fork (leaf 0x1622b44682d) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2b9)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd618c2582b) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d638c658ab)) (.fork (leaf 0x13225c49887) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d43685d) (leaf 0x124818))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b63346584b)) (.fork (leaf 0xfe1e43b867) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1c62cc538a3) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x15226448889) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762d459893) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [19, 27, 83, 91] (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x148860)) (leaf 0x16e2cc51893)) (.fork (leaf 0x1be1fc2f857) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x400708de1b834050060)) (.fork (leaf 0x13623c4688b) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21dc2b837) (leaf 0xc057923a))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15229451885) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda1ac2682d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1ae2644b887) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15a2ac5188b) (leaf 0x12fe584ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x173ee02a0)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xf21a433849) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a626c4b893) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1aa34c49853)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x16e29c51827) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1aa32462885)) (.fork (leaf 0x1e21c437831) (leaf 0xb55632c4))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1e23bc68871)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fa3846e89d)) (.fork (leaf 0x12621441803) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2023f4788c1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 55 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x14c8e8)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xea19431825) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1da394718c5)) (.fork (leaf 0x13a2344280d) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e43a869) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23a46c879)) (.fork (leaf 0x1ca2d452885) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1101bf)) (.fork (leaf 0x1de1c43786b) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021fc3e871) (leaf 0x12689c))) (.fork (.fork (leaf 0x104151) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x15a2ac5288d) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x188f0a2ac)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1d21e434829) (leaf 0x1021e438869))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23a454869)) (.fork (leaf 0x13a2644a815) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c69897)) (.fork (leaf 0x1fa2043e87b) (leaf 0x123896))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1622a452829) (leaf 0x12a64d498))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d232462889)) (.fork (leaf 0xf21d432835) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c237c6785f)) (.fork (leaf 0x18e29c47887) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc3)) (.fork (leaf 0x1822c454891) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x14a8e4)) (leaf 0x1ea2d459895)) (.fork (leaf 0x1c619c31823) (leaf 0xd212414809))) (.fork (.fork (leaf 0xe210418811) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744688b) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x106a0b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x16a2a452885) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1da1c43682d) (leaf 0x2023c4708d1))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b895) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1c23644c859)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e6f52a6)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd219424829) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d2394648a9)) (.fork (leaf 0x13225449885) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xd159b244))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1161fb)) (.fork (leaf 0x15229c52829) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a468871)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fe3846f8db)) (.fork (leaf 0x3105209411021441004) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0x4c018)) (.fork (leaf 0x1e2304588af) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 58 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x14e8ec)) (leaf 0x16e2cc53897)) (.fork (leaf 0xde19c31827) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1622444788d) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1e238468891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xca58d240))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x15229c51827) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x400608be1782e058040)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1762744d88b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021f438841) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023fc788e1)) (.fork (leaf 0x1622b45282d) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x2b5)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xf61ac3184b) (leaf 0x13a25446885))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1fa2043e86d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e3346584b)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1c62cc528a3) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x116a2b)) (.fork (leaf 0x1922a444885) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2702e03c04005006)) (.fork (leaf 0x16e2d459833) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x157ea854e)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0x1c619c32863) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x13a23445885) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1da3346288d)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x10d1f7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1fe3045f89f)) (.fork (leaf 0xfa1c43684d) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1ae2644b817) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1c236464899)) (.fork (leaf 0xfe1dc3785f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1762b45582b) (leaf 0x130e5a4b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1528f4)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe21a432849) (leaf 0xa213424845))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a62cc4d893) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x122814))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10ea1b)) (.fork (leaf 0x1131a7) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ca33462885)) (.fork (leaf 0x1e21c428831) (leaf 0x11b806))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23b4688b1)) (.fork (leaf 0x13a26c4a88d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x18a23444885) (leaf 0x1288a0))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023e4708c1)) (.fork (leaf 0x1622bc568a9) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 47 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x14d8ea)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xee1a433863) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10e18d) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e2384688c9)) (.fork (leaf 0x1f21e43a859) (leaf 0x120810))) (.fork (.fork (leaf 0xca13422805) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1161a5) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1de1c437867) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021fc38841) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x158880)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xda1ac3182b) (leaf 0x1021fc3c877))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1ae34c63897)) (.fork (leaf 0x1fa1f43d875) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10314b) (leaf 0x2023f47a87d)) (.fork (leaf 0x1622a444829) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xfa1d432835) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1922a444887) (leaf 0x12a824))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x73)) (.fork (leaf 0x1e230458831) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 63 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x14b8e6)) (leaf 0x16a2944a835)) (.fork (leaf 0xd219431825) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19a2744888d) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21dc3a859) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1f23d4748d9)) (.fork (leaf 0x16a2b452885) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1da1f43682d) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe214424811) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1131ab) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x15587a)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe21a424829) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23a4648a9)) (.fork (leaf 0x16a25449885) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1ea35469895)) (.fork (leaf 0x104a07) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x15229c44829) (leaf 0x12964b494))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1e43a865) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x12e23c44887) (leaf 0x129822))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x5b036)) (.fork (leaf 0x1822c456891) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x14f8ee)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x10a133) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1a625c4a893) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1121d1)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x121812))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021c43786d) (leaf 0xb3d60234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1b62744d81b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x10e21441803) (leaf 0x12781e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1da2b45288d) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0880f) (leaf 0x2bd)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21b43584d) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13225c49817) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f23646b899)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1d63346584b)) (.fork (leaf 0xfe1e43b837) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746c8d1)) (.fork (leaf 0x1922a44c889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x16a2cc51893) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 71] (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1546a1540)) (leaf 0x1762dc59833)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0x820c416829) (leaf 0x400708de1b034050060)) (.fork (leaf 0x11e23445883) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a23346588d)) (.fork (leaf 0xf21dc33837) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfa1b43582d) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e2644b887) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646a899)) (.fork (leaf 0x1fa1f43683d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1762b4558a3) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1508f0)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xe21a433829) (leaf 0x1021c420831))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a62cc4a893) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1b635469853)) (.fork (leaf 0xfe1f43d83b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2a453827) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21bc34831) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1c23746689d)) (.fork (leaf 0x14624c42883) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x2023f4788e1)) (.fork (leaf 0x1da2b44682d) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 46 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x14c868)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xea19431845) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19a27446885) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e2384688cf)) (.fork (leaf 0xf21dc34859) (leaf 0xc6585308))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x2023e474879)) (.fork (leaf 0x15a29442825) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xe21bc3582f) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3605009912c25044018) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1021fc3e879) (leaf 0x12681c))) (.fork (.fork (leaf 0x102151) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1622b45582d) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15687c)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xf21a424829) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23a464869)) (.fork (leaf 0x1aa2744c895) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021f43d875) (leaf 0x123816))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1d22c4548a5) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce32463847)) (.fork (leaf 0x1ea1f43c875) (leaf 0x11c888))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1fa3e47a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x14e25c47887) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x43)) (.fork (leaf 0x1e22c456831) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x14a864)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1c61ac33863) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1ca38c51863)) (.fork (leaf 0x15a2744688b) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x105177) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x15a2a452825) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1da1c43684d) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13225c4a889) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1f23846c859)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1762ac5182b) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1538f6)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf21a432829) (leaf 0xf21a42c849))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23a472869)) (.fork (leaf 0x13a2644a893) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1ba354698c5)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1141fb)) (.fork (leaf 0x1d22a4538a5) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3105209411821441004) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x42004)) (.fork (leaf 0x1e22c4578a9) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x14e86c)) (leaf 0x17e2dc59897)) (.fork (leaf 0xde19c31847) (leaf 0x620b414825))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1d239c718a7)) (.fork (leaf 0x12223c46889) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1e234464851)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x15229c51887) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x400608be1782e050040)) (.fork (leaf 0x1de1fc3886f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x13a26c4981b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021f43c841) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1da2c4568a5) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x2b3)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xde1ac3182b) (leaf 0x19231444885))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1fa2043e875) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023f46e87d)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x12ce524a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d633c668cb)) (.fork (leaf 0xea1942a835) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1c62ac528a3) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1101df)) (.fork (leaf 0x13222442809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7f07e)) (.fork (leaf 0x16e2d459893) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(start h 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x157ea8290)) (leaf 0x16628c49833)) (.fork (leaf 0x10aa13) (leaf 0x11221404805))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x400708de1b836068060)) (.fork (leaf 0x15626c4788b) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1dc33837) (leaf 0x11e80c))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x16a29451885) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1fe3045f8af)) (.fork (leaf 0xe21b43282d) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16e2644b817) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23846c8c9)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12589a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1d62ec568ab) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x152874)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf21c434865) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1a626c49883) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b634c49853)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb214424845) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa33462885)) (.fork (leaf 0xe21a428831) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1e23b474871)) (.fork (leaf 0x11519b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x14a23444885) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2023e4788c1)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [81, 73, 25] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x14d86a)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xde1a433863) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea394718a5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c234466851)) (.fork (leaf 0x1f21e43a869) (leaf 0xc8589310))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10e1a5) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x20230458841)) (.fork (leaf 0xe21bc3382f) (leaf 0xb0559232))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3c47786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f636c6989b)) (.fork (leaf 0x1021fc3c841) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1da2b45588d) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x18c7112ae)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xda1ac3184b) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x13225442815) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1ec3a83d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1d22c454889) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfa1d432855) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c237c4f85f)) (.fork (leaf 0x19226444887) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x70060)) (.fork (leaf 0x1e22c454831) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 88 [84, 120, 24] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x14b866)) (leaf 0x1ea2d452895)) (.fork (leaf 0xea1a432863) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3a4728e3)) (.fork (leaf 0x15a2744888d) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1de3446788f)) (.fork (leaf 0xf21dc3a869) (leaf 0xc458123c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e47a879)) (.fork (leaf 0x1ca2a452885) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xfa1b42682d) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3b45686d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x181efc2a8)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1d21e438869) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23c474869)) (.fork (leaf 0x16a2744a893) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1aa34c62895)) (.fork (leaf 0x10317b) (leaf 0xd259d244))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023f47d87d)) (.fork (leaf 0x1d22a453889) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1111c5)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x108159) (leaf 0x5a034)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x14f86e)) (leaf 0x17e2dc53897)) (.fork (leaf 0xce18c23827) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x108133) (leaf 0x1ee39c718c7)) (.fork (leaf 0x340580a012223044010) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1101d1)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x16e2a453887) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0x108a0f) (leaf 0x11a884))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x114a27)) (.fork (leaf 0x1762744d81b) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14621c42883) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1da2c45682d) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2bb)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1c43686b) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e2644b893) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1b235c64899)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12de544a6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1e43b857) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c62cc558a3) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023846f8d9)) (.fork (leaf 0x19226448889) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1762d459833) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(start h 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x156ea6290)) (leaf 0x16e2cc51833)) (.fork (leaf 0x1be1fc2f84f) (leaf 0x5209404805))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x400708de1b836050060)) (.fork (leaf 0x15623c4688b) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da344668c5)) (.fork (leaf 0x1ee1e43b837) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xfa1c436865) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13225c43817) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1b235464899)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x15a2ac5182b) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x151872)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xf21a433829) (leaf 0xfa1d41e835))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a625c49883) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1ec3585b) (leaf 0xce595242))) (.fork (.fork (leaf 0x107147) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e2bc53827) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1ca32462885)) (.fork (leaf 0x1021c436869) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23b4748d1)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fa3846e85d)) (.fork (leaf 0x14621441803) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023f4708c1)) (.fork (leaf 0x1622bc5588f) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 47 [39, 63, 111] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1656c3298)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xca18c22825) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1da394718a5)) (.fork (leaf 0x19a2b446885) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e2384688cd)) (.fork (leaf 0x1f22043c875) (leaf 0xc758730c))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1822fc58841)) (.fork (leaf 0xfe1c437867) (leaf 0x119802))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f636c698cb)) (.fork (leaf 0x1021fc3e841) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x107151) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15787e)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xde1b435863) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16a2644a885) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1d22a452889) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d234464889)) (.fork (leaf 0xf21d42a835) (leaf 0xbb56f238))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4d88f) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3846f89f)) (.fork (leaf 0x13222443885) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x64048)) (.fork (leaf 0x1e2304588a9) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 51 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x15e6b5294)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1c61ac31823) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1ce38c51863)) (.fork (leaf 0x13a24446885) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x108177) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfa1b43282d) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1f236464899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1762ac4582b) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x154878)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf21c434849) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23c4748c9)) (.fork (leaf 0x16a2644a893) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba35469895)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1622a453889) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x10e1c5)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a458871)) (.fork (leaf 0x1ba2744681d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3105208c11021441004) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x104159) (leaf 0x4e01c)) (.fork (leaf 0x1822c4568a9) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 49 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x16c6d129c)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xee19c31847) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x103133) (leaf 0x1de39c718c7)) (.fork (leaf 0x1a22444788d) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e238468851)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x16e2bc548a7) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10416f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1b62744d88b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e438841) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xba15429845) (leaf 0x2023fc788c1)) (.fork (leaf 0x1da2c45688d) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x2b7)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf61ac3182b) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63ac718ab)) (.fork (leaf 0x13e2644b893) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c23646b899)) (.fork (leaf 0x1fa2043e83d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fa3d47687d)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x12d6534a4))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d636c668cb)) (.fork (leaf 0x108175) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1c62ac538a3) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x19222442809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1762d4598a3) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(start h 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x15aeae55a)) (leaf 0x10f1b3)) (.fork (leaf 0x1c61ac32863) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ce39471863)) (.fork (leaf 0x15a23445885) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x112a23)) (.fork (leaf 0x15a2a452885) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1c43682d) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1c236464859)) (.fork (leaf 0xfe1dc3783f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1d62b45588b) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x17aeee2a4)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe21a432829) (leaf 0x19231c24847))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a62cc49883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x122894))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10f1fb)) (.fork (leaf 0x1622a4538a5) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x19a31442845)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x11b886))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23b468871)) (.fork (leaf 0x1ba2744d895) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746689d)) (.fork (leaf 0x18a29444885) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023c4708c1)) (.fork (leaf 0x1822c4578ad) (leaf 0x143856)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(prev h 48 6 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 57 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x168eca29a)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd219c31827) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x1660dc19823) (leaf 0x1de3a4738e3)) (.fork (leaf 0x11518d) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1c234464891)) (.fork (leaf 0x1f22043c869) (leaf 0x120890))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x15e2a4538a3) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x400608be1702c050040)) (.fork (leaf 0xfe1c43784f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13a26c4988b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2022043f871) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1da2b45582d) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x158900)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf61bc35863) (leaf 0x13225444885))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16a2744a885) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1ee35c69897)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xa213425845) (leaf 0x2023f4768dd)) (.fork (leaf 0x1d22c454829) (leaf 0x12c6514a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1d42a835) (leaf 0xbc571238))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x15226444885) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 52 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 89] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 63 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x161ebc296)) (leaf 0x1ea2d452835)) (.fork (leaf 0xea1b432863) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d2394718c5)) (.fork (leaf 0x19a2b44888d) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1c2344678cd)) (.fork (leaf 0x1f21e43b875) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23d474879)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe1c43786b) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1131ed)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1622b45588d) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1558fa)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1d21c434849) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23a454869)) (.fork (leaf 0x13a2644a885) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x10617b) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1d22a453829) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae32463887)) (.fork (leaf 0xfa1e43a855) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14e23c44887) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x5d03a)) (.fork (leaf 0x1e2304588ad) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1706d929e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xf21c434867) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a626c4a893) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1151d1)) (.fork (leaf 0xfe1f43d86b) (leaf 0x121892))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16e2a453827) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19a32462885)) (.fork (leaf 0xe21bc36851) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23bc748d1)) (.fork (leaf 0x17627c4d81b) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c23746a89d)) (.fork (leaf 0x14622c42883) (leaf 0x12789e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2023f47c8c1)) (.fork (leaf 0x15a2944682d) (leaf 0x13e6754e8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x2bf)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xe21b43582d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x19a32c4584b)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1f23dc5b877)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023846e8d1)) (.fork (leaf 0x15226444809) (leaf 0x12b826))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1762dc598a3) (leaf 0x153ea053e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9066de8241848236fa00cc01905670a6c159c01b056736e4159cdbb0567368c159cda505670acc171cd5705c735cc171c2d705c7366c170cd8905c330b46c542d79af23612159cda50567368c159cd4d056730a46a7401b8536006e00d8d5c85370a6c159c2b91a8d0a6e14d82b3847e34da14dc23b05370a6c6934019820a006211dc105047708ec68a4105820a0ace11e8d00820b0414159c02305670a64159cceb056733b4159cce10567338c159ccd3056732fc159ccb90567302c65d401980320ace11d82b385360ace00d82b385720ace11f82b39b420ace6bc82b39b0a0ace6cf82b39b160ace6c482b39a2a0ace69382b39a6e0ace6a382b39aba0ace6b982b39aae0ace6ac82b39a9a0ace6a782b39a8a0ace69a82b39a4a0ace68982b39a160ace68682b381a20ace3668bd68037006c159c2b91a91006e00d82b3847e34e200dc29b0037006c694429b84760a6e1708d18847708ec14dc23d1a0508ee082823b85ae33c2082c023020b0acc66a4023999a008e11d8cce80330064011cd791b0d0066011801985c2006600d80198572006611f8019847a006615980199aea00666bb80199ac600666b28019820a006668180199a32006669480199a7200666a480199ab600666ae80199a9e00666a380199a6e006669380199a2a0066680801980320a6e66a829b99d60a6e671829b8d262f5200ccccd00330064667410585ae0416159810599de0416678810599c6041666a8105820a333a011c29b00470ae4011c23f0047006c011c2e1004708f4011c2d700470acc011c2990047357c011cd6100473534011cd49004734e4011cd290047345c011cd190047342c011cd03004733bc011ccf100473384011ccd70047008c171ccb9197d0b8611e82e185c6341211eccf9047b08f467d429b85720a6e14d8d4a857334f415cc0031a7d0a6e11f829b853634ea11fcd2d047f08fc697429b80360a6e14d8d2a80370bb400dc2e30037346c00dcd1d0037342c00dcd05003733e400dc01b19f50a6e14d82b985da347a14dc2b905370a6c68442b985c20ae615c8cf685c30b9c170c2e119bd0b9e17782e785ce332a177d07f05df41f465b42ed85360bb61718d0685370ae414dc29b19e90ae617082b985723372170c2e705c30b8466442e7a0fa0b9e83d8cb485c70a6c171c2d719e50a6e15c829b8536336a15cc2e105730ae466342e1a0f60b8683c8cb285af0a6c16bc2b319b10a6e15c829b8536331215cd079057341dc65842b385360ace14c8cc2853741dc14dd075195d0a6683a8299a0e632b214bd049052f2fb4823400b80163ce2149c00b1e6d0a460058f34851b002c799428780163cc213dcf2f00172f8c79640098012002e631800a84e30024138cc610015001e004800798be002a002c005000f3174003426d800a09b662d800684cb0014132cc59000d096600482599862002a001c0050007309400340018002000e611800284970004125cc21000509060008241983e000a11fc001047f3074001423d800208f660b80028477000411dcc13000508e65f7823997ca2ffa11bcbed046f2f8c5fe423597ca08d65f78bfa84672f8c119cbed17f108c653c800a845f29d4005422b94e6002a10bca6f00150856535800a842729a4005420194ce002a0ffca3d001507ee51c800a83f328cc00541f79456002a0faca27001507ce00581f3942e00220f8c00b03e3283c00441ef9356001a0efc9a7000d07664d2800683a7268c00341d19342001a0e3c99f000d06fe4b78006837b25ac00341bb92d2001a0dcc965000d06de4b180068367258400341b192ba001a0d7c959000d068e4ab8006831f2554003418d92a6001a0c5c951000d061e4a78006830b25340034183800e060e4a5800482fb001c0bec949000905ee003817b928e00120bcc00702f325140024175800e05d64a1800482df246c001416b8df2002a0aac6f70015051e37a800a82871bc400541298dd2000a093c6e70005049632780068247193400341218c96001a08fc649000d047632380068237191400341198c86001a08bc63f000d044e31e8006822318d400141078bc6000a082c5dd0005040e23b8008820311cc00440ff88e2002207ec46f001103ee236800881f311a400440eb88ce0022074c43b0011039621c800881c310d400440dd88660022069c431001103262178008818f10b400440bb8856002205cc427001102c621280088153107c00440a3883a002204fc41b0011026e20c80088133002404cc4170015025e00480978826002a04ac009012b104400540938012024e206800a81230fb4002408f87ce0012046c3df0009022e1e6800481130f2c002408787920012042c3c70009020e1e1800481030efc002407f8776001203ec3b5000901be002806f875a001a036c00500db0ea4003406987120002033c387000101961c2800080c307e4000405f83ee000202ec1f30001016e094800880b3049c0044057824a002202ac1210011014e08f800880a3046c004404f82320022026c117001100fe07e8000807b0264002403b812e001201cc095000900de0478004806b0234002403381160012018c001006301f4001402980b60002010c0570001007e02a8000803b014c000401b80a2000200cc03b0001005e01c8000802700dc000401180660002006c0310001) (ReplayFast.packedGroup 6 0x2f642bbc13903c115ce5ec8573829215ce0a6857397a615c62f787728adf1f7c45c456780e2131a2b1c31d06f1157e5f9855f85ba157e27e83b08ab725fc2adc973046915665eb85598dba156663a86da8aaf07842abc1eb0aaf014c2abc0fb046d15560768bd683e712440f041f183e607c60f88555896615562918bf28a8f2f742a3c7ef0a8f2254428454585ba151616a854585be15165f9854597be151659c8ba08a5f2fcc297cb390a5f21fc297cbad17410d4e1a98be68a5b2f5c296c6dd0a5b31fc370452b855e14ae16c83168a532a94294caa30471138e27084e389c6208a291caad0a472ac411c4521855e145e16c831287cf1cc41f34513925a144e49884ce8a232f84288cbcf0a231f7c456419397b2064e22c81928a1f2f4c287c6230a1f22fc2e8450d872a133a285c13d0a171c645ec44f3826e13ca284c20b0a13123c284c5b5099d1406172850185b2140623084f78fde2f7a27ac19317b113ce09c84f3827a13ce5e984f18cde208a26fc46509ad133609784cd828a11921f4cbdd07d30fa442844cb84a6132e5748822898f0b24263c20b098f123c0f04423939e108a25fcbd7097f270c36c448189023f4a23cc479203d12ee2408fd4895b12047eb449d88f24082249cbd7092726cc249c6b90db512067e7848184da3f4223cd01b08f309c480e427997ba09e616e827888ef10f423bc23508ef1fcc416447585ba11d65ee847585ba11d616c847585ca11d65ef84758fde213a219c4331fcd11ce2198fe888e310cc7f5446fa07611be259903c88db081c236c7e7033511ae12b8bda83632f5c0d8c6d903631b6c0d8c1b108d7045c11a446997c211a62dc846984160c4a233c20b062510a6003842888cb129c232c49f046d11864388bde887b196c21ec67304690a061408bdc88772f6c21dc4e104ad06560ca8bd8818b1aec062c0c517bd0d664568be086af0d645f3408386ae2f9a040cbf301030204041c0830b3905c639f817182e22f7221cc1a9087312140f14437936210de4de8234886b2f6c21ac21904c110ce7f18433800a3f92218c4e9085f2bc45ed43b58f260ed2216c451085110ae16e831681f303e4215c10303d1109e2cc842781fa1672212c9c108472a5c5be4421827a10861298822883f278411a441d936e10764e58234840f081c20ec7e917b1106e5cf8bf288332f6c20cc7ef1055105e05284178cce105e330841781da10560388bd288271fbc415441197e610465cd841183a62e82026cbd9009b0644026c193009b0134207c0e1046d10364c2840d92f208d2205c04706a5102654c840989262fa2203c0fb080f040426b440189ae100662b84d087f7044c11a43f5837a08d21f7c9d5046909460528251827a0946128882287db08d41f6c7f307db19ec42743eb97d60fae4c88bd487d30ebc1f3c73d04710f965f983e5970e0f964fb8b9e87c72cdc5cf43e185aa0f86174833887bf081426743dd8bb22f4a1edc93117d50f6657f83d995f20f665ee83d98a1a2fca1ebc45907af116c1ebcbd907ab17f43b943cd95c22e121e5c4e1079713a45c243c98e220f26380823882a305440f043c78a8a0f1e5a48bf2878b07a41e1c1a1078306a411b43bf97be0efe5a183bf8d8a21c21ddcbd70777271c1ddc9c1077703c41dcc07917d10ede2cf8bf2876b1e641dac1a5076b08e41dac271046d0ece12e8bda876316745f943af97ba0ebe39883af8fe221421d6cbdb075b1c541d5c66710450ea64568be0874f22b45f0435b86b62f9a1d2cbe1074b084418943a3a0e24202000c0011f610e860008fae873700047d6439980023eaa125c24b1ce10e461258e6e871b092c736438b849639aa1c4c24b1cd10e1e1258e66803300646fe42b3856637a21c2c2b31bcd0e0e1598de486f70acc6f1437785663782120c2411b910dd61208dc686e709046e243718482370a1b7c2411b81006e00d8db686d7006c6da429b853636621b4c29b1b2d08ee11d8d6e86cf08ec6b642e785ce354a1b2c2e71aa10ae615c8d4286c70ae46a0423f847e34ca1b0c23f1a6104160828d2280f701ec688435f80f6343a11ec23d19fd0d7611e8cfc8047008c66943518046334214cc29919810d3e14c8cbe869741cc655434997de2d2a1a3cbef10190d165f6855686872f8c1b4434183460d064d7823484c309845ed433b97a60cee012833b9802009a19cc8b517c100be0178bd2866b13f45ee43338fde0cce3fd827f84fe2f72198cbdb06531c34411432397e20c8e5708b2e8337066c5ec430597c20c16161831086071cd4181c74304710be65f382f9924e0be649b82f997d20bd618e835285e727145be42ef96722e02176ca8b05db2a34176c13705c7080c0f042d7894a0b5e256823680033e9c000c0011f51092e731824b8496399200dc29b0037367400dc01b05ad0a6e11d829b85360b8a00dc29b0037006c6b9423b85ce08ee11d8d54853708ec14dc29b1ab10b9e6a682e79a9e029605282e797ae0b9e3328bd4814b0294173cbd305cf19ac5ea42e39ae20b8e6bc8d82847708ec171c2b91a8908ee11d82e3847e34d211dc105047708ec692410580f604160828d1280f7342c03dcd0d00ef01ec03bcbd700ef189403bc07717a500661598019803237aa159cddd056709646ef401980320ace6e68dda8033090400cc0191b95)) (q (ReplayFast.packedGroup 6 0x1c4e5ec871394b21c263f387728b131624384cbd50e1326445f5425797b6095e05282578cbe095e35f82568e0f1bec17646ff9372183237ec5ef17a51a965ea86a597b21a963ba86a590761a9237dc0770df701e436c41fb83f608e237cc5e504bd1bde31081e48deb048c11a46f397d61bce50286f38db21bce36d86f383b210f2378cbd90de30644378c14100991bbe16a83128ddb2f6c376c7f30ddb195c41646eb8e2a1bae38686eb8e321bae5e986eb80e2078a374c3e70ef91b9e57688228dcb1ae423046e193aa281236fc7f110591b5e5f986d78a862f7a194c32917b51b564bb84368c932f6c324c7f30c9116262b685898aca16265f8858987a6162622b8530872f0e5c2c4c58917451b4e08c84608da3046c368c11f08c11b365ee86cd90021b3633d884e8d97249c365cbe90d9701cc2dc46c9813a08ca363c7ef105916e649385b98b721b1e18e8be88d871ac4361c6b904691ad611086b48d7f05245e946bb8fd61aee3f383128d6b04c412f45d58baa2f4a16fc2df0d6b22845ee46af97e21abe23185308d571c4c355c70d08d51aa64e086a997562e0220ccbd908332f6c20cc4190d531dec354caed07cd0d3e2f7834f8be60d3e5ec834f826e0d3a353cbc317d51a8e331860c86d724ac1b5c9270a110d3e101819085670304119429987ce2142120cd791b01006600c801b8566006e00d82419b9a3762011c02304830a64120c34b048332a4120cca704830d3c120ccb90483301465d401b8482006e00d836b86d20dae6c5836b9b120dae1b586a39b461a8e6168da48d4339cc350c2071ce90b6e35082db97be0b6e35182db97c20b6e78482db85b63c1a350c6a10d4f2fcc353cf090d4f226c78346a39e121a8e2e68f068d433c24350c2e51e0d1a7e7e2869f84ca3f1a1ffc3ff0d3f2fa434fcbeb0d3f27047f743ff8d3e0ffe5eb83ff9fde0ffe1ff8fec8d3f3fbc34fc9d11fd91a76809869d800e405234dd0250d37116c8114691a0561a46004902c8d174174345d05f0d171a2c347cb4517bd1a2e82f868b8aa24172343d04b0d0f1a1c345cbf10d1710c48264687a0961a1e571904c8c674144319d0530c6718cc320c39717e518ce31986418c822fc212ec21904b91a0e11b868388ca1a0e22184d08cff195411a467588ca0eda2f5c4cf0bd707a42f5c4d30bd7028c2f5c1310bd519ae098823682d3047411a416182d205860b08bf48ccb3cec332c8c11e79193e38687728c9b05240f1464b82b213d2324c6571051160e2c183d68c8f213c5ee463b97be18ee360863b8ff21182187c30f17c118d65ef863590f218d2300c6010c75191600282348c871fd4321c22d17b91906828864189fe414a31fcbd30c7b04cc31ec14f08c918ee247845e8c7320b45ed4637a0d241aa31ac7ef08c113ce09b84f389e62f6a319d0510c670f648294631939e2e02317cbf10c5f140c29a42a7854e2f7a316c15b0c5b055c5fa433d867a2fd20b6c15d02db05b411b462b892e08da313c2050c4f04dc0f44625891e07a230fc1490c3f01c40f5461d9ac618763458d648177134c05dc0bb099d179e6ff85e78e7e380222fc5e703d1116e22d845f88be18765f8861d94c62f9a2e8c5d117a5186e5f9861b872e186211ec355047b30241ad407b847a01ea302cbd70c0b01c4302461997422fca30bc5ef0ba118565ed861584321702309cbdb0c2704dc12f46119e7618464678f3c8c07086413045f98c0617e2307cbdf0c1f088c307c0b30551073e0ed81cf839e134a306c67b0c1b1a2411a460b8a9e08ca304c1e30c1331040f5460780ee181e03c85f88c0b02842aa420d97462fca103c20d040f081c5f0420f841e181624781e48c072fa4301cc77122d18063cc860183562f7a2fdcbf30bf72e742fdcc87174517e64898be88bef2e745f945d381422f4a2e6c5d30b9917b626985ed899e17b607e85eb817608da2f4c4e90bd313845c145e7981a07922f2c87f0bcb221c2f2cbdf0bcb08645ee45e38fc6178e3ef83128bc321445ee425f84be2f6a278c71509e1177e03885df826607821ebc45707af0f5c5f345dd8166177605e823282b305940acc159046d176610c85d9845a20b22ebcbdb0baf086412f45d385d2174e4408bde85d72fac175c9af05d7276450242e585ca0bae17585d397c217364448bdc81db01e407643cd96720f365d383cc8b9325ec2e4c987046914ce4cc8533932e14ca062cbc5018b2a2c5be40c38186031606282328b872fac2e1ca050365170615a85c1826e09820b1c15f02c7058c5fa45bf90fe22ca2decbdf0b7b0aec1524397872e16f65838bdc8b772f5c2ddc07301dd16e649385b9926e0de61bc8be88b3f0ca45ed433380a60cce0d0833386662f7a1ddc9c5077516760b982368b2f1b845eb459589ba1656192842c897f01dc25fc071097f01d425fc4bf17d1154659d85518aa22fca019c0330b2b30240174507965e2fc21cbc3d9072f141c5f8403397a600ce01983978072009a07bc0f717ad02365f4808d872e02365f5808d925a02365f3808d863a02361bc808d811a0dfa2c9c6a517a90e5e4998397872e2f9a2c8cbdd0b2309f42c8c7fb0b2308b45ef427d84fa2f722c6ca5f0b1b29642c5c53317e1160e3868bd88b031fbc2c0c7f50af30a945ef42e382720b8a2bbc7df0aef1f9c2bbc7ed0aef) (ReplayFast.packedGroup 6 0xe623b3cf9707311d8e3b18f54847f08fc7a14763847e3cfa005cf2b00151d66794800a85273c9c14942919e460a42146cf2105190a1e3ac828684f73c74143423f847e09ea3acc23f1e3d0e2e77a838a87133bc41c443879dde0e1a3aaceed070d0dde77583768ea73ba41bb42db8ea60b6a1b7cee505b508fe11f836e8ea708fc77347519d9e1daa3a7cecd0ed51d36765876e8e973b243b747479d8e1de23a0cec50ef11cfe761879a8e773b043cd47398e721e721b2cebd0f3908fe11f83648e733afc11fc23f1d411a86752823f847e3a1a34fc23f1d15092e72f824a8d3b398412543639cba0d8a34dce5b06c50d8672c83608d23395c1b0435f9caa0d7a347ce5306bd0d76347835c86a3393c1ae423f847e0d42347ce51047f08fc71a46879c7208fe11f8e1a8c67387c11fc23f1c0512ee703823f847e37c2256c23f1be90e166eb8384870737541c1437b895a0dea173cdd106f508fe11f82e6895b08fc6e943759b660dd224ecdb106e90dce6d78372890336b41b9437189020dc215ccda906e108fe11f82b8890336ac11fc23f1b19090611f8d90847708ec120436786ce090211fcd7d047f08fc6b3407b847e35aa011c02300f50e8e83683a288f341bc1d1434b994e0d2a239cca906950a5e3198297852e1a1a238c4710e7d10ce219869088e311c43a0443388661a6a238c471093910ce219847888e340443a34433a01e1a721ffc4330e950e461c8874c871b0e341ff4433890211c21c8c39108e50e361c68432890312047f0439187223f7a1c6c38d1fb9120634784ac87230e4425d438d871a1202347cfc30e9d0e467e08750871b3efc34f427b9e3609ea1c5c7590e710e263b18752870f1d9c3aa43778f221e2216dc79505b50dbe3c3836f9dc61e3a1b2cebb0f2d092e125873a86c70e443c04361871a1e121afc38b0f3d0d761c487a086a31a841a8ce4d070d0b9e6e783768573369c1b74105820a0b9a11fc23f06c9041608282b8847f0d441b14105820a08fa1a8c36106a334841a8c35f06a333941ae434b86a20d2e1a58cbc8aa3154434748438e3e2f9a379c6f317ad11de23b8bda88d32f1c23447358e6a2f62377c2ad0ddd1c66386871884af198412b484184ba2f6a397ca8b0e5d165600385948ae704dc2b9483f8b7e2f822e0c5c117b513c62788bda8a4314845f0442d800e10b241ec8ad17c1104e2098bda907726445f842f9925a0be2298c53117e10e5e59d8396884f109c5f942a985522f7a151c2a317bd0a7e14f8bde84ef09dc5ee45998b322fca41bc87517bd20c64598be0905b22bc5f0482b90d62f7a414c86d17bd209e4378bde86ff0dfc5f4435586aa2f9a412c53117e1208e5cd8bf290331b745eb402b80562f4a013c02717a506660cc8bd8832f065c5ec419183222f6240bc84b17b9204e4398bde901b214c5ee480b90a22f72403c84d17b920164158bda900720a45ed47ff940a2faa3fac91517d11fb60048a7a8ca3000c328459b8b362fca150c2a117bd16862d08bf28fd7001c516425b84b62f6a186c30d17c10c5618a8be086270c4c5f0477b8ef62f6229dc53b17e114d629a8bf08a7314e45f8430b86162f82188c31117c11dd63ba8bd88efb1df45ec47738ee62f623bbc77717b11b6e36d8bd68db31b645eb45db8bb62f4a078c0f117ad1fa64128bda8fc7208c5ed40f381e62f5a07ac0f517ad0df61be8be8877b09941de438187022fa2077c0ef17ad00b60168bd2804b00945e947e197ae1f864e286dc876b06b41da47dd84161f7624581e0843f087c3eec80317b905565ef815582aa1f760b588728fb30b043ecc14903c11f4e0f287d383c21f4e0d487d383421f4e05182368f9f2f843e7cbcd0f9b22cc5f047cb8be62f523e4c90f17d10f1e2a883c7878e2f7a3e3cbbd0f8f2b845be47c594aa1f1652482388f7b0b543dec2dd0f7b2f7c3decb3917e51ece5f887b38b561eb627e85368c832f64320c3e70ef50f661ec86408f4f1b643d3c5970f4f06143d3c1c70de91e965ec87a588b20642198cbdb0663198419847a397860bca2c8c7ef0b21008e0118ce68d431a8473b47a18d4239e23cfc6a11cf51e767688ed48f373b4476b47979da23b4a3cacef91df91e4677c8efe8f1f3be477d42db85b63c323c4c2db1e1d1e1e16d8f0a8d3f1a7c7e443ff87fe3fc234ec69d202d1a6e34d90268d231a4481747858d4239f23c0c6a11cfd1de67688ed88edf3b4476d476b9da23b723b3cef91e011d8e77c8f028eb33be4782475585b63c423a9c2db1e251d4634f8fca8e9f1a7c7e6474d87fe3fca3a5c3ff1fe91d1e34e90188e831a6c814473f8d2240c239dc6a11d011ce616d8f148d171a2c830401b803637ea343c687209d18ce31990548033006470a47378fbe1cde3f084ce87ab0f545ec4735888e1cd60b2819887732a441dc44ff825a13fe0a0823687b313fc1ecc3d917e11cce5f889908e6301dc398c0790e6301c4398cbe90e632f4c398c8bf0e632704487472f951a1cbe544872f87720782396c0790e5b126c0f042a58bba0a92370cbeb0dc32eac370472b8e2a1cae386872b97a61cae03881508e532f6c394c0a707651c9e5f9872783661c9e0db8b9e8a6f14dc5f8472397d61c864c68bd48e3f263c5f547198e321c7e38a871f882a131a0a1cbd902871dd40a1c1430ee5))) (q (q (ReplayFast.packedGroup 6 0x19c411a43f583b20fd23a2c745047123de45f87c891eb273c5f448f397d6262a478cb39170509965f582658d66099635e82658186099613288f1846a25d2477c49917d123b63378bd291d72f5c475c23511d71b0c475c6590b2d23a64e08be891cf1ef45c148e597e6238e16c8bde895301dc254c623095307cc5f444a189521286250823691c31b0c470cbdf11c308d4470c21911c31acc2bc48df8d7a237e359823491a7234c5f048dd97b223763bd88dd98e21dd246dcbdf11b7088446dc1a1054d236653e88d9950a0f9a46bc49117d11ade46b8be087832f7c1e0cbdb0783097c1e0c2a7078304c41e0c14b07811ab635686b78d6e2fda18fcf3b063f0c7c79e41ab9c6606ae0d58e3091af082c46ac5ad0625234e10588d38b5a0c3a465c119119523460ec82349197044c32348c58d522fa2461cbd7118717740794417882e230e3308bd691832f74460c60d118308d4460c801101922ee43f88bb8bca22ee5ef88bb85d209fa45bc31b08511e4e3cc87938f2608e2285c20b0a1716d418b414d8a1605360a68bda916b17bc45ac5fd116b2f4c45ac88d17cd22ce18c83bc916326445f5423d847a2f9a0fbc77303ef050c0fb488d97d222361ca888c915f0e5426a489f97ae227e310889d8cbe1b6244dc2070ced22665f9889985ca166244bc0d3112f0e5c44bc895046d0d4e5f38353872a0d4a325cc070c970514325488b8092222e2f784f48d0311745f34677860e0e9a2cecbd70b3b1b0c29644158cc210563338415882a2f5a275cce109d7012467143ef9d060fbe3218e84866f3dfc19bcf7d066f0cdc1f7c8f907df19dc1f7c68104690cf681e833d85ae40ea19bcf7f066f3df419bc88b066f23d45fb41679c02059e0b38dfe827b04dc09ec13d066f04e419bc7e3066f199c5e9422997be08a60d0822984520aa2190cbd3064301dc190c07906431744190c8cf17d105ce2758171864210a2087c337067902b64ee83ee815702b4055c0ab046504360b8859c81d32f64074c17301d30324074c0e9021b1dd4086c5ff06a900c608780318062043244ac2590a45223e098888f911e22460698236911f04c4447c40f04fd22365f4888d80ea158a05fcd8b017f02fc6c4488b9efe222e47f8f7c867f3d4419fc33f1e9d222613e888981ca0a022b1c56317d1221608e888283ef07dc29443f582360fd2441cbd311071754441cc770bb521f61f3877490ef098443bc19910ef0154207480f80ee203a43ac21b04c121ce10d825e8cff19a433f4871887e21c6225823690df140c2c5486da07a21b6291903a90cf01dc433c07910cf01c4433486b826e0782433c5d110cf22fc5f4485b97e2265a42ac0a510ab02843f1485381160a02428cbd910a317bc3894455826e098a224c4550893112411b47a197b21e8610287a183d21e863d08198909f0c94214462d8a5217da0b0c62d02c3058411b404380862fd23e5cbdf0f970f1c3e5c6d70f95007600e884f801e2fd2426c203062d212e5ef884b876a204a33cc67904691e5e7bf879791f23df23cacf610f2b3d743cac7950f2d21263ce8bdc8f2f3dd43cbcf710f2f3e2c3cbcf870f2f1dbc3cbc76b0f2f3eec3cbcfb90f2f1e5c424c7851093402423846d790f21b5e44386d68f3b1e745ec484597e6211643f8bde901f1efc0f047cb8fde204a3d0c0530f4308dc3d0c4430f43038426b479f81ba08da3cec15903311e6e0238bd28e7f081c39fcbd90e7f11b439fcc1503310126024873f8f962f4a39cc12504691bce22e81908ddf0f4c377c99317e1144e289839f873e2f9a350c4070d4311fc0f4469f9ed63e12343cf6b1f0108fe11f8f5885b73d047ac427b85b609ea1b7c36f04f50d96751873e86bb0d741b246339d460d921a8c3511d11158670e8e368977387471e44ad9be63812173cdf31c150ae615c82e6850f1ce411fc23f050f0a1c16dc2db095b1a841aec69f06bb1a1c1aec35d095b18cc256c5610483090425d437b8b861bca120c4ad048309041bd437193222faa120c24106e104163778be08047008c082436780460d9a11dc02304751d8e011879a8e73008c3b1423f804608fa143c023050d0b6e01182da8d43008c39c469f80461a82343c0230d3d0d76011835c8c67008c3434561804618ca25dc023097512b601184ac86f7008c1bd437180460dc203dc02300f5090601182408abb27d449f451596a22d3a1b6cb51101d0bc6178856082ff14540bf429b8aba0db211dc23b05351e6e11d8d9286cf0d9c3cd407b80f6363a082c1051b1d1e6e0828d9484830414120468b8d16419214bd041052d1e1e81f829688e311c481c43ff87fe1e1a3cbc3ff200100067c880008ef33e443bc47959f1e1de23c8cf651ef11d667b28f7a8017002c7a547518eb23d2a1c5c75107151d3e3a7838a8f1f3a64759469d9d323ad2125ce4904951276724869c803300647174375803238b21b4c36906e90a6e14d849c80f701ec6bf4105820a35fa3c4d06720d50d2e65c834a88e732e42394781997611ca219c433206d0e461c887808f0f0e44801478587223ff21c6c38d1ff51e061c68ffe820b04146b4423b820a08ea03dc10500f51a2e82d868a852f411414b4471a01611c21ffcfbd07fd00067d280008ef33e8c00043a19f420e823b7cf9f07410e6e7ce839a8ed73e6c1cd43999f32) (ReplayFast.packedGroup 6 0x4742ed449584161256497849597aa12564ce849493bf2f644efc72f13bf23644efc14d0eed24be4978bd48d830664360cc150335030606086c18d82277e11989df84da10da4d5c87f1171125610584958a2612565ea8495925e125624a89ab992626ae5f489d6925f16dc497cbf1125f2fac4c8479f98a614e2289c20b0a251aae5f486ab87ae1aae5ec86ab826a1aae49786ab8efa1aae5f386ab8bde1aae4d58bd28ac70e542b1c56317d1174e38785d38ba61aaa193cf3b064f0c9c79e4153864a054e0a98428826b2fa409acbd9026b0f5c09ac92f026b1df409acbe7026b17fc09ac5ef026b0e5409acbd3026b136409ac073026b0c7409ac37f026b277c09ac357026b03fc09ac1350f3d27b65f389ed8bfe27b62f789ed86a627b618e8bd291bb2f6446ec77b11bb1dd446ec8dd13db05344f642a5854a2f7a4f6cbd313db01cc4ef49eb921209fa2b1c0730ac50a26144858493d3177415149e790f222e233ac67517e506be2ed81af8ba206be08e81af835e02b24f2c0a108d5278e03c89e38bde278e35f89df8bfa277e5f389df8bde277a01bc03704f9277e5e989df814227762ff89dd8bde26be5e989af863a009243ac13110e9144e5ea8513935e144e289899d951a2676161899d861626764ce831693b703e411b499d85862676545899d950a26764d2899d921a26765ec899d97a626762f7899d8fce2672289c51313b726bc4edcbd513b72a6c4edca9713b72fa44ebc9d713b72fc44edcbeb13b726344edc50d17cd275e4c88bea8a2726bc289c2c30a27144c18b49218176248649084d29377134c4ddc49f0bd500360068bf48a271254289c9af0a272f54289cbeb0a27144c4ddcbf3137726ec4ebc9d713b726544edc98d13b72f9c4edc45713b7271c4edc58f0b15275e5ea89d797d626424e3c4d3138f314426b49bb97aa26ee5f889bb97d62642289c9af0a272f54289c9bb0a27271c28949d597ce275622b89528a271254289c90d0a272754289cbdd0a272fac289cbd30a2725dc289c9830a272634289cbe70a27115c289c4cf0a270d3c289c51313af1b844ebc67f13af18342c949d597d627563de89d58bd2274e4ca89d3931a274e41289c988ae2f9a4e3cbeb132126ee5f589bb97aa26ee5f8899093672af42fb49af97aa26be2db89af97e226be5f58990935b209c4d6c123102504960908125824a11824d5c153116d26a610f89a98fde09824d3c07903d9269609b872e934704dc396499f81a609fa498ca9312632a0c498c99f1261267653e899d8e5e26760a6899d923e26763be899d933a2f724d0c70f17a5267e16f899f950605524cec2df133b29f40aa499b8262098216fc2e505bd2666281827e928b114c4a248ef97ae23be33788ef8db223be03b88ef8c4623be0f088ef91de155a4c9c485132706a40f2498f850a09824c2c453130b111c1e2447396ba11ca4b8c5ab17e525be5f5896f8ffe32324b6c22112db04d4130492f97b224be497877a92d71b644b5c1170db525a6001855a92cf1b644b3c6db12cf045c4b3c1d90ab5259605d896589a62596225892092c701d43ec496197ae258631089618cde1b624afc18712bf06e4361495d899e2576268895d8916257623f8890919b1c6c466c8cd0fd5256e3f783e892b302b44accabd12b121be222886e92b306dc1064873826221ca4abc44512ab13e42c5446797c2119e2db846692a70e544a9c491099d25464788951830e1b0a286c4570a1925361e28bde82ab1ef40aac2d502a9225644a82d691c712644a645478a8e238a4a7cf51129f313c7a7432f9e760cbe1978f3c92970b54188494197b625064a08bd892473db4491cfb912473e243b545458a06252a202ce8d1d4d078e0f18405887210160d0823688071014201c403046507ee23581fb904a07ee0a6892282ab07ec0aac1550a8b15144a7c1ff04712536228894d89ca25360a588b69297111429a46199efe186662a8f7c8b8b02b43ff447397e611ce11c84738a5211ce5818618869711cc1a5c5c5069525265ed8949827e11aa4a3caa30c35232679d88c991923cf21aac355128f31340414945888e08da4a1cbdb128704dc23546e98dd22f624a0c641128318e44a0c7f1127924fe282827c927b290c49eca4d047124ee700893b860637fa49bc2dd17b924d613685dc92672f84499c5b71267082c185493187ce2f72497cc7d0ef924a63de8b829247116c3b945fb93f217ea459c4e71165171e23985c78b8e0d2a490c101046d03ce07b80f3983603ca48fcbd9123f1df448fc773123f29341f3491d8efa247664187769237177415040ed921e03b64e080ed938a03b60768be892330fcc48cc3f90465245e59f8917966a23920fdc15503f5245638b89158e0608e2034cbe700d30e4c034c4d500d31284034c069122b02e41ad491380ee1b6246ac1d111ab276446acf7f11ab3fdc3ca46bd9d4e2352061c6bd0185244659c8b8291ef2fa447bc92511ed243e4e38bea921b01c43ec490986062426004810c91ab1cec46ac75305191ace5f086b384222352061c0c30d671acc482c26d0469117622e850c915f1174457490196722e1247fcff711ff27a47fc48fd8f7a2e123d5c6db0f571eac41448fb815a106a3a4cbe10e930c543a4cc4306210b7e16f8bf28e8b1d243a248f98bea2f9a32cc65911f3)) (q (ReplayFast.packedGroup 6 0x2f7c54cc2bb0a59199618f86658cca2fa254ac205152b04ac54ac13b152b075c26f49b78cc21b6221ec6c3087b167421ec6db087b26dc21e4a8f8aae2a3e05481e08adb01dc2b6c0750adb124c5e944e9885e13a62b684e98aa22e12217c4e9085d2a365f08a8d90f220c2543c11f100529fe5ec8a7f840629fe09e819087632fcc1d8c2e5076129ee5f08a7b910e20c253cc42517d129de03a81e694eb10dc5be4a739d0629ce10f8e8487f706fc1fdc3fb10191cde10387378e6e29ce63584d4948f291c5ec4a6b94d62f5a01dcbdd00771d145374037807600da369c1170da50ace05a82b294e30e84538c3ff14e33ee41cdc76b07370e6c538c6191f0518165eb8605859a1812537cbdd14df21e4536c60d101929ae07a8a6b98561552534c25f14d3309c12d4a6782d608e2532cbdf14cb2ce440943ab8e3a0eaa531cbd314c704fc531c07314c7011c531c31d14c7028401243d397e20f4e1e9882487bf12441ef443388662fc2530ce2114c3388c530ce1714c3059c25641bf901606fe0df880c94bf260c5ea4a5b938a2e0252bc0e514af03841db4a1394262f5a52acbad1201294e5ea8a5397d62632218c43114a72b8429c4a4f97aa293e5458a4f9536293e54b8a4f97d2293e2db8a4f949e294e5298a558416133a529c5b714a72f74529cbf314a713f4529c39514a72f9c2994a4f88ae293e5f38a4f97d62632525c9c517ad13661ca84d988ae1362509c9c50db10e0e1c18a1292ab10fc4aa49239eae248e49183fe87930f245ea44719c6611c63c68e3087ff3eec1ffc3ff08e31e142384a498cc608d21e4c20b07932a2c1e4ca9b07932a5c1e4cbe907930f24524c5b714931434524cbe714932fac4c643c997e20f265de8bea83ff07fc1e44a478eea291e6408776948b25d4522c981046928fe5ec8a3f951628fe54d8a3f947e29161ba8a4597d629165f88a4597aa264210dcbdd0437127c10d4a23855a288a197c0490321086e232821b82b2086e10d827e863f0cbc18fc31f17a50a1e1ff8287850e11c6804847094870f643234a419c0229063a28dfe91f72fcc47dcb3911f528fe54b8a3f97d228fe5f58a3f872a28fe5f38a3f931a2f5251ec57f147b10c45c14a3b8562288a1f7ce8307df3a141f7c3ef14771fec5ef4a398fee20121bac21106eb16dc1ba4a3797ba28de4068a37990e201a51ac437170124fe055893e94672eac5f9443388b2209214bd009052f0a5c219d007086528c659b8bf2926b24d411a4a2f858e1caa516ca9107cd11be821846f88de1e1a3f5ca550fd72bb43f54a2b821a37fa514c7bd144f0c4c513cc2f061928965c08a2596fa289648b8a2595da0552322c67d0c8917861ec85e094470b5418b486780e2219e5e988678e2a219a510cbdf14431fbc1df4a1f89d2287e2708b7c86d30b0c1b4c2ad06d32f5c1b4c36917bd191634686458c8a02aa4a4c94917a528765ef8a1b90f2286e43f8a1b97ba286627e8bf28c57120c3154a178876285e2358a1789d2285e4e78b7c942b029450ac14d103b20741304a0b8cbe2f5a4f2c4d113cb133c4f2c48908c926fe4bd89bf930e26fe08d89bf838e26fe2e489bf83de2e02475c6d911d7071c2cb48d58812133a464c41d0db5103e029840e8927124c464cbd711931964464c8eb119326fc36c479597d61e5636d879592d6282a355c2e50d570b7441845ff8fae17fe22c8bd889d72f6c275c14913c91276355849d91921e521c8c8c907231aac46a428791920e42125c5ff049713ac14342418bfe0906275824080330064125438580321272011c4eb00450d9e275836680f713ac03d42e78bfe0b9a11dc23b07091d8e2758762847f17fc11fc4eb047d0ffe46483fe895b17fc25644718d5611c2219c6ab08651e164648784871b23241c6435d8bfe0d76275835c84f713ac13dc5ff04f5284e2ff8df6942317fc6fc401b8036384a4f2c9e517b5174e2e98a118e1a2f6a022c04517e9055616f815587ce05560aa8bdc838f046c0e3c1c7046925964b284ce91ef2fa447bc62311ed0f4e1e98842941f2a2c507ca8d03c113a657184e989d22fc2390ca030e431c845f34a0d92ee2f52505c5c314171ffc505c98111a1224607e8890941319844014a0797ae281e3618818940b26345f54a0397b2280e02386f2940301d417149ff97e225f24fccbd5132127d6570891093e7087c230440f8202103a4f8c44117cd27be5ed89ef89c2097a4d4c465138d20a65ef8829904e20a66428828933b01dc4cec62903c11a0649286818d020daa2cccbf30b3316644cec59b133b031c4cec53f046d213e226884e91af26a446bc7ef17b51a1e0958687827608da1ccc76707330e64343c6190d0d2236027823686eb1164267436993720b865a18b80844b235c446421f844a087e10f8bde8033006c00cc3750033386400cce1700330064170cdff05c330dc700423b89d608ee11d82e19b4a0b866d182e185c20da230ccf930c3318647ca48c99fb22326464899d97ce26763778bea91933f6438f46aba06a1aae20490328037006c2ffcded0bff05346f744eb97aa13ae67184eb99c213ae27585ff8bfe2f6200cce1100310da63b18368863f0c7c355c8c917cd068e5f481a38e1e068e38081a397a6068e3e281a38ac62f9a09ac6ab026b139409a418d834606360c685d0925f) (q (ReplayFast.packedGroup 6 0x282c36c44ff89fe1e7255ccbc7157327045c045f38be62ae63338592956f311412d43db8c521b621cfc3db073d2ad603c81f295632fc4558c4630b15021623280858cea0216042859a95572a2c5c246c98e521b22554c99517d52a9e4f28aa788ca2a9e62b84d6954b082c0f94aa3885e1f8a54fc9b9140d202e1ec880b85be202e137880b9532202e5ee880b90161d1600487449533056454cc16d101529a65e383a69453081c514c203074d289e1e181ea94330aa450cc1030af10246153809181220aa250bc887142f2f7450bcbf1142f140c50bc535142f032445d4a118c5e08da4a7cf69129f253c7b34a098aa22e024fdc50513f70f3c29a49f78c1a27de5ee89f78c8a27de0ac8280921324243e749ed840e27b63ef89ed8fce27b65ec89ed80f221aa460c9b111832cdc5c041bf837e2302372cbdf0dcb2d0c37249e1967e278659c89e194320fa24ecc3d9100d274e27d8bf293a32f644e8c5f113a317cc4e8cbe7108b118c0c8454b840e152e4ce854b8c46152e0a48bd28a8315042a5c54b108926de24d8be893532f5c4d4c9d1140d268e50b8bda91df2584477401b803638aa3f4c01b1c5108ee11d8a10845b08b43f4c2190fd103a60b280e8911f02c444747f58b4e1fd2060ca2917c102d605a80c092db26444e94931926228fa4b3c9f712cd22ee44388ba8c97192c5ec489781fa225a39fc7e70e7d1e9e3d38bd692b72a7c5eb4957936e2f5a39bc7df0e6d25562d48954925716ac2154369858a0da2168c2d1134524965048bda90eb21d45ed491d8bfa27b247bc96d17b523ce2fe8bd490e721cc5ed48b387a222ca35ac6b517b522fe4ab8bf0864301c419044a98c4212a2285c2c90a15107e38b841e917b29a45ed4899944e2f82360c6c117b103ce0798bd6901f053440745c78b8e2f4a3fac20b0feb123c4d447eb8c860a9a3e7c91d17b10dae492836b97ce0dae22b836a8f9b15445c3463f95122df20d9c1b30c7f30d431fcbdb0c7f19cc31fc14d0c7f2bbc3f141b3986a06ce0a681b397d206ce54c81b383662faa2ccca890b332ea45c041b7836e141a287c95b17b9109e5708427885e14da0e6cbd50b9106ee5e981bb8cde06ee2fa850e836706cc0ddcc3503772f6c0ddcbe90377270c0ddcbc703772f0c0ddcbab03772f840ddcbf303770b1c0ddc2af037718fc0ddcbdf03772f9c0ddc55b037705ec0ddca07037719845ea41b3836606ee5f481bb938606ee0dd81cd924e1ffa0ddc1b303772fa40ddc9c3037706ec0e6c235039b0734213c96f17cd07364e181cd986a07365ed81cd839a109e0eb8427884e16665f8859988ae16663ff85999256166626785998b5216662d885998b6e16665f98599907e166659b859997be16663548599857616664858599936e2f52213c9c3084f30d4213cbdb084f109c2ccc7c70b332b842cccb830b3307bc2cccb430b332f7c2ccc2bb0b331b6c2ccc90b0ffd109e1648427857a109e213859997c2166642287ce837725dc5ea41b397d206ce05681b397e606ce0dd81b397ce06ce2cc81b3846a06ca31fcc350c7f2f6c31fc1cd0c7f075c31fc5ad0c7f0b1c31fc9c70c7f2a7c31f45a195462f822ccc4270b33270c2cccc350b332f6c2ccc1d90b33074c2ccc5a10b332f4c2ccc5990f9b2a243e6cbc314b5166661a859997b616660e6859983ae16662cc81d08b4319bc2d0c6230dc516662d485998b5a16665f8859997c216665df859995c22e0a213c9c3084f30d4213cbdb084f0734213c1d7084f0b4c213caa5084f2a7c213cbd3084f16940e8c63d138d06ee0de81bb815a06ee5f981bb97d206ee4e181bb986a06ee5ed81bb839a06ee0eb81bb837607462d281d18592074616981d1954a07465f081d1953e07465e981d1829e074609981d18c7a074626b81d18b32074617281d1978e20c20ddcbe9037724940ddc9c3037730d40ddcbdb037706ec0e8cbd303a322fc0e8c62303a32a7c0e8c7f503a30b1c0e8c1d1084f2f84213c235084f2f1c2e141bb815a06ee5f981bb91ee06ee5f481bb986a06ee5ed81bb839a06ee0eb81bb829a06ee0a781bb827206ee09981bb8c7a06ee0dd89fa883f2a4420fc8bd0fd506ee05681bb97e606ee0dd841f8b52107e4798bf0837706ec20fc925083f06f420fc0ad083f270c20fc4d7083f107c213c5c30469107e5ec841f97e6107e4e1841f83b2107e0e9841f9702107e5c1841f9502107e548841f95c2107e5f8841f887e107e11b841f883e109e27e842797ba109e1f384278eee109e2fe8bd4883f2fcc20fc5a1083f109c20fc899083f153420fc461083f2f7c20fc7ef083f1aac5ee41bd93b2107a0ddc0ad03772fcc0ddc9c303772a240ddcbc303771f1c0ddca5b03772fc40ddc5510377074c0ddc5a9037708d40ddc9e1037706ec0dec1bd0f9b166c3e6c2e50f9b11d43e64aa593862a9661a8aa597b62a961648aa585a62a965f08aa5979e2a9654f8aa597a62a9609c8aa597b22a8e3f383a6953f19bc54ac6230db123de5f488f791ee2a5654a8a9f8b522a7e5f888f2952b116c54acc35152b2f6c54ac1cd152b075c54ac14d152b135c54aca95153f18f454fcbd9153f2f4c54fcc7d153f19bc28748f797d223de4e188f7959623de52e88f791ee2a7e5ec8a9b82722f4a54ccbdb1533196c54cc63915331fe454cc1231533) (ReplayFast.packedGroup 6 0x2d964c88b65932a2d960e98b6597e22d965448b6597122d962d08b65885e2d965ec8b6588b220925b1c66d16c7195c5b1cbcf16c7249c5b1c7ff16c7170c5b1c5c516c708d45b1c99116c72fcc5b1c1d316c72fc45b1c5a316b32a2455c44c597d613162628b5993822d665f08b598cda2d6632b8b5997d62d664938b5995ea2d662e28b5992e22fc2353c5b30d4f2fc44c844c597d613164e084c48b3726342cdc9950b371abc5f344c58cae131633684c597d6131649384c58b8a131618984c58d4e13163ff84c5837a1316262859a96af2f645abca4d16af24f45abc70316af1ba434c464f8c9e2f622e2c5c517d50146027805180a20a9a2e2cbb50b892c361fe85ba929f05344a7c13f10091276204849d95160b8a1ffcb2507ff3d841ffcf5d07ff3ddc1ffcf8b07ff1dbc1ffc00107ff0ffc24ec49d129f3ee44a7c94f16192d5609b83c496a711645a9c21116a716dc26b43a597c20e962db83a4954313f413f455d8aba2a825a8c98b17e11c263848bd88d931b241d94a738b9a20b2429c85304fd29c65f58a71a00a29c647f8470945728ac70047e98b522a9a238cb2508e11a7e03c81e48ccb0b34332c13715690e665e788b886df1a7c1cc436784760d9e6e68367864e0d9e18f8367964a0d9e70683679c4a0d9e71f83678d220d9e74883679d560d9e3a0836786ce0dbe240836f87060dbe704836f9c420dbe71d836f8d1e0dbe746836f9d4e0dbe39d836f870e0dbe148836f9e8e0dbe5ef836f9dc20dbe05f836f8ea60dbe011836f851a0dbe15c836f9e8a0dbe256836f9eba0dbe2b0836f9ee20dbe1a8836f9f1a0dbe319836f80020dbe1b7866585b619967b684719f1229c21c2ca8b070b2f0c52d429985322f721aac35517cd006600d8019870a0066332801997be006600c847188e2392a332c01b0ccb06ac1c2401b8476006e00d86659c1a199633287e997ba1fa63f48a7382ce385a332c23b0ccb006c332ce0d0ccb1fa41f7c5e71c310c9e1f7832794e62f6a18fc665063f2f9c18fc31f064f0c9c5f443859c860e1238fcb210e3f1c7c29b45bf8b7e2f82492c76d124b01240c8458d89fa1632490c1e112430794490c04f1241104e0a6841394ee104e03a8413987a054211dcdcd047510161b38405890210161b984059b46101605f802286c32f6c1b0c70d08250d7e592835f97b60d7e1f7835f9d3a0d7e71d835f86c20d7e748835f9d560d7e3a0835f8eaa0d7e148835f9e8e0d7e24e835f9e8a0d7e146835f8ea60d7e2b0835f8e760d7e1af840492472f54491c23512ed18464bb8234864f1844193c32717a50e3e592838f9ed20e3e5f3838f82660e3e0a7838f846e0e3e19e838f867e0e3e491878683a32f6c0e8c7ef1249043e204810f8792043e0e881e081072f9c041c31d01071114041c10f010708f4041c083071f0e3c5a8c04117e92d3e4878b4f93820892552c07515492d365878b4d97062d36487822496972fc44c54b49977a2faa5a3cbdb168f19843f1446f88de1a2a5a2ca8316832cfc5c04a6d97ba29b616f8a6d944a29b64728a6c8dbf2f6c36fc7030dbd06ee5e981bb8e2a06ea59dcff7167706f47fc4b33892228ba519ca3317d52cc627c8bf2965f0d84597c1ab1c7528be1058a2e93bf2f644efc8d913bf277c597c2070ee92cb65f5898c91cb2d0c472cb3711c92cae24c83c287ab2f641eaca5d07ab1f6c1eac70d07a92ca60988b2982962ca611b8b2988ca2ca621f84d6964f19ec2e445eb814a17aa591cbdb16470864591461397b6184e160861287b72f5c1edc9cf07b52c967da8b25873e3eca591c2b50c252c762048b7c96370c2c58dc31716371f5c58dc2df11712c661648b19855e2c664888bde95ef0f6457bcaf70b152c5e1ec841a948f1f5c4f341ff8ee607fe0ff8a46957b10bc55ec4e116f9266e105842a912b0e7c1ba45eb8cc211aa269c221133502ee20480bb957a02ee1cf80bb91aa02ee26980bb817617ae22585eb894a17ae44a85eb952617ae1e185ea96271f9c45c4b118c4626da569c3d915a7116c569cb190a7100be5eb802f8db200be017852c84272df4109c213170522065f08881906222065468881910209fa32ec7150cbb19745694b0f97062c3e6498b848137032404dc1e10137026c2ab4b0d9eae2c363b58b0d9ee63e1a585c45b16172c7c412483f97c220fe5d6883e96130814584c49f09ad252e4a58be08a8f0b742a34b07978e2df2580c7df11712bfe5f08aff858e24ca57eca3f05e52bee5eb8afb93860f6a57cc3c715f3150c23049af8cc22f523cdc79b135d2bd64588bd493972fc44c8422b80ee08ae31484c6842f08ac10bc217102526a65ef89a981860a82379c6f317cd16762ce89a9935208923c6c78d102500be4e586c2804f00bc013cc09004d2bc61c98bf495d726745f44ae98d422ba624787a08c4b081c312c7d70c492b9e5ea8ae789c22b9e5f8837095cb123c4e34ae392c62fa233bc2070ced2b7e5ec8adf82b21b02569c7f9105d228645c88a190622286103831685d30ba4450c2e511432f74450c8a117e52b3e46d867487570eac5ed4acb97b22b2e023884489ff13fc5ec47458e8a05b2564c66117a92b1617e8830958301dc560c079158301d4560cbd7158323b4509499f881e267a55fcbd513212aee1608bda941701dc505c0791417))))) (q (q (q (ReplayFast.packedGroup 6 0x2f84007cb7d001f2ea4007cb81001f2f4c007c071001f082c007c4d1001f133c007c0eb001f12bc007c4b1001f129c007c63d001f122c007c145001f009c007c237001f29b4007c00f002b00543e3c30f0f8f04243e3c10b17e9016602c87c7858e1f1e02c87c786821f1e5f587c7965a1f1e5f387c788ae1f1e32b87c78cda1f1e33387c797a61f1e5b287c793821f1e1d387c790621f1e10387c790921f1e5be87c78f8e291e2178a47948e2ebe15d8bde948f2fac523ca1b148f14ec4ca484997d62126596884997ce212622b88499382212646a8849873e212655488499322212615d884996da21265ef8849947a212650d853a80b30d0402ccbeb00b32cb402ccbe700b3115c02cc65700b319b402cc66700b32f4c02ccb6500b3270402cc0a500b3212402ccba100b32fcc02ccba500b32e0402ccb7d00b32db402cc81500b30e7c02c414597b205160a28a0280b3115c02ccb7d00b32ea402ccbdd00b32e0402cc55100b32f4c02cc07100b3082c02cc4d100b3133c02cc0eb00b3129c02cc63d00b3122c02cc02700b3280c02cc23700b30164523c05b148f29b4523c609148f291c1534ba989fa10c25d2c20b17492e861058ba090930d04424cbeb10932cb4424cbe71093115c424c657109319b4424c66710932f4c424cb6510932704424c0a510930e9c424c8311093081c424c5cd10932e84424cbf310932e94424cb8110931544424cb6d10930e7c424c4d11093133c424c4a7109303ac424c2071093115c424cbd3109301c4424c63d1093122c424c2371093009c424c0591093016c424c60910930a9c424c7d710932a344244027804e2f4a5d2c409174b2a5c5d2c4d7174b18f45d1c07103c12e865f58ba193822e860568ba191a22e863ff8ba197022e861cf88d496cb2fac5b2cb6517432ef45d0cbc716e32fc45b8c5b717c12d965b88b658b6e2d962d48b6596ca2e865f98ba18b7e2e8615d8bde96e32fac5b8cbf113212d965f58b6593822d962db8b658b522d966328b6597e62d962df8b65815a2d961d38b65965a2d964688b6597be2d963ff8b65840e2d965c08b6595522d961cf8b6588122d9654b8b65847a2d9626a8b6588be2d9606e8b6580e22dc2592c14f03c123465f588d1966e1842415cb43105726d45bf477f87ce1dfa1a0c34110570b4c415cbeb1057249c415c66d1057195c415ca8910572f0c415c9c110572db45c0478f840e1e3e3f3878f83d61e3e09c8bd886832fac1a0cbc3068113165f584c5846a25da1a0c4c5068319b41a0c65706832d941a0cbf306830b941a0c83106832fac1a0c927068319b41a0c65706830e441a0c34112ed0e4616e839197ba0e465b683918ffe0e462e1839191a214021afc1d910550c7e18f835e870737341c14327964a0e42125c32704973734125c31f049509066e682408573373415c400b863e002a11fc327047f373411f42db863e0b6a1aecdcd06bb0c9c1ae427b864e09ee6e6827a8ea30c7c3a84351864e0d4200cc0190f1f0c9c3c7469d864e1a7600c869c973f0c9c7464b9d863e3d125cdcb251f6d006e00d8e42847708ec7074b99803639125cbc3271d212e361938e9496f70c7c7a34b63863e3d225accb251f711ece5928fba8f5b08ec7064635885e18d62708804898b2fac262c4c50c6b2fc44c844c5882a13165f584c5978613120a2c12f028b051411b4569885e15a62708360898b2fac262c9c1098b2fac262c4c50ad3195c2b4c66d0ad302942b4c6610ad315a431acb650c6b2fcc31ac7ad0c6b150c31acbdf0c6b1ecc31ac3c70c6b03bc31ac9270c6b170c31ac2350c6b1b1431ac63508cd1ece32b87b38cda1ece05287b38cc21ece2b487b38aaa1ece5b287b397e61ece33387b397a61ece5ee87b389fa1ece3d98b598b562d665f58b5995ea2d664c68b59932a2d665f38b5988ae162a3d6c9c10f591ece5f087b38b421ece33b87b397b21ece09c87b395961ece5298be68f5b15443d6ca89170115a65f58569978615a23cfc79f0a6d15a62b487ad97ba1eb648787ad97d61eb649387ad898a1eb633687ad8cae1eb62e287ad97e61eb63ff87ad96da1eb62e187ad846a1eb60ec87ad88ce18d65ac86358a8618d22b4c90f0ad32fac2b4c9270ad313142b4c66d0ad3195c2b4c7ad0ad32bd42b4c5c50ad32f0c2b4cbf30ad3243c2b4cbeb0ad32db42b4c9950ad31ecc2b4c42f0ad315a45c147ad921e1eb65f587ad8cda1eb632b87ad97c21eb65e787ad96c61eb65b287ad96b21eb64c887ad932a1eb65f987ad8ad21eb25b9c4dd16e711445b9c32516e7125c5b9c14f085124d61778935966e24d649a8bde85d72fac175c2eb16e708d44bb403397a600ce01c803296e307845b8c14f07852d965f58b65924e2d965b285c496df25dc1a04b5997d62d664938b5996b22dbe4e08b6c96cb0d044bb44c5898a2faa353cbf10d4f1c4c34c44c59382131626286a796ca1a9e5b786a7979e1a9e49386a78cda1a9e32b86a78d4e2dc65b68b7193222dc64c68b71932a2dc634c8b7197ce2dc65b88b7395122e225b8cbf116e310bc5b8c81b16e32c2c5b8c6af0e112dbe5e78b6f924e2dbe3368b6f8cae2dbe5ac8b6d8ffe2db62e18b6d83a608d25b5ca1b16d70f0c5ef4b65898a2d965b18b65979e2d964938b658cda2d9632b8b658ffe2d962e18b65846a) (ReplayFast.packedGroup 6 0x123c04ac63d012b271c04acba517cd001e0ae8007800e025616c809597be025616e809597ba02563f78095801e0256333809597a6025604a82ab8ad20aae31a82ab829a0aae50182ab97ce2e9204acbeb012b16d44b6405197d6264201dcb9f00771af45ce4007800e00ee5f5803b801e00ee0ae803b8b6a00ee165803b8cda00ee32b803b862600ee1b58b24800f003c003c341000f0574003c667000f2f4c003c00700772fcc01dc5b50077159c01dc63d00772b9401dcb2d17cd001e007800782ba001e16580078b6a001e189800797d6001e02880078556001e5ee8007800e00ee3eb803b978e279a003c00f000f0574003c2cb000f0d04003c5b5000f0c4c003c051000f0aac003cbdd000f21e4003c7ef000f0254003c583000f2fcc003c9e9000f199c003cbd3000f1984003c66d000f0294003cbd9000f064c003c417000f14fc003c7cb000f2be4003c78b000f001c01dc6c500771054077400794de001e01d8007800e05b220bc667082f2f4c20bcbd9082f16d420bcbeb082f11ec20bc12f0e410aae00782ab82ba0aae16582ab8b6a0aae18982ab8b060aae5f582ab97e60aae27e838c812b014404ac341012b003c04ac15d012b0b2c04ac5b5012b0c4c04ac583012b2fcc04ac417012b042c04ac109012b27a404acbeb012b199c04acbd3012b150c04ac47b012b121c04acbdd012b1fbc04ac879012b0254155c7d705572f1c4f340958132025604a82ab97e60aae5ec82ab83260aae02982ab80aa0aae54c82ab85561e161ec8785816e1e161db8785895e0582243c00f090f0574243c2cb090f16d4243c313090f160c243cbf3090f2fac243c4fd071901461a08051801e01460ae8051859601462da8051862601462c1805197e6014620b805193d201465ef80518a86014623d805196de01460288487819a121e0d08487891e07b223dcbf308f711ec243c4870b09105e4f48417801e105e0ae84178596105a3b5c5050ed70f3c2c5469595521a5634a876b95ee191a243c4dd09bd11ee5f9847b890e11ee23d86928ecf2fcc3b3cbab11f50e36554838d9322162a14bcf89052f3e0c14bc76b052f1d9c14bcb59052f2e6c14bc785052f0e3414b4ba597d626325b7c2a316df015c2bc4b2597d62c965dc85de93d3003c4f4c57d13d32fac4f4c15d13d316d44b649d9840e0e9a39bc1330e6f0684304464b89f2192e27d864b878627a22efcbeb0bbf02b42efcb6f0ffd16565ef85958bba16522d2c3c303d91656152859580ae0a8a0aec15d0b2b2fac2cacb2d0b2b26442cacbe7099b115c5f8415d97c205760ae84cd97e613365d684cd801e13361a084cd8cda133632b84cd97d613364e084cd815a13361d384cd8ffe133655484cd9322133610384cd873e13365f884cd8b62133629884cd8af6133a175c007046d05760ae82eb97d60bae59682eb97ce0bae22b82eb97e226420aec00f02bb0d040aec5a502bb2f840aec66702bb2f4c0aecbeb02bb2f1c0aec3a702bb081c0aec64b02bb0574175c48f0bbd05765f0815d97d605765e3815d906205764e0815d8b4a057654b815d85d605760ae84cd97e22642175c3c705d71b5c175cb8905d72e945ee415d8cce05765e9815d97c205765f5815d978e0576596815d97ce05761d3815d8fae05765ec815d808e057654b815d840e0576418815d938205762d2815d8cda057632b815d964a057639b815d938e0576554815d8d2a05764c8815d92ee05761cf815d899a05763e3815d846a05765b6815d85d605762ca815d83360576370815d971205761d8815d88ca05760ae89d9902a2762592cbd9164b2f84592c5cd164b1694592c487164b11ec592c637164b2f74592c879164b29ec592c693164b04bc592c19b164b014c592c055054d192e5f5864b8afe192e554864b932214c22efc0710bbf2c942ef46378c961e72237c46f0c6d2ebe1488b7a974b2b845d2cbf1174b13f42184ba197c22e865e3883c81d70a340754b6593822c1a523c68f173d28e63818a3890932eb4424cb39161d05161f381448d1b358c346c68d1ac91f1e27e858a8d2719d4349c4f9046d177e2ef84de8c670a345ce458388b2160e2ff8582898b0f0c3f544bb808e12ee5f385c887ff0f0c1ffc05907ff04cc304419397b2064e0cc8193980e064a02cc3c300b308dc02cc47f03c9003e5f5800f801e01665e3805997c201661638058828b1ba40a2c693100d03ae5ce83fe80b3195c02cc66d00b3199c02ccbd300b30d0402ccb6500b3003c02ccbeb00b32ef402ccbf100b30164075c42f01d5043e25d810f8d1e043e5cf810f9d4e043e39d810f870e043e148810f96f6043e1ff810f973a043e146810f8ea6043e1bb810f9dbe043e319810f8356043e2b0835081d72fac4b6405997d601665e3805997a601665b2805980b203ae5de80eb97e203ae4e080eb96fe03ae23480eb97c203ae47284c480b32fac02ccbab00b32fcc02ccbc700b32f8402cc20b00b301c402cc2c700b3043c02ccbe71319003e5f5800f801e01665f88990801f0164007cbe1001f0b1c007401584162352007c059001f2f84007c657001f19b4007c667001f2f4c007c341001f2d94007cbeb001f2704007c0a5001f2cb4007cbe7001f115c007cba1001f2fcc007cba5001f2e04007cb7d001f2db4007c815001f0e7c007c457001f)) (q (ReplayFast.packedGroup 6 0x2e0407acbdf01eb24d407ac2b101ed014602880f597e603d600380f597d203d648780f597b203d638680f586d603d60c980f5808a03d633080f5814a03d607a8145840e05161eb8145860205163a48145860a0516158814597be05163f78145968a05161b0814588320516217814595da05165d4814595a60512180c20706032fcc180cbeb06030fe4180c30106fb03cc1bec9e706fb2f7c1bec5dd06fb13ec1c640f5913203d618b80f58fae03d615880f593ce2f7a028c36b00a3064c028c04500a3199c028cbd300a3001c028cbe900a301cc028c66100a319b4028c65700a30294028c21100a32264028c31700a30ac4028cbdf00a321e4028c05101eb2fcc07acb3901eb0df407ac0f5071f28841c7c235071f2c141c7c8fb17d50df6487837d93ae0df62048b8080a32f7c028c87900a30844028c66700a32f4c028c00700a32fa4028c07300a31984028c66d00a3195c028c0a500a32fac028c05106fb03d41beca2106fb08d44bb436b86d60df65d58bea803b12c400e436b808a0dae1b5837d985e0df65f5837d978e119a00ecbf5003b00741bec04100590dae5f9836b808a0dae5f5836b978e0dae16388d2832701140c9c5b703250d061e883bc83e72fac0f9cbc303e72f740f9cbf303e713f40f9c79f03e710bc0f9cb7d0da9064e5f58193808a064e33681938cae064e0c981f383e60d0652783418daa0cb65f5832d92ee0cb64b6832d846a0cb621782f5966e2e0a0f9c04503e72fac0f9c19303e719b40f9c65703e707cc17ac8c105eb08d44bb41f3808a07ce5f581f383e60bd6105889883e72f740f9cbf303e713f40f9c5830719064e5e3819384162262047c08f032700dc119407d8a7201f603e858a82af2f840abcbb914f501165f58045800e011602281578cce055e0ab8193840e2e820adc56317d1055e5f4815797d6055e5e9815782ae056e0c9815b891a056e2d8815a83272f840c9cbcf0b41056e5f4815b97d6056e286815b97ce26320abcbd902af08140abcbd902af2fac0abc15702b716c40adc51102b711640adc48d02b7133c071415785a6055e09c872c808b01140abc20702af01345f5412f9ac604be3228d64809b29a45f04045808a01365f0804d8cce01365e9804d800e01365f4804d80e60136052804d809a04be5e2812f97d604be2d0812f97b204be09c812f8f3604be5f3898c81ff121407fc4990f3901365f4804d892201365f5804d907e01365f9804d8b520136286804d97ce2632022cbe1008b418c022d059008b199c022cbd3008b001c022cbe9008b01cc022cf95008b1984022cda5008b19b4022c657008b0294022cbdf008b3b84022c0bf008b1d8c022c481008b0e0c022cbeb008b2f1c022c3a7008b081c022c045009b0aec026c04d01ff168407fc57701ff1e3c07fcbd901ff070c07fc79b01ff2f9c4c6404d9c9601360d5804d8036013634d804d971a013634e804d932601365f0804d97d601365e3804d88f2013659d804da00a013611d804d9e2e0136821804d8e6e01360f9804d90e20136248804d827201360a4804d829e01365ec804d9c2e013674e804d87fe01363f4804d867a0136712804d9d5e01365f9804d8f12013671f804d87160136056804d94f60136345804d8d2201363a8804d81c601365ee804d9d7201363c3804d972e013626a804d945601363a5804d9d56013606e804d9c1201361c4804d8e8201367a7804d9c420136149804d8eaa013671d804d96c60136148804d8d1e01367af804d96f601365cf804d8eb201367ad804d9d4e01367bb804d8e7601363bc804d8ea60136146804d973a01367ab804d9ee601367c6804d88e201363b7804d9eda01361c7804d9ece01365a7896e808b2f84022cbeb008b2f1c022c3a7008b081c022cbd3008b2fa4022c073008b1f7c022c7d7008b17fc022cbd9008b0114026c0ad009b29ec026cbdd009b038c026c04d01ff243c07fc96f01ff2aa407fc72101ff2f9c07fcc0705e9038e5f580e3872a0572026cbe9009b0134071c37d01c71354071c37901c703fc071c32d0c6d013623e804d891218da022cbe1008b2f7c022cbeb008b2f1c022c3a7008b081c022c7df008b17fc022c7d7008b2f64022c12f008b2f4c022cbf3008b038c022c36b008b16ec022c0af008b02dc022c7df008b16a4022c7d7008b17fc022c207008b064c022c341008b2f64022c47d008b315c022c489008b2794022c4d1008b0134022c157008b056c022c4af00890dae15d8bde868314341a0cbe714a5038e2d480e397d6038e5e380e3921e038e0718341819e0d06155834188120d0623e834198ae0d06244834197020d0634182cb8aa22dba155cbeb055714340aec98d17cd04be5f5812f978e04be5e9812f80e604be535812f921e04be028812f97e604be056812f8ffe04be4b7812f955204be1cf812f97ce04be18e840a80a3243c028cbeb00a32f1c028cbd300a301cc028c5a900a3275c028c40900a311f4028cc5700a31224028cb8100a31a0c028c12f00a31e6c028cbe700a325bc028c1d31245001e003805197e20142003c15d000f082c003400f977226aa003cbeb000f003c003c15d000f19b4003c657000f001c155c36b05572eac2ef40958d2a2f72003c15d000f003c003c341000f16d4003c667000f2f4c003cbf3000f001c04ac567012b) (q (ReplayFast.packedGroup 6 0x2fac012c03d004b0144012cbd9004b1c8c012cbe7004b2f0c012c2c7004b01cc012c661004b19b4012c657004b1554012c0f3004b03b4012c0b3004b00e4012c409004b2a14012c495004b29f4012c083004b10bc012cb83004b1a64012c02500670534019c70300671bac019c033017b24f405ec239017b246405ec775017b277c05ec743017b09b405ec235017b2d0c05ec853017b0a545ef4025804a2012041c00701072fa4041c3f90107199c041cbd301072f9c041cbeb01072f0c041c073010719b4041c65701070294041c083017b2f7c05ec0bd01eb053407ac81b01eb00cc07acb8301eb246407acb43120902f653e80bd97b202f633680bd8cae02f605e80f588b603d656380f5927a03d62e280f5947203d65f980f5975203d65ee80f5923e1a62041c4090107199c041cbd30107001c041cbe901072f9c041c31d01072f64041c2c7010719b4041c657010702dc041c5dd010702bc041c3cf010703d4041c0bd01070534041c72b01071bac041c42d01070824041c1fd0107020c1e140f588b603d656380f58a7603d62e289d2817b1dcc34c4039808a00e616380398cce00e65e98039800e00e65f4803997d600e601e803980a200e65ec8039816600e605280398cc200e603980398aaa00e61fc803987e600e6076803981e600e6391803997ce00e618e8039978600e633680398cae00e65c0803996fa00e649a8039885e00e640d803995da00e60f98039817a00e62ee8039846600e65ef8039807203d65a080f5828a00b2059c20701671f9c1874051800e01465f480518cce01465e9805180e601460528051827201463cd805197ce1c8a01ec5b7007b124401ec20b007b143401ecbe70e4500965ec80258ee600963be802582d624f200ec01d004b199c012c007004b2fa4012c3fd004b2f4c012c48d004b056c012cbe70e450076022801d8b6e00760c9801d808a0076333801d97a60076003801d97d20076039801d8cc20076336801d8cae0076052801d86d6007600e8025951600960288025985e00965f58025804a00f65ec803d87aa00f6386803d8fb600f65f3803d863a00f601e80b38b7602ce05980f581ea03de21780f7904203de1a080f781ee07165af81c5886e071605a81c584da07162ee81c5905207163c581c58f06071649e841881ef2f6407bc7db01ef2fac07bca8b01ef2e0407bcb6d01ef2d1407bc5b901ef247c07bc1dd13b903d65f580f5951603d65be80f59362248a059cbe901672f9c059c31d01672f64059c70d01672f7c059c0b301eb10bc07acaed01eb0d0407ac5dd01eb09b407ac0bd146902ce5be80b39362248a01ec667007b2f4c01ec007007b2fa401ec01d007b009401ec3d5007b2f9c01ecbd9007b1f6c01ec70d007b011401ec051007b30bc01eca8b007b0dac01ec193007b01cc01ec66d007b195c01ec0a5007b243c01ec0cf007b2e0401ecb7d007b154401ec42f007b2bb401ec0bd007b246401ec03d01672d14059c91f0d3100f62bc803d854600f601e80b2817b09b405ec0f7017b28c411a40b3838a009a012c045004b0144012cc2f004b0074012ca8b004b0dac012c193004b199c012cbd3004b001c012cbe9004b1984012c0a5004b178c012c0f5004b16ec012c0250167279c1d2402597be009605e8025816600965f5802588b20096333802597a60096003802597d2009603980258cae00960528025804a0aae21782ab904a2aa2012cbd3004b2df4012c9b1004b10dc012c4bb004b09b4012c233004b0cac012c139004903d65f580f5951603d633380f597a603d600380f597d203d603980f58cda03d632b80f5814a03d648780f5970203d65b680f5925a03d65f380f582721e6a028c01d00a30dac028c19300a30114028c66700a32f4c028c00700a32fa4028c07300a31984028c66d00a3195c028c0a500a3014407ac3d501eb2f9c07ac0f505570b1c2aa40f597a603d618e80f597b203d63ed80f58e1a03d654580f580e603d648780f587f203d65c080f596fa03d607a82ab885e0aae57682ab97e60aae16382ab81e60aae07b82ab92320aae2ee82ab80720aae5ef82ab805a0aae5a281458096247a07bc26d01ef13ec07bc3cf01ef08d407bc53b01ef2cf407bc45b0c8101460228051840601461638316803b0dac00ec667003b2f4c00ec007003b19b400ec657003b2fac00ec0f7003b1c8c00ecbe7003b056c00ec409003b0074028c8c112450076022801d80a20076391801d97ce007622b801d8cc20076333801d97a60076617801d800e00765f4801d814a007607b801d8b7600761ca801d80e6007618e801d87020076014801d82160076084801d97e60076105801d89a200764f2801d80ce007207bc36b01ef19b407bc65701ef243c07bc32d01ef014407bc0cf01ef064c07bc0f7028b01140a2cc2f028b0dac0a2cbf3028b243c0a2cbd9028b001c0a2cbe9028b082c0a2c899028b160c0a2c7d7028b0aac0a2c9e7028b10240a2cc57028b2e040a2c2cb13c903de02280f786d603de00380f797d203de32b80f7842203de0a280f7885e03de07b830188120aaa0a2cbeb12d903de5f580f796fa1b52028c04500a30294028c66100a3199c028cbd300a3001c028cbe900a301cc028c05101ef0b1c2aa405186d6014633680518cae01464878051865a014207ac2ef01eb) (ReplayFast.packedGroup 6 0xb65f4802d88122d92014c43700530bd411a401d82c20662009c2b90959001e003801397e2004e5f58990800f195c003cbeb000f00a4003c02d000f1b54003c03d000f0114003c667000f195c003c66d000f001c009c013003b2fcc00ecbe9003b2f4c00ec723003b2f9c00ec01d008316cc020c3fd008301cc020cbeb008302b4020c2df00831714020c9f9008316e4020c977008315ec020c23500831e7c020cb37162d00b632b802d8cda00b601e802d808a00b6009802d805200b65f5802d803a00b616f802d8daa00b65f5802d97e600b6056802d8b8a00b64bb802d846a00b6460802d966e26ca014c03d00530074014c2dd00532f74014c2d900530294014c6610053001c014cbe90053199c014cbd3005300b4014cbeb00530b7c014c66d0053195c014c02900832c34020ca21008308d44bb4029807a00a600e8029800e00a65f480298cce00a65e9802980e600a6016802997d600a60098029808a00a633680298cae00a6014804180820146028806185ee018603080679362248a030c2d900c32f7c030c2dd00c32f74030c7ef00c302f4030c39100c31024030ca8500c329f4030cacd00c32b1c030c2e300c31cac3204051814a014633680518cc20146003805197d2014600e8051807a014602280518026014601680518052014616c805197be014616e805197ba01463f7805197d6014616f805181e6014607680519442014605e805191b20fea020c2d900832f7c020c2dd00832f74020c7ef00832fac020ca8b008302f4020c9b1124500a601e80298b5600a605280298cc200a6003802997d200a6333802997a600a60398029805a00a60098029808a00a600e80298cda00a632b802997b200a60208029893a00a2020cbd900830b64020cbdf00830b74020cbdd00831fbc020c5ab00832fac020c90f008326c4020c55500831834020c2f7008311d4020c4bb00830f64020c7a500831164020c431129d00b6163803c80530b74014cbdd005319b4014cb7d00532e04014c8e500531834014c47500531164014c3d90861004e333801397a6004e0038013802600a65f4802987fa00a6246802982b600a65f3872280270144009cbf300270294009c6610027001c009cbe90027199c009cbd3002701cc009c03d0027020c009c5b700270074009c0b300271554009c5bb00270424009c10b00270bdc009c7230027038c009cbe700270c74009c45700270e04009c4d1002700a4009c06700270184009cbf500270104009c02d0027004c1ab40b3807a02ce2db80b3808a02ce33680b38cae02ce487832c81070b1c01e4051807a014600e805185b201465ef805185ba01465ee80518fde014616f80518cce01465e98051800e01465f480518cc2014633680518cae0146052805180a2020e5f58083810602ce2dd80b3877e248a041c051010700f4041c01d01070b64041cbdf01070b74041cbdd01071fbc041c5b701070114041c00701072fa4041c66d0107243c041c3fd01070fe4041c08301672ccc059c0b3019f0bdc067c723019f2f9c067c50d019f102405eca6d170102ce01e80b3803a02ce16c80b397be02ce16e80b397ba02ce3f780b3808a02ce16f80b3800e02ce5f480b38cc202ce33680b38cae02ce05280b381e602ce1df80b3846a02ce1fd80b384da02ce51280b3856602ce24a80b38a0202ce5ae88048107001c041cbe90107243c041c03d010716dc041c04501070074041c66d0107195c041cbd901071164041c39101070e7c1ef4051858e00f2022c04500a32f0c5f54045807a0116003804597d201162db80458416011624880458a1a01165f38a04807b00f4022c01d008b2f84022c5cd106100f65f0803d978e2faa00ec01d007b2fac4c840398fd62f7a019c9b100672cdc5c340258406226200ec045003b0074012c0250067001c019cbe900670b1c019c66700672f4c019c49b00672804019cbd9006716cc019c3fd00672fac019c66d0067195c019c03d00672f0c019c72300672f9c019c6cb006700e4019c5c500671ffc019c03300a31a64028c58900a306f4028ca7d00a3157c028cbdd00a3277c028c6bb16ad00e65f586d480672db4019cb8900671624019c42f0b09009602280258b6e00965f580258cae009636a80258cce00965e98025807200962048025808a0096003802597d200965f58025807a0096391802597ce0096012803380a200ce06780338d9600ce01980839786020e33680838cae020e04180b396da02ce40d8b8280a30114028c0510167199c059cbd30167001c059cbe9016700e4059cbd901671024059c03301670294059c2c7016701cc059c661016703bc059c90f016728bc041c00701072fa4041c045010700f4041ca7d01072a14041c05101071a64041cbd9010719b4041c65701071dcc041c6e901072b1c041cbdd01071714041caa9010716345f94039804a00e600380398cce00e65e980398e4600e65f380398072020e06782248073011401cc00700732fa401ccbeb0073199c01ccbd3007300f401ccbc3007301cc01cc2c70073029401cc661007303bc01cc90f00732df401cc81b007300cc01cc05100731a6401cc42f00731dcc01ccb0b155100ce0228033800e00ce5f48033807a00ce028803397b200ce16386ba804b0294012c045004b001c012cbe9004b199c012cbd3004b)))) (q (q (ReplayFast.packedGroup 6 0x14040f9c24103e715840f9c3c103e72f6c0f9c2cd03e70d240f9c36503e704dc0f9c43b03e7081c0f9c7d703e71db40f9c76503e716c40f9c5a903e72ad40f9cbeb03e72fcc0f9cbe903e707cc256c0a1095b25dc256c983095b164c256c883095b0474014443b97d610ee2a08ba084831584120c5a9048309045f540f989ca03e2120c56104832fcc120c43b04831504120c349048316fc120c24117bd10ee2d8856081f32f7c07cc73501f3066407cc79d01f303e421dc3c30877155c21dc0d1054109065ed824197b2090609b8241859a09062eb824189ca09062928241878209061a48241840a090639a82418f3a09061e1824188fe09064d3824183d209062128be883fb21fc19c41f397b607ce09b81f38a0207ce1e081f3859a07ce1a481f38c2a07ce21d81f384c207ce10f81f38bca07ce0fe81f281cf039c120c9cf04832c740f0410f8476043e712810f9c7e043e348810f972e043e755810f8e82043e011810f8572043e173810f94c2043e0878241895a090612085639276158e1a58563966a158e54085638ac608d219bc797066d0c165f4830580f20c1624883048947128c11b4563936a2e1a2b0cbf10ac32afc5f540f3859a03ce07989ec81d71d4c075454197d615062db854197e22afa280cbe10a0316dc280453f93c6164a29dcbd50a77164c29dc9830c1914561668515934a145639785159512145646c8515829a14565f4851593c61f3a280cbf115e9134e5ea84d393a2134e2c984d38c1a260a268cbd509a32f64268c13709a3243c268c9bd09a31814268c60d09a32f4c268c9d10b2512ee5f584bb97aa260a214c349085316dc41843c188520f065f883c1878212ee2d48bf2878312ec1e0cbd5078310a41e0cbf1078310bc1e0cbdb07830b341e0c34907832aa41e0c5b7078331941e0cbeb0783055c1e0c831078316fc1e0c53507832f741e0c5cd078317941e0ca1707832f7c1e0c505078321cc1e0c5d707830f04268c6c909a3052c268c553046d12ee21484bb97e212ee2db8be08963116c258c4590e1101be03784b18b9a12c644384b18bca12c649f8bdc895f02b4316449d87ea12760ec849d8dea201a246c14d091b04dc3bb442988522f521f1cbf307c719ec1f1c60d07c702b41f14299843e0a66134829888532fac4c84321864210a2244cbeb1321121e1498b6288f7263423dcaa906f32f9c1bcc4630a690cde1bc833688e31024238c49508e303640f044538fbe0fca1a5c34b17a5106609f8aca882f2fac4c6435d97e60d761ae8417966a17ea20acbdd082b056420ac999046d102e05388b287fb1ccc5f543fb9ac60fee6b283fb8d1a0fee33e823487e7221c45c43d181420f4609f838e80f735e403d43cf88b606421dfc60f04650ef65f883bd97d626421d0c12d0743088413040018ef2000600083a18c323e2a1cdc7f917bd0e465658bd2871f0adc30143498b5e0d261a48bf28703249c1becb910ffd0596443816597ba0596281816582ca22ea15fcbdf057f0afc1bec5cd06fb08cc1bec54105490de6342867886df2b843f1436586ca0dbe2db836e86ef2fac1bbc97706ef062c1bbc65506ef19fc1bbc6d506ef00cc1bbcac70b890dbe5ea836f97e20dbe4c88bea86cb0d941b7cbeb06df0dbc1bbc15717b90dbe1b2836f86920dbe5ea836f86de0dde2d8837797d60dde2df837797be0dde003837797b60dde1668377814a0dde21a8377800e0dde5ed837782920dde5e983778caa0dde3348377859a0dde05283778b7e0dde5ef837784320dde1d98377885e0dde014897686df2f541b7cbf106df2fac4c8436597e60d962d4836597aa0d965f8836597d62642195cadd06550d7659a835d94fa2e1a1a8ca8106a32a4411c42db88121f3214bc551052f15945c2427b877a230a05bc2bb016f02dc13dc1a70551043e2b0810f86a2043e71d810f8d1e043e5cf810f9d52043e1b2810f870e043e148810f96f6043e7b0810f9eea043e7c5810f8ede043e3d9810f821e09ee3c3827ba07a09ee3c3827ba07609ee436827b955a09ee2e3827b927609ee1ae827b84f60a5e1bb8297851a0a5e5ce82979eba0a5e16d82979ee20a5e7b6829686d72f6c1b5c14b06d713b42354361859a03b21abc14f109d0d265d68349974e2dc2196c4d317b50c3e1e1830f861e08da195ca5106572a44466430f8a9a0a9a08cc1491745044e08981198232201a182c39506f10c063b7830187420c0630c8f86850f2d3c143c287060310245834287859a0a1e103828782922e8a125c3950497124426a423f8f6608fe125823f847e0a1e7b782879f120a1e1cd828786de0a1e5ac828797360a1a170cbdb05c30b3423542cb85562f4a159c98d17d50aae5f582ab8cfe25da104cb8b0c8d07f65ef81fd920207f63d78a6483e72f7c0f9c84903e72fa40f9c2050cc9071610381c581fe27b20dec4810705064e1cf84d482c32a245b2415b8bca2fca08bc11702b7046441b414596ca2fa207bce3b01ef291c75340f597b203d627a80f598660652079c49901e712140ac40cf859a269205ec447017b114c059c687144d020e4d882e080e70b1c07640679146019e1a480678a2a2292030cbf3007b02b401e405197c201464438830808b16dc5f84041952e2ae201ecbf3007b17dc01ec823007b2cdc01ecb05046900b6200802d89ae) (ReplayFast.packedGroup 6 0xf0c1f0c0d907c30aa41f0c5b914e504365ef810d97ba04365ec810d8e1e04361f0810d8efa0436140810d943204322efc3c30c11171e5f387228b1b08dc23ec47d0a1906d65ee81b581ce06d65ed81b5859a06d62c681b5836a171e21785c788d6171e1d985c78432171e5ef85c797aa171e0a685c7885e171e2b985c787ae171e45c85c7963e171e50d8538836b16340dac1b50b8f2f542e3c4910b8f2f742e3cbdb0b8f0b342e3c0e70b8f177c2e3c5c70bc7226c2f1c50d0ac5177e5ed85df97ba177e16685df81ce177e5ef85df886a177e0a685df809a177e1eb85df8416177e4a9856397ce1c8a0dacbdb036b2fa40dac9c1036b06d42b1cb7d0ac7144c41e432b97b60cae0a5832b89ca11aa0dacbe9036b27040dacbdd036b2f6c0dac2cd036b16340dac875036b039c0dac1b506572124195cb8306572fcc195c551065713f4195cbd506570a4c195c6750657112c1c641b597d206d65ee81b597b606d616681b58b1a06d65ef81b5843206d621a81b5876606d65ea81b597b606d60a481b597a606d627381b5829606d60a681b597ba06d65ef81b5843206d616681b597b206d607381b58bde06d61eb81b58efa06d61d481b58e4606d617e81b597ce06d619581b5836a158e26585dc836b2f740dacbdf036b08640dac2a9036b28640dac1c3036b06d42b1c56309ad0cae5ee832b8a3e0cae19589ea8b8f003c2e3c83d0b8f266c5f945b98416288a2c6cbd513950d8e5cc83628037006c2c6423b8476389a2d7c23b1c490b9e3d68e2485730ae4173436386c62e322c6c69b17190e0e3488b9686e70dcc1c1431191420c422bbc3d913c10d7664a835c861f0c3c5ef406f8b521a4a036c06d00dd114e5e7845283ff07fc5ec4085810a2fca2b1c243111d08fe11f8be08ac3158c5ec454193222f52293c6c717b5106620c8bd88a4b2ee41f943a187422f6a1c7c38f17b514664fd8bf08a03180c5ed44cb8ed62fc2256c7c717e100565448014804b00945f04481885e1c7a236c093133d10862f98bd4881717bc4e84405829a132a1fec39f12710f062048a9c86cf10bc210435787f2102a1a5c5b707f90d162458356816f02dc5ef429786920a5a19fc20712490cde3cf8bf0860310bc58542938b9a2b12148c95517e107165ec81c5826e071616681c4851b273c31f40e781ce2f5211fc8790671000677080018036000634d8001971a0006757800197be000605f80018ec6000624080018706000611d80019c12000671380019c7e00063488001972e000675580018e9a00061c48001852600065b180019c42000671d80018d1e00065cf80019d4e00063a380018eaa0006148800196f600067b080019eea000639d80018ea600061468001973a00067ae80019ee200067c680018602000600c8001871600063a880018f220006000823f86ce08fe11f833786962cea197c7e7065f2f64197c7df065f081c197c049065f2744197c191065f11b4197cbd3065f01c404d424197b209064c68241930609065f382418c1a09062318241865e164a0f9cbdb03e704dc0f9c0a703e7139c170412f90f20ce2073c0e7025f2f74097c12f03e715040f9c15717d505a64bb8169930608d2097cbf3025f16a4097cbf1025f2fac55f410f8aa20d12073c54101cf3c5c073c50101cf0f04073ce9f01cf0064073cbdb01cf0b34073c34901cf11e4073c36501cf1584073c24101cf07cc073ce1701cf12b4073c20701cf1f5c073c7e701cf1f44073c7e501cf392c073d04301cf16c4073cc6501cf16a4073cbeb01cf4014073d06301cf2fcc073c78901cf23fc073c5bf01cf2f7c073cee101cf02fc073c1ab01cf006c073c69b01cf2e34073ceaf01cf0e2c073c75101cf1494073c52701cf139c073d05901cf1a2c073c51901cf0284073c98d01cf093c073cd7901cf2f4c073cf6901cf2ad4073c97701cf260c073c5ef01cf2fa4073cf9301cf04bc073c59301cf039c087c405021f008c087c337021f3694087c383021f0ae4087c23b021f0b9c087ca61021f3894087ce41021f2cbc087cb97021f3aac087c74d021f0e24087c293021f2d8c087c791021f05a4087c10f067f3ae419fc887067d05a65e981698e3605a65488169910605a60198168867f164c19fc847067f260c1f1403b803200ee00d803b8d3600ee5c6803b9d5e00ee1c5803b8ea200ee11d803b9c4a00ee71f803b8d2200ee5cb803b9d5600ee3a6803b871200ee149803b96c600ee3a0803b8eaa00ee148803b96f600ee7b0803b8eb200ee7ba803b800200ee04b803b867e00ee515803b9eb600ee704803b9ee200ee710803b9f1a00ee538803b9c7600ee7b6803b8d1e00ee01d8f568a33158428cc4290a33090428ccbdb0a330b3428cc3490a33140428cc5610a33150428ccbeb0a3316a428ccbf30a3316fc28ccbdf0a3310d428cc1490a332f4c28cc5ef0a33319428cc5250a33139c28cc5190aef08642bbc3650aef17342bbc8870aef09f42b3c5930acf260c322452597b614965ef852584321496166852590e6149645e85258e5214964c68525829614965f38525932a14964c8852593f614922b1ca4d0ac71c6c3b945258a6a14962ee85258d92149628185258786149611b85258aa60a82256c541095b0d2441e443b829a10ee0a4843b8ae610ee5e9843b949a10ee2f7890883e7)) (q (ReplayFast.packedGroup 6 0x2ee05d82e5885e25b205dcbdb0177073c05dcbe101770b9405dcbd501772f6405dc0a101772f4c05dc5ef0177029405dc59301771a2405dc67b017710dc05dcbdf01770adc05dc0e701770b9c05dc899017714ec05dc2d901770ba405dc9830177239405dcbf30177018405dcb87017702ec37042e7839e0b9e1058be085cb0b94173cbd50e650b9607382e58be60b9610382e585ca0b9e4e082e797d20b9e39189d485cb073c172cf1905cb3b84172c0e705cb2f6c172cbdf05cb17cc172c20705cb0414172ceb705cb3a7c172ce1705cb2f64172cbdd05cb179c172c2e705cb02fc172c76305cb2f84172c2b705cb35e4172cbd505cb1874172c02305cb0dcc172ce0905cb3884172ce4105cb0d8c172ceaf05cb1d2c172c38905cb121c172c01905cb1d3c172c75105cb0e8c172c31305cb0b64172c78905cb410c172d06305cb17ec172ce4b05cb06ac172c32d05cb0f84172c38305cb38ec172c33d05cb3aac172ca4705cb1d04172cea705cb1d54172c73b05cb2ebc172c75305cb3d84172c63305cb1d64172c60305cb2f4c172c5ef05cb16e4172caf505cb1c8c172c98305cb25dc172d05905cb2f9c172cf6905cb1a2c172c45705cb254c172c78705cb0b94193cf93064f0e7c193460397b6180e15b86038c3e180e0a4898e8bf7039c2fdc5f30bf72f542fdc96d0bf71eec2fdc42f16f917de5ef85f78a0a17de28185f78bba17de50c85f7911a0aa22facbdb0beb2f7c2fac2b70beb039c2fac2190beb132c15245f397b617ce0e785f397c217ce5ec85f397be17ce15b85f3865a17ce23385f385aa17ce16c85f385d212ae5ea84ab97ba12ae5f984ab841612ae5ed84ab81ce12ae4c884ab8b7212ae39184ab930612ae5f384ab88ae12ae4a984ab8b1612ae57b84ab97d212ae4ae84ab87c612ae4e084ab873e12ae32384ab902e12ae3ff84ab843e12ae05684ab84c212ae46584ab8ae612ae3ad859289471f5c41e42e592ba162a0e7c4ab039f04340e7cbd9039f073c148c5b905232fc4148c0e705232f6c148c0a505230284148c0a705230274148cbd305232f54148c5ef05232634148c983052314ec148c59305232f9c148c0050523115c148c2330523162c0edc3d903b713ec0edcbf303b7221c1f141cf839e076e2dc81db8956076e5f881db97b6076e5ef81db856e076e07381db865a076e1f081db83b60a465f9829185220b9611b82e587860b962a682e589460b9627382e58bc60b9617285f385b220b22f1cbdf0bc70a8c2f1c0850bb9128e5f884a397b2128e07384a389d6128e41284a383f6128e5e984a388ae23e20edc10d03b7221c0edc8b9039f2f640e7c10d039f2f7c0e7c5b9039f12ac0e7c207039f1f5c0e7c1db039f073c5f94327a00a0c9e5ea83278ffe0c9e19384a3846a128632a853a839f2fc40e7c4a3039f2fa40e7cbdb039f0adc0e7c32d039f0f840e7c291039f12840e745b98dde210a0e7cbdb039f0adc0e7c0e7039f08dc0e7c3c3039f01640e7c009039f11fc0e7c61f039f07a40e7c1cf0b73271c2dcc4d70b732f4c2dcc39f0b732f9c2dcc45b0b7317d42dc41db821a076e44381db97b2076e3eb81db840e076e25581db97e2076e5ed81db97be076e15b81db81ce076e19681db87c2076e5ea81db9552076e4c681db9306076e4bb81db83b6178e5f385e388ae178e1c685e392a6178e57b85e392ba178e5f485e3873e178e4e085e38dc2178e30685e3846a178e40b85e39196178e3ab859283b72fc40edcbdb03b7039c0edc96d03b7139c0edcbdf03b70adc0ed45b98e6216e6516848c83b708640edc1db086912ae4c88bd489472f6c251c2b70947039c251c07909471244251c99309472ca455a44a197b6128615b84a1865a128623283e197b60f860a583e189ca0b82195c2d70657119403042db88120b6e24882db95722fa2150cbd505432fc44c8410d97b2043608682a187c20a865ea810397b6040e5ee81038fae040e1668103840e040e073810382060a8605382a1931a0a865f382a193220a864b682a188ae0a8626582a1885e0a8612282a189ca0a8612782a1871a0a864a982a189fa0a8628182a197d20a865f982a193820a8642482a197be0a861e182a18bba0a861e282a185b60a82081cbdb02072f74081c7d702070b34081c2070207039c081c32b020721d4081c99102071284081c10309472ce4251c4a309572fa4255c49109571434255c72317cd128e07384a397b6128e4e084a38bd225b2081cbdb02070b34081c0e702072fcc081c4fd02071aac081c67502071544081c4a30207040c5f444a39382128e2f4896c89432f74250cbdb09430b34250c87509430cac250c0e709432f7c250c219094310d4250c3b30943139c0edcbdf03b726340edcbe703b7115c0edc4cb03b70e340edc5dd03b7140c0edc05903b70f0c0edc23703b7076c250c2a1094303f44e341038922040e55a81038d3e040e0818b2887c32fc455f41b5894206d65fa81b58956128a086cbdd021b2f64086c0e7021b2f6c086c1b5021b0294086cc27021b029c086c0a1021b2f54086cbd3021b17bc086c98d021b2afc086c567021b2f9c086caa9021b2fc4086c457021b2094086c38d021b132c086c245021b1394086c24f021b13f4086c503021b2fcc086c00f021b2f7c086c5dd021b04341f0c5df07c3) (q (ReplayFast.packedGroup 6 0x5840fdc90f03f726c40fdc9bd03f715440fdcbe903f714ec0fdc92303f70d5c0fdc65503f716e40fdc99103f72f4c0fdc1fb052b16ec14ac4e5052b0a542f1400983ee00265ec80098a260026073800997b600265ef8009856e002605d80098fce002628a800984c200261d98009829a002605880098962002648f800980120aae19682ab82920aae11b82ab97a60aae10482ab97e60aae27c838c841300cc104429981760a665ec829983ee0a662e68b1283ff24f443e41f78a2607de5ed81f797b207de05d81f78a2a07de5ef81f781ce07de5f081f7913207de16c81f785d207de5f981f783fe07de05281f7814207de5e981f78b7207de4c181f78bde07de2c981f78a7607de33d81f7936207de01981f78dc207de03081f7860207de56181f683ff2f840ffcbdf03ff144c0ffc0e703ff22640ffc2d903ff2fcc0ffc2e903ff2f640ffc0bb03ff07fc14cc7db0533180c14ccbd30533082414cc183053305d414cc9b105331b8414ccac300c108262f782aa83ff2f6c0ffc5fb03ff087c0ffcbe103ff2f7c0ffc51303ff039c0ffc89903ff0b640ffcbf303ff0ba40ffc10503ff2f640ffc0bb03ff14540ffc2b703ff07fc104c5ef0413278c104cbd304132fa4104c4eb0413249c104c9c1041310bc104cb8704131ffc104c697041107fe2fd81ff97b607fe5ef81ff856e07fe05d81ff97c207fe28981ff81ce07fe44c81ff820a07fe0ff8299885e0a662358299829a0dda0ffcbdf03ff0b640ffcbf303ff144c0ffcbdb03ff2f640ffc0bb03ff14540ffc0e703ff00cc0ffc53b03ff07fc14cc603059507fe16c81ff97e607fe01981ff843e07fe17481ff97b207fe1bb81ff8a7607fe38881ff8e0207fe29481ff83fe0a6656d829988b602520ffcbd903ff2b540ffc35d03ff07fc14c45fb97c217ee5ef85fb8a2617ee07385fb913217ee16c85fb97e617ee5ed85fb856e17ee5ec85fb817617ee28a85fb876617ee2fd8605885e18163ed860580661816301860597a618162f782ab8a760aaa2fdcbdb0bf72f7c2fdc2b70bf709842fdc14d0bf72f842fdc0e70bf7144c2fdc8990bf72f642fdc0bb0bf70ddc2fdc5ef0bf705245e9451d8bfa14765f3851d8bde14765e9851d80961476217851d87b2147628e85fb923a17ee17c85fb97d217ee4e085fb970e17ee3ff85fb8d2e17ee5c785fb902e17ee3ad8ada86ef1dcc1bbc91f06ef116c1bbc3770719014e13e80538a0a014e2ee80539432014e154805397aa014e5ee80538ace014e2dc8053931a014e44480538502014e5f3805380a617ee11b85f388a217ce272882488fb2f7c23ecbdd08fb086423ecbd908fb0adc23ec43b08fb11f42f8c2d514e5144e103851384160132251c64b17bd0dde16c837785d20dde48b8377928e2fca0e7c033039f0ddc29d40bb97aa02ee05d81cf97e2264205dcbdb017702ec0e7c513039f2f740e7cbdf039f0adc0e7c1cf09470504251c4e50bad073e05d81cf88b2073e5ed81cf97be073e15b81cf839e128e5ea84a381ce128e25185f18a2617c65ee85f1820a17c605085f197a617c604e85f1814e17c605285f1931a17c64c185f192da17c61c685f197ce17c612785f18a0a17c620585f18bba17c611985f1800a17c62f885f385aa17ce2e685f384de17ce36085f3820620b22f8cbdf0be308642f8cbd50be328642f8c9f70b25144e28985f197e216365ea89908a27128c289c1cf0a2702ec289c4590a27144c2a0cbdb0a832f542a0c0a10a832f4c2a0c09d0a83029c2a0c0a50a83039c2a0c9910a83260c2a0c96d0a830e342a0c2910a83093c2a0c40b0a8309042a0c59303b700140edc1db0465144e5ed851381ce144e05d8513839e144e050851397a6144e251851397be144e15b851397c2144e1d2851385b2144e174851397e6144e5ea851388b2144e05285138b72144e4c1851392da144e57b8513849e144e1f185138816164a251c205017506060c0847c839f02ec0e7cbdf039f073c251c61517b911f65ee847d8bee09fa0e7c1cf08fb2f5423ecbf11321073e5ea81cf97b6073e5ef81cf856e073e05d81cf8742073e07381cf839e11f65f0847d840a11f65ed847d88b211f64b6847d871e11f653d8bf2871f10bc1c7c4e5071f1194016433d89462f820e7cbdb039f2f7c0e7c2b7039f02ec0e7c3a1039f11640e7c0e7039f08440e7c1cf067b270419ecbe9067b100419ec98d067b25b419ec38d067b2f9c19ec4e5067b034c2c641cf839e0cf605d833d84220cf65ed833d97be0cf615b833d87420cf622c833d81ce0cf62dc833d93220cf64c6833d93060cf64b6833d871a0cf65f3833d89ca0cf6273833d87b20cf6173833d85fa0cf6193833d867a0e3e45f838f89f60e3e11b838f8bba0e3e203838f8a9a0a8a19ecbdb067b2fcc19ec887067b0f8c19ec647067b087c2e0432797b60c9e5ef8327856e0c9e10c83278bee0e3a173cbdb05cf144c50f42e588b20b9620082e580920b962f882e58de20b9623e8be6839f02ec0e7cbdb039f039c0e7cbdf039f0adc0e7c211039f04140e7c3a5039f0b640e7c2e9039f2fcc0e7cbdb039f11640e7c5b9039f260c0e7caf7039f0f8c0e7c647039f087c2e040bb97b602ee5ef80bb81ce02ee0e780bb97c202ee05d82e597ba0b961058104817702ec172c54117e102ee5ea80bb81ce) (ReplayFast.packedGroup 6 0x2ec089c00902272f84089c0b102272644089c0e702272fc4089c5b902272634089cbe70227118c089c825022710bc089cab102270f64089c9770227260c089c13702270094089c20302270ba4089c2d502270b64089c3e302270f94089c64702272394089c21f022708d4089c5c10227232c089c0a10227164c089c6fd04810226044811395ae02ea044cbd501130224089c42f0227116c089c0e7012b26441e9408997aa0226044809597e22642044c3a70113044c044c0950113116c044c009011302ec044cbdb01132f7c044c2b70113039c044c0b10113073c044c0a501130284044c98d01132f4c044cbe70113076c044cbf301130b64044c08903e704dc0f9c20303e714ac0f9c19903e72afc0f9c0d903e716e40f9c3d303e722fc547408997b602264c68089814e022605280898012022605d808997be022615b808981ce02260628089955602260b08089936202262a8808997d2022629d8089809202264c8808987a6022604481f3848a0a920edc03303b70d3c29d41cf8226073e22d81cf97be073e0e781db85b2076e5ed81db856e076e00481db81ce076e0f981db8b82076e1f081db8446076e1c681db8946076e27d860a839f14945f941138226073e5f881cf97aa2642089cbdb02272f7c089c2b7022702ec089c00902272f84089c0b10227116c089c0e70227044c0e7c0a5039f02840e7cbd3039f2f540e7c025039f0d3c0e7c2d9039f14ec0e7cbf3039f16e40e7c301006502262dc8089871a0226044835482270254089cbdf02272f6c089c00902272f84089cbd502270adc089c0bb022702c4089c45b0227039c089c1370227250c089c0250227080c089c191022710bc089c72302270b64089c04902272f9c089cbf30227073c1c8409588b60256004809581760256073809597b6025652c80958ee202565f88095812a044e08981db814a076e05381db813a076e29d81db8b26076e5ea81db9306076e0ed838c82270024089cbdb022702ec089cbdf02270adc089c11303ef02c41d34113874e044e5ed811397be044e15b81138012044e05d811394b2044e5f881138742044e04a811394ba044e5f381138ee2044e22d811381ce044e5ea8113822607de5f481f794c607de1ab81f783ee07ee17e81fb8b7207ee1e981fb871a07ee18081fb89ca07ee0e781fb97e607ee45f81fb846e07ee2a684a283ef2f6c0fbc0bb03ef29640fbcbf103ef116c0fbcbdf03ef0adc0fbc0e703ef0f4c0fbc0ed05cd044e4e0811397b6044e05d811394b2044e5f8811388b6044e0738113943e0f4a04ac009012b2f6c04ac0bb012b296404acbf1012b1dc404ac45b012b2f7c04ac2b7012b039c04acbe1012b02c404ac09502270294089c0a702270274089c53b02272f54089c5b902270e34089c00502270c04089c233022700cc4e940b18406269204acbe1012b2f7c04ac009012b02ec04aca59012b2fc404ac09501632fa4058cbdb01632974058cbe70163298c058cbd501630adc058c7710163039c058c5b901630c04058c1cf01632fcc058c2d90d650256004809597b6025605d809594b202565f8809597aa02565f080958ee202563af809588b602560738095924e02564e080958ffe02562dc8095930602561e98095871a0256180809589ca0256273809587b202565c3809583a602565b68095812a02c6089853a812b2f7c04ac2d5064d02160388085868a177a004c009010b2fc457a400980122f52029c45b00a7296441240098a2600265ec8009817600265ed800997be002615b800981ce0026004805397ba014e10c8053820a014e3f380538be2014e0428053814a014e0508053814e014e5e980539322014e2f780538ace014a042cbdf010b02ec042cbd9010b039c042cbdb010b144c042c009010b2f74042c105010b1f9c042c2b7010b0864042c435010b0ecc042c0b1010b139c23e400997b200260fb8009801202164c8829080132f64004c009010b17bc042cbd3010b2f6c042cbdf010b0adc042c4eb010b144c042c0e7010b0a64042cbdb010b2f7c042c2b7010b2f64042c009010b17bc042cbd3010b23dc042c5fd010b2f9c042c0bb010b07dc042c7e7010b1454042c4e5010b139c042c085012b187c04ac149012b0f0c04ac435012b0a5404ac445012b221c04ac51d07190216217808588a6021606280858f4602160b0808589d20216487808597d202162dd8085810a1772004c0bb001307dc004cbdb00132f7c004c2b70013039c004c009012b10bc04ac46b012b053404ac709012b0c042dc4009817600260fb800997b600265ef8009856e00260738009801202562358095829a025625880958e26025641285b8801307ec004c3e100132f7c004cbdb0013002404ac219012b088404ac21f012b07dc04acbd9012b144c04ac0e7012b0adc04aca53012b2f9c04ac0bb012b145404ac243012b0a5404ac887012b00cc04ac209012b14ec04acbd3012b187c04ac3c3012b111404a429597b60a56273829587c20a56289829581ce0a5614c829597be0a5615b829594a60a565f3829597e60a5622b8295871a0a5627c829593b6128a0fdcbdb03f72f7c0fdc00903f708840fdc1f703f72f640fdc51303f7039c0fdc29903f70adc0fdca5303f72f9c0fdc0bb03f71f9c0fdc51503f7114c0fdc0c503f72aac0fdc7a303f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25b2044cbd901130024044c083004d016e010805b840e016e5ec805b81ce016e5ed805b97c2016e161805b9132016e16f805b97aa016e02d80898812022628a80898112036608c80d997a6036601380d9830603660ba80d98176036606580d988e203660f480d987c2036613080d980ae0caa065c1310197052c19540bb938e158a044c4090113081c044ca9701132fa4044c50d01132f9c391405b97c2016e5ed805b8586016e5ea805b80b602265e9808989d6022655e8089931a02265a78be680b7016c5ec402180120086010808990f222e2010cbd900430024010c0e700432f6c010cbe100430b0c010c0bb00430364010c30b00432264010c2df00432f54010c08900431024010c5150043032c010c02101b7046406dc47101b7078406dcab501b707a406dcbd301b7098406dc8d701b70f8406dc3b901b72fa406dc05701b7259406dc3b501b7009c06dc9c101b70e7c06dcb4301b70d7c3ff4021952e0082065cbd501972f6c065cbd901971454065c40901970b7c065c2c30197039c065c14d0197032c06dc3d701b7046406dc4d701b704c406dc14b01b72f4c06dc2d701b7119406dc02701b72fcc06dc41101b716e457b408997b202265f0808997b60226161808997aa022602d808997a602262758089957a02264c68089969e2f9a02dc00900b7020c013cbd5004f17bc013c02700b719a429d402797aa009e2f7808880432f64010cbd500430424010c10b00432fa4010c40900432f6c010c2c30043039c010ca8b00432a4c010ca8300430f9c010c13500432374010c14d00431c3c010c7010043174c010c7c50043068c010cbd300431394010cbe70043037c010c0db00430c74010c4d900430e54010c2610043009c010c33b00430dfc010c05b004300840da40d984162f82062c1ff17b102ee5ed80bb97c202ee16180bb97b202ee00480bb81ce02ee5ea80bb8176031608280c58616031644c80c5851e031617480c58516031616c80c5818a036620480d98a2a036606c80f984c203e60f480f9814203e64d080ca81b3102406ccbdb01b30b0c06ccbd901b3053406cc0cb01b3079406cc13101b3036425540cb8812032e07380cb97b6032e54b80cb926204d2062cbf3018b2f6c062c2c3018b2f64062c0c501970984065c25f01970284065c42f019708245e940c597e603165ec80c597b6031607380c58ae603160a480c597a6031610480c58b720c0205dc20b17c10226250892280132f54004c00901132fc44c84009818a00265ed8009801202265ef8089811202ee5ee80bb843202ee05d80cb856e032e06580f9814e03e604e80f9931a03e65f380f988c603e607d80f9822603e63f380f98fbe03e609b80f981f22c8a089cbdb0227029c089c09d02272634089cbe702272f7c089cbdd02270adc089c5f102270504089c5d702271394089cabf0225050609b8bda81f72f6c07dcbdf01f72f7407dc2b701f7081c07dc5f101f703ec0a0c5d7028313940a0c9910227118c089cbdb02272f74089cbdf02270864089c2b70227039c089c4cb022717d4089c5dd022708cc089c553022708a420a40cb97ba032e30a8bde818b0024062c089018b0314065cbf11321031607380c597b603165ef80c597ba031608280c597c2031615b80c59296031616a80c587a203165e980c58432031622c80c5818a032e05280cb814e032e06581139432044e07d81138bae044e272811382b2044e14081138ace044e02481138bde065207dcbdd01f72f7c07dc21901f70adc07dc141030103165ee80c597be03165f080c585aa031607380c597b6031608280c58432031615b80c59082031628080c589ca0316273818081132f54044c009011302ec044cbdb01132f7c044c2b70113039c044c5b901132644044c98d01132fc4044cbe70113118c044cab101132094044c4e50113044c044c089018b1024062ca89018b2694062ca8b018b02c4062cbe9018b081c062c82d018b01e4062c137018b221c062cb3103c50226089808997b602264c8808997e202260738089801202262dc8089931a02265f3808988c60226412808989ca02262178089956202264bb8089817602265ef8089856e022604480c5840e03163f380c58fbe031620c80c597a6031609b80c58e7e031607280c58aae031603c80c597d2031649380c59382031630380c5970e03160ef80c58cfe134a044c11301132644044cbf101132f6c044c0e701130024044c5b901132634044cbe70113118c044c8250113139c044c4e501132ac4044cbdf01130adc044c089018b20b4062c2e9018b221c062cbf3018b22fc062c4fb018b128c062c3c3018b153c1df408997b60226004808981ce02265ef8089856e022605d8089811203162dc80c5932203165f880c5931a03165f380c59562031623180c5904a031627280c589ce031608980c5818a03ee10180fb81f6073e3328be881f7002407dc0e701f702ec07dc5b901f7264407dcbf101f7263407dcbe701f7118c07dc82501f7044c07dc42f02c1031621780c5932203165f880c5931a03165f380c588c603165ef80c588a6031606280fb8a2203ee45c80fb82c203ee27480fb97e603ee4fe80fb85d203ee5f480fb89f603ee10880fb95b603ee2ca80fb896603ee1ca80fb8bc603ee03780fb81f6136a089cbdb02272f7c089c2b70227) (ReplayFast.packedGroup 6 0x1f4021c40900870084021cbdb00872fc4021c0e700870b0c021c0b100871254021c37500872d4c021c10b00870424021c065008703e4021c627008704dc021c40f00870174021c1e100871c8c021c19d0087018c021c04317cd0206102802080fb008403ecbf100fb116403ec08300fb2fc403ec00900fb036c03ec0e700fb01f4040c5390103286c418407d811e01f65f9807d80fa0206041808197b602065f8808181b60206217808189ca02065b2808197d2020604080bb81060ea2047c083011f16fc00440818012020606d8081951a02065ee808180420206073808197b602063328081867a02063ef8081880202062538081893e13fa03ec0db00fb19dc03ec20700fb008403ecbf100fb116403ec08300fb2f6c03ec00900fb036c03ec0e700fb04bc03ec1fd00fb0ce403ecbdd00fb2fcc03eca1b00fb173403ec4ad00fb14e403ec07d01032af4040c4e901030ec4040c081011f023c05dc2cd0775020e010808381ce020e04180bb97aa02ee2cd80bb81b602ee01080bb840602ee21780bb96ca02ee5f480bb8cca2f6a041cbd501070084041c0830177039c2cd408397aa020e217808397e2020e5ed80838012020e55e808381ce020e06d808394aa020e5f9808396ca020e5f4808389d2020e272808381be020e04180bb804202ee06c80bb85fa02ee05d80ef97ba03be27e80ef84360eda071c0a10b7502ee06d80bb97b602ee16180bb804202ee00480bb90f202ee45c80bb8fbe02ee3eb80bb8bfe02ee3f480bb8a8202ea06cc0db01b326f406ccbdb01b30b0c06cc00901b3039c06cc42b01b30c5c06ccbdd01b3173406cc8b901b3183406cc5ff01b1037e108802081b72bd406dc02101b72f8406dc0e701b72fc406dc0ef01b72f7406dc02501b7116406dc0db01bf184c06fc2670a71036e01080db81f6036e20480db97c2036e5f880db97b6036e16180db8162036e1ba80db96a6036e07780db97ba036e07380db804a036e16e80db8f7a036e16f80db8406036e5ea80db89ca036e07180db81b6037e16b80df8c36037a071ca9701c72fa407140fb81ce03ee01080fb97aa03ee2cd80fb81ce03ee00480fb804203ee5f080fb81de03ee5ee80fb804a03ee16e80fb97e603ee217890081df2fc4077cbe101df2f6c077c02101df0b0c077c00901df039c077c0ef01f7102407dc0b101f7080c07dcb5301f7226407dc45901f70b7c07dc0f901f7199407dc62701f704dc07dcbe901f7101c07dc47101f72a4407dca8101f70f8407dc26101f7235c07dc87701f7037c07dc3e701f709a42f040f9840603e620480f9952e03e65f480f988ba171a077cbf101df2f84077cbd501df2f6c077c02101df0024077c0e701df0094077c2df01df16e4077c98d01df166c077cbe701df2af4077cab101df1b54077c3d901df09cc36640d98daa03661c680d99002290a05dcbdb017704b405dc261017701540cc402180420a8205acbe1016b039c05ac2dd113102262378bf280432f64010c021011302d4044c10d01131f9c044c83d01130024044cbd901130084044cbdd011302d4044c10d011302ec044c08901b3039c06cca5301b32f9c06cc337157d02ee3f380bb89fa02ee0078bf281132f6c044c2c3011302ec044c0b501132f64044c02101130434044c7e701132f74044c00901131394044c0d901130224077c49501df1cbc077c2fd01df090c077cbd501df10ec13f408997b602260048089804202265ee8089816a0226086808981760226161808981b20226217808982c202265f4808989ce0226272808997b2022607380898796022627480898f7a02265ea808993c6022604480ef97ba03be3de80ef967203be43a867481b310bc06cc16101b32fa406cc07901b3139406cc3d901b3286c06cc4fd01b32fcc06cc52f01b32ce406cc3cb01b317a406ccaab01b3102406cca8501b31cbc06cc90f01b3271406cc9bd01b31a7c06cc52901b3093c06cc0ef01b31d9c06cc29d01b3202442540bb816a02ee5ec80bb804202ee08680bb8fce02ee105883c816b02d405dcbd50177039c4b640b597c202d65ed80b5804202d65ee80b5817602d620480b5858602d600480b581ce02d627280b589ce02d606c80b5820a02d606080b5913202d616f80b581f202d648780b5938a02d64e080b597d202d603c80b581f602d654580b5950a02d639780b58d3e02d61da80b5849e02d641380b5816a03ba07dcbd501f7102407dc0e701f7143407dcbe7131903e601080f997ba03e607380f981b203e606080f9885e2e0a06fcbd501bf039c06fc0df01f32f9c4c640df88ae0e3206dcbdb01b70b0c06dc87501b704c423840d984162f8205dc0bb17a9032e19b8be6817702ec065c0e712d902ee5f080bb81ce02ee01080bb97ba02ee05d80cb9132032e21788fc8177082c5f04089814a022612280898ace09f202dc5ef0b2500865ec802180120086010805b840e016e02d80898fce022643c80898fae022604480bb97b602ee16680bb881202ee08c80bb97a602ee00480bb81ce02ee54680bb804e02ee05d80cb8306032e0ba80cb9686032e4d880cb819603662f480d988e20b82044cbd501130084044cbd90113016c044c7d70113081c044cbdb01130364044c149011302245e940d997b6036616680d981ce036655a80d997d203664e080d9943e)) (q (ReplayFast.packedGroup 6 0x1ce39780738b3601ce2d9807385de01ce52d8073921e01ce36a807380e603c61dd80f181a203c2127c14d049f04dc31c4245801e0916004824595c209165f88245885e09165f58245848a093e636847a848b0024122cae1048b003c122cbeb048b10bc2cd42318b9a2132114cbf304531fdc114c7f9095d003e5ec800f8fce003e004800f95c2003e5f8800f97d6003e5e2800f809a003e0078229858e08a645c822997e608a643c822997ba08a6105892a81e307ac078c0f104530a7431d41df83be2f52111cbd9044704e456541fb857607ea110c0d7044315e4110c5510c6107265ee81c98012072600381c997be072615d81c981a2072650c81c98552072611481c9882a072634381c9839208862058320841314d4104c26f01e904d65f48135936a04d609a8b8883f701e40fdc1eb03f72cac0f041f78bb607de0c6873883ab1fe421b410d821a07565f88af4821b04340eac5b703ab2f140eac7df074d05761dd815d8af204be2b28a08807b14a401e410d8fbe0436004810d83f604365f5810d97aa0436086812f97b204be386812f825e057610d85b8825f0024097cbc5025f1f7c097cbd5025f001c097c1fb025f0434097cbd9025f1c34097c82f025f0f54097cbe7025f167c097cbeb025f07dc097c12f02bb07540aec5ef02bb2f4c0aec07102bb160c0ae41d597b207565ea81d59516075632781d58b26075602981d592ee07520aec59f02bb2fac0aecbc502bb0574104c25304132094244415d8e1a0576417815d843e0576131815d93ba05762718a78825f2fac2dc410d801204365e2810d821a04be5ea812f97d604be33b812f88b204be097815d829a0576386815d8e3a05760c8815d97a60576023815c825f2f14097c009025f1f7c097c10d025f2fac097ca8b025f1164097cbd5025f001c097c3a9025f19dc097c1fb025f07dc097c7e3025f20bc097c723025f07f4097c12f04130024104c25104132154104c40b17a504be5f3812f801204be003812f8fc604be22c812f869e04ba0fecbd503fb2afc0fec59303fb25dc0fec3d303ab047c0eac437143d04be3f1812f801204be417812f843e04be5e9812f94c604be09f812f97d204be131812f89c61092086cbd5021b2fac086c009021b0824086cbd9021b1c34086c1fd021b07ec086c1f7021b2a2c086c7df021b2f14086c007021b1444086cb1b021b0754086c10d025f086c097c555025f0bcc097c9c5025f138c097c4c9025d086e004821b800e086e3f1821b97b2086e42a821b84aa086e5e9821b80a603e2086c009021b160c086420983ee08265e2820997d608262888209960208262e6820984220c5a086ca8b021b2f14086c10d041322c441241fd97d616e2094c12903fb2f7c0fec64303fb20cc0fec11f03fb228c0fec34703fb0db445241fb97aa07ee00481fb95c207ee0fd81fd83fa08260ed8209801208265ec82098e1a08263ef83d683ff03e40ffc45b0a6107f6217843283f72fac2dc41f7858e07de2888bea83e70fb45ee41e397aa078e1598be683bf31ec2c940ef80f203be51480ef81de06620edc42f03b72b8441241cf829a073e34381cf8c72073e4c984f68137026c0cd41b58e2a2a8a0d1c55b17d5065603c8195890a07820c4c14d03131c540c8418197be060641281818b1606062bd818189ba06062818181878a060605a8181829a08b20a0c64317bd04be5be812f825e2e2209ac1df0bf104be1e38584825b2fc44c841138fde200a086c90f021b15f45be401d803a2f62081cbf102072f5407dcbeb132100260048bea81f315c45ec409b8312026a077c0e5151d039e57b881681bf209406fc0c70a6d036e118881281b305341e240bb97aa02ee33d80bb8caa164a05acbdf016b140c05ac505016b0f0c48d4089840a2ba2040c0890101023e3c480808117265c5f34087829a021e09b80878292021e4288bd280bf102402fca8900bf1a843d0400d833200360c8800d80be0032041c2eb0f2502061d18081869211e203ece0904750026004807d891e01f2004c0090103039c040cbbd01032fc4040c081010725b45ea4081801202065e3808197c202060738081978602065d58081977a02065f8808197e6020603e80818812020621780818102020e05a80839132020e16f808385b2020e5ea808397be020e39180839306020e4bb808397ce020e22b8083871a020e1ec80838b1e020e36680838802020e11a808390562fa2040cc4100fb002403ecbbd00fb2fc403ec07d0103115c040cbe70e4501f65ed807d801201f65de807d97e201f65e3807d97c201f6161807d978601f65d5807d97e601f6073807d88d201f6105807d89ae01f65ea807d8b1e0e32004cbdb0013002403ec58d00fb2fc403ec4e100fb039c03ecbd512d90176241805d8a921612021c25d17b50086043802181160ec2004c009004326445ea4009804200265f8800988b20026073800987a600265ed80098042002603e8009810200260678009881200265f880098012010e06d804381ce010e217804389ca010e021805d80ba020e3328083859a020e09b808397d2020e31380838d42020e3d080839092020e58780838eda020e5f980839686020e1c7808380ae020e1308083814a020e5ea80838a76040a02ec07d00bb1eec021cbdb00872fc4021c4e5008720f4021c0810087) (ReplayFast.packedGroup 6 0x3fe05e80ff81fe05ce5ee81738c921b52039cbc500e70024039c83100e71734039c10d00e7032c039c1c500e707fc039ca2900e7003c039cbd500e704f4039c72f00e7001c039cbeb00e703b4039c1e300e72df4039cb8900e7118c039c72d00e71544039c85900e72fa4039c03900e72f7c039c92700e716e4039c1a900e70144039cbdd00e71e74039cabf00e7125c039c17303010146231805190620146004805197aa01460038051945201460288073906601ce2c98073809201ce1288073832e01ce5e9807394ae01ce038807396e601ca0ffc7e703ff16840ffc2311171071600481c597aa071600781c597d607165e281c585a6071616381c58576071641881c597be071642c81c58ff207165c186d481972f14065cbd901971684065c5b701972f14065cbd901971684065c7e7019722e4065c5cd01970b1c065c20b062d031e5ec80c78012031e5e280c78b42031e38c80c78012031e5e280c797b2031e2d080c7801e031e5f580c782c2031e5998be8801f0434007cbc5001f0024007c42f001f2b84007cbf1001f003c063cbdf018f0aec063c0cb018f19dc063c1c5018f01e4063c993018f031c0ffc30903ff20c40ffc5a103ff2f640ffc20903ff02f40ffc1ff048b18bc122cbdd048b221c122c5a917e507fe5f585b8818f2f14063c009018f032c063c677018f0434063c00f018f2f7c063c2bb018f0714063c079018f264c063cae1018f2fc4063c25d018f031c0ffc0bd03b5031e12e80c7838a031e5e280c78012031e06580c78cee031e00780c797be031e57080c7885e031e08680c797b2031e3f380c797aa031e0ed80c7884e031e06381ff83f607fe12281ff829a07fe0ff8bd284bb2fac2dc42458576091603c82459326091607881fa838b2f540e2cbc5038b00240e2c0cb038b09140e2c309038b16840e2cbd9038b2fac0e2cbe9038b27040e2c927038b1ffc0e2c831038b2a240e2c12f038b0d940e2c5b9038b0a4c0e2c677038b04340e2c00f038b2f7c0e2c2bb038b2b840e2cbf1038b10bc0e2cb2d038b2f9c0e2c463038b071412ec53504bb2fcc12ec05104bb2e4412ecbdd04bb166412ec62f04bb15d412ec28b04bb078412ec6c104bb033412ec26b0b7909165f5824580120916570824597e20916217824592da2f52065c0cb17a908a63f882298e1618e2104c2bb041301e4104c99304cd073e31781cf84120a2a0e2cbf1038b31b40e2cb2d06f1032e08680cb978a032e06581c5801207165f581c59452071612281c586ca071600781c597be071615d81c595c207165f881c595de071657681c5885e071611481c597ce071623181c584ba07165f981c584d2071629281c582ae071644381c58fce07162d981c5844607165e981c584e607165f481c5838a073e2dc81cf8a6a073e1ec81cf87c6073e2c981cf902e073e19781cf9116073e09d8744838b1f9c0e2c1c5039f073c13dc5b90c5d09ce29282738fce09ce5e28273945209ce570827397e209ce5778273951209ce4938273938209ce46082738b8a09ce12082738fe6093a134c00904d32b84134cbf104d3032c134c22904d32f9c134c46304d30434134cbc504d32fac134ca2904d3003c134cbdf04d30aec134c42f04d32f74134c27304d301e4134c99304d316e41344273801209ce570827397e209ce12282738b6e09ce0658273801209ce570827397ba09ce5f88273845209ce5f3827388c609ce217827397d609ce5f482738b7209ce31782738a6a09ce5e28273938209ce1228273951209ce0978273924e09ce514827384e609ee111827b97a609ee28c827b86ca09ee007827b97be09ee15d827b906209ee2e6827b851609ee360827b850209ee135827b80ee09ee0ae827b8f9209ee068827b81aa09ee06b827b919e09ea145cbdf051704ec145c4c5049d0a06065828184520a060078281821a0a065ef828197ba0a065f58281978a0a06004828195c20a065f8828197ce0a062318281885e0a062dc82818c5e0a065148281857604ca139c00904e72b84139cbf104e72f14139c24504e716dc2d042698c5e099e34381fa84bb002412ecae104bb2fc412ec0cb04bb08a412ecbe704bb118c12ecbeb04bb091412ec42f04bb31b412ec5350b7109462e582518b9e1f22122c0cb048b0024122cae1048b2fc4122cbeb048b0914128c46304a3076c2dc424597aa09165f3822997d626320e7c079039f0aec0e7c009039f073c0fd413383c204ce24585de81970024065cbc501972f64065c7e7019720f4065cae101972fc4065c5b7019503c609980f1829e08da065cbc501972f64065c7e7019722e4065c5cd019720f4065c00f01972f7c065c2bb0197082c18b400f8012003e570800f97e2003e065800f97b2003e078800f88c6003e5e2800f801e08a6217822997d608a611482458612091641882459436091629a85b884532b84114cbf104532f64114c4630453076c2dc40f197ce03c65ea80f197d62632065c00f01970024065cae101972fc4065c42f01972f14065c7e701971684065c8b901970c24065ca530197286c065400f801e2f52039c2bb144d003e0078073801201ce570807397e201ce577807395da01ce217807397d601ce0868073978a01ce0038073945201ce122807397e601ce43f8073967201ce2df8073845201ce1638073849e))) (q (q (ReplayFast.packedGroup 6 0x27609b809d819e027604e80c7931a031e5f380c788c6031e11180c78d82031e0c880c797a6031e21080c781de031e18480c79062031e1d380c7818e03ce33d80f397ba03ce07980ff97d203fe49380ff938203fe0b080ff8ffe03fe5c480ff8b4603fe5c88bf2818f25dc063c983018f033c063c6d5018f08d4063cb7d018f0b4406340ef814e03be5ea80ef97d603be5e280ef821a03be01980ef8cee03be03980ef859a03be09b80ef819e03be04e80ef931a03be5f380ef88c603be4c880ef8b7203be06880ef956203be50f80ef81de23a204ecbc5013b002404ec033013b19dc04ec073013b029c04ec0cf013b04dc04ecbd5013b001c04ec2cd013b003c04ecbeb013b1f9c04ec5a1013b1c8c04ec8b9013b116404ec309013b2f9c04ec991013b166c04ec38d013b027407fc24901ff287c07fc4e701ff139407fc4e901ff286c07fc0b501ff20bc07fc6d501971fcc5ee40a797aa029e03980a78066029e5f580a7978a029e00480a797b2029e3f380a78b42029e18480a78b72029e05380cb84a6032e0298572814f2fac053cbd5014f2f14053c033014f01cc053cbd9014f0024053c5b9014f1684053c723014f2f9c053c309014f1f9c053c007014f0b34053c677014f003c053c72f014f0274053c21b014f20bc053c21f014f098c053ca1f014f2704053c6d5014f2fa4053c11f0a7d0276166809d8e5e0276004809d8e2a0276395809d97a602765a7809c814322fc11b409d891e2df2039cbd500e72fac039c12d00e72f14039c03300e701cc04ec309013b168404ecbd9013b003c04ec365013b1f8c04ec14d013b0e9c04ec803013b19dc04ecbeb013b043404ecbd5013b071404ec0a1013b1cbc04ecbe7013b118c04ec33f013b088c04ec593013b2f4c04ec983013b25dc04ec11f013b10dc04ec235013b2df404ec72d018d01ce04e8073978a01ce0048073806601ce33b8073801e01ce5f58073821a01ce5ea8073800e01ce09e8073900601ce3f18073838a01ce397807380e6029e05380cb8e46032e5f380cb88c6032e11180cb8d82032e53f80cb97a6032e21080cb9306032e4bb80cb871a032e08f80cb886e032e11a80cb81ca032e5c480cb9686032e5ef80cb83f6031e5f480c7924e04d2053c09d014f0024053c00f014f2f54053c007014f200c053c7e3014f00cc053c1c5014f2f14053c677014f04f4053c72f014f051c053c293014f2fac053c831014f0e9c053c7d5014f0284053cbe7014f118c053c32f014f164c053c983014f25dc053c38d014f047c053c437014f08d4053ca1b014f2e24053cb37025102865ea898c80e72f14039c00900e700cc039c67700e7003c039cbd500e704f4039c72f00e7001c039cbeb00e71da4039c72b00e7123c039c59300e701cc5be409d80120276007809d97aa0276003809d818e1f8a04dc59300e7047c36a403397d600ce019806d97e201b65ea899080670024019cbc500672fac019c03300db032c036ca2900db033c036c07300db04dc036c00f00db2f54036c00700db03fc036c15b00db2634036c0a100db029c036c09d00db091c036cbe700db2f4c036c46300db102c036cabf00db164c036c5b900db14d4036cc6d00db2fcc036c09b00db2df4036cb8900db16cc036cb3900db20c4036c06d057d026e5e2809b81fe026e04d81738b6e16820adcbc502b72fac0adc03302b7032c0adca2902b7033c0adc07302b704dc0adc2cd02b7003c0adc0ed02b7098c0adcb7d02b716cc0adc5a302b7056c41840ff97aa03fe5e280ff97d603fe01980ff819603fe51480ff819e03fe03980ff81a203fe23180ff97ce2632068cbd50129026e004809b97aa026e003809b8196026e086809b8066026e09b809b859a026e5e2809b9452026e5f5809b9362026e4e0809b938a026e5f4809b89a2026e4c6809b832a026e5ee809b97ce026e4718ade80e70024039ca1f00e709541b0405181360642019c10d00672f14019c0090067032c019ca290067003c019cbeb00672f54019c007006704f4019c80300670714019c72f00670144019c297006701cc019c5ab006716cc019c2ff00672fcc019c16100672e14019cb39006700cc068cbe901a32f7c068c03901a30654068c64301a307ec068c1a101a3024c068c41501a31494068c32f0a7501ce5148073801201ce5ea8073827a01ce3978073906201ce2d0807380e603465be80d1971203462d180d18e5a03465f980d187022fa2039c0ff01d901465e2805180120146065805194520146007805197aa014609e8051800e01464018051838a0146397805197d601460288073909a01ce2e68073917201ce19780738b2601ce4c1807392ee01ce08f8073846a01ce21b807391ca2e22028c00900a32f14028c10d00a3032c028c00f00a32f54028c00700a3200c028c1c500a307fc028ca2900a304f4028c72f00a31f8c028cbeb00a320c4028c5cd00a301cc028c0ff00a32df4028cb8900a31cb4028c55100a32164028cbe900a300e4028cbdf00a3249c028c1a900a3190c028c1a100a316f4028c94500a30344028c1e100a3125c028c79d00a32f74028c83300a301440b9c1df17cd03fe00480ff97aa03fe00380ff900603fe09e80ff945203fe4e080ff877603fe5f480ff81a203fe39680ff832a03fe0f080ff970a03fe42c80ff97be) (ReplayFast.packedGroup 6 0x13e007804f8206013e22b804f92a6013e5f4804f9382013e5b2804f961e013e109804f8812013e46a804f8aa2013e1cf804f8b72013e4c8804f9306013e5b6804f8066013e166804f892a013e2c5804f8e56013e418804f9436013e01d804f819620ba01dc2cd0077264401dc009007703cc01dc2490077139c01dc4e5016900ce0048033800e00ce401803380e60e6a00ed063003b2fac00ecbd5003b002400ec007003b2f1c00ec00f003b10bc00ecaed003b2bbc00ecae1003b2fc400ed059003b03fc00ecc65003b16dc00ec5a9003b3c5c00ec3a7003b20c400ecbf3003b023c00ec5cd003b21fc00ec157003b1a2c00ecbdf003b2f7400ec2bb003b004400ecbd9003b000400ecbe9003b124400ecab5003b1a7c00ec14d003b04ec00ec12b003b06a400ec5d908290006004800195c200065f8800197ba00065ec800197be000615d80019d720006217800197aa00060038001965a00065f38001844600065e98001800200762ec801d8b720076317801d8a6a007601d801d803a00ce019804f8392013e22a863880772f7c01dc0090077001c01dcbdd0077176401dc0b700772f6401dcbe70077088c01dcbd300770aec01dc13b007704ac01dc68700770a2c01dc059007717dc01dc47f0077286401dc0fd007701ac01dc1c9007701a401dc0d5007702bc01dc4d500770d0401dc16300770d3427a4033801200ce570803397b200ce217803397aa00ce003803395de00ce4e080338b7200ce317803397e200ce596803397ce00ce111803397a600ce0c88033867e00ce00e8033884200ce03b8033823e00ce0d780338ba200ce46880338ffe00ce48386a880030024000cae100032fc4000cbd900032f54000cb2d00032f9c000c22300032f4c000cf6900032704000c16700033864000cbdf000306ac000c2bb00034014000caef00032bb4000c42f0003392c000c007000335e4000d04300030534000c81f00031c2c000c18900031cd4000c6c100030074000ce9d000321b4000c421000301dc000c787000316e4000c535000309d4000c26b0003358c000c00100673694019c2210067035c019c6e300671024019c351006715e4019c3f500670e5c019c7ff006707c40c9401197e6004643f801197be004615d80119d7200465ee8011a0c6004682c8011811e004634580118b9a00465f5801197aa00460048011800e00465e38011801e004608680118fca00465f3801180da00462ec8011816e004601d801197d200462488011956a004634f80118496004602780118b72004648e801180d200462c9801180f2004631c8011823e0046019801080f32f7c03cc2bb00f32fc403cc35700f3238c03cc5f70a690046004801197aa0046003801197d200462dc8011923a00462c9801192ee0046086801197ce00461ca801197ba00465f98011815a004636a8011846a00463ff8011800a00464608011966e00460948011841a00461ec8011802201e6070807981ba01e613b807986b601e618c80aa80232fa4008cbd500232474008c1010023067c008c04f00230024008c00700230434008cbe700230e54008c07900231244008cbdd00230f0c008c0b900230d4c008c30500230dfc008c35b00230fe4008c011025b159c096c4b5025b12dc096c4b9025b09dc096c29b025b05fc096c343025b05dc096c215060504a65598129955a02161fe80858aba0f0201dc0090077003c01dcbeb007721fc01dcbdf007701b401dcbd50077001c01dc10d00773b8401dcbc70077021401dc639007700ec094ce17025316e4094c76d025304a4096c11f0b25021643f808597be0216004808597aa02160038085801e02165f5808580da0216086808597ce02165e380858b7202160948085942e0216042812d97a604b62f7812d910a164a042c2bb010b0524042403b80da00ee004803b97aa00ee003803b821a00ee7b4803b97ce00ee05f803b8ec600ee0d5803b857600ee725803b9af200ee821803b9d3a00ee31c803b8b7200ee094803b830600ee08f803b8ffa00ee1fd803b8b2600ee436803b804600ee2f7803b8f0e00ee1b9803b97a600ee038803b868a00ee01d83fe82532704094c06d02532f9c094c2bb02530024094c007025302b4094c8d102531ffc094c6a902530e7c094c90b02531024094c90702531354094c129025b01c4096c345025b08f4096c0dd07fd04a630b8bd280db0aec036c00900db0534036c06d02531cac094cab502532cd4094c409118904365ea898c81ff002407fcae101ff10bc07fcbeb01ff2f54079cbf101e716e4079c98d01e7272429840ef94360eda044c4dd0111033e5ec80cf88b2033e27083d2818f123c063c2d3018f0024063c719018f276439540a788ae029e5f380a78012029e2fe80a7800e029e43380a78896029e21f80a78576029e1e180a78fa6029e37580a7840e0f5a04ecbdd013b21e404ecb3f0a1d022e5ea808b808e022a00ec2bb026500365ec800d840a003600e800d801a027624584d680db0aec036c00900db1c0c036c71500d901ce15d8073801201ce00380738fc601ce4018073828e01ce1d6806d8e2e01b6395806d97a601b611c806d891601b6038806d84e20ffa019c62f0411003e5f5800f80da003e086800f80e6003e5e2800f8012003e019800f8cee003e007809d97d602765ea809d814e)) (q (ReplayFast.packedGroup 6 0x460008011978e004600e80118cee004600880338e1a00ce2128033905e00ce5f480338a1a00ce48e8033881200ce2c98033823e29d2008cbd500232fac008c9830023003c008c0090023001c008c10d00232f9c008c45700230004008cbc700230074008c6770023254c008cbe900232704008cb6500232c3c008c21300231024008c8d500230e7c008cb6d002300cc008c2cd00231cac008c119002320bc008cbd30023047c02d400197d600065e380018012000600e80018526000633b800197aa00060038001801e0006217800195de00065708001a0b20006008800197b2000622c80018b7200064c6800192ee00065f3800180d600062d88001861200062d48001a0c6000678b8001874e00065f98001811e0006345800182ae00062df800197ba00065ef80018c5e000615d8001844600065e98001800201063dd80418f6a01063dc80419182010611a80418082022634b892e808314d4020cbd90083164c020c42100830cfc020c12b008304ec020c1cf00830774020c89100831544020c8af008301045f4400197be00065ec8001841200060008be880d72f54035cbeb00d710bc4b6401180120046570801195de00465768011885e00465f58011978e004600e80118cee0046086801197ce004622b801180d600462d88011861200462d480119e2e004619e801080d72fac035cbd500d710bc4b6404f921e013e4e0804f938a013e0718be880230e9c008c83100232fcc008c157002100765f5801d803a013e103804f8416013200ecbd5003b013c00ec01d00d716c41de401d97d600765ea801d803a01ae5f88990803b013c00ec01d00d72fac035cbd500d70024035c00700d7160c035c06b00ff264403fc07f0113138c1e9407f97d601fe004807f829a01fe38e807f8e422f4a035c01d00d7013c035cbeb00d72f1c035c33d00d70b4c58d404f97d6013e5ea804f809e01ae5f88990809f0224027c04f00d72f64035c01d00d72fac035cbd500d70024035c00700d72f1c035cc6500d716dc035c3a700d71ed4035c7bb00d701ac03fc13d00ff20bc03fcb0700ff0cfc04d406b801201ae5f5806b978e01ae5ea806b811201ae2db806b906201ae2e6806b803a01ae1d3806b8f7601ae3da806b800e01ae2d4806b97e601ae0ab806b97ba01ae2df806b97be01ae2ec806b857601ae0ae806b809e01ae5ec806b98ca01ae217806b95c201ae2dc806b931a01ae317806b8a6a01ae5f3806b8a0a01ae2ee806b80d601fe2a8807f825e01fe020807f921e01fe076807f80fe0c12035cbdf00d70a2c035c06b054d02265f5808997aa022604480af97e22642044c04f01132f64044c01d01132fac044cbd501130024044c00701132f1c044c00f0113160c044c089015f1094057cbe9015f16e4057c98d015f2f9c057c0af016b0e5405acbd3016b235405ac3ab016b1c7405ac2e5016b07f441740af97ce02be02380af863a0d4a044c00901132fac044cbd501130074044c58301132b84044c42f011316e4298406b839601ae0b883c2809f0074027cbeb009f2f54027cbc7009f0cf4027c04f00d716dc41d404f97d6013e5ea804f809e01ae5f88990809f2f54027cbeb009f2f1c027c01d009f0cf4027c009009f001c027c04f00d7167c035c2c31635013e5ea804f8012013e00e804f8b06013e5f5804f978e013e3eb804f9172013e19e804f809e01ae5ee806b90f201ae5ef806b85622c6a027c009009f28ec027ca1d086100765f5801d803a013e027806b8b6201ae5f88abe809f003c027c01d009f0b4c027c04f00d72f64035cbeb00d72f54035c00900d7040c035c45900d701ac044c13d01132644044c0890b3501e64c8807997b201e622c807981e601e626e879c80d72fac035c00900d710bc035cae100d716e4219404f803a013e5f5804f97aa013e027806b8b62272a027c009009f2fac027cbc7009f031c027c007009f040c027c4e312d900765f5801d97aa007600e804f809e01ae035807980e601e65f8899080e70024039cbd500e72f64039c13d00e72fac039c00700e72f1c039cc6500e716dc039c5a900e70e9c039c83100e72fcc039c15700e716fc039cbdd00e72f7c039c33f00e70aec039c73500e7164c039cab500e704cc039c98300e725dc039c72100e72fa4039c07700e700a4039c9c100e72d94039cb0f00e70474039cb9100e70f74039c9070ffd01ae027806b803a01ae5f5806b97aa01ae007806b820601ae036806b80d62fa2036cbd900db1164036cbd500db254c036cbe7131901ae5ec806b801e01ae22c806b801201ae09e806b97d601ae003806b978e01ae4e0806b96ca01ae587806b965a01ae46a806b97ce01ae1cf806b932201ae3ff806b83a601ae035806d84822f72035cbeb00d72f1c035cbd900d71164035c5b900d72c3c035c55100d712b4035c6c100d7162c035cbf300d709bc035c26b00d72124035cb9100d716f4035cbdf00d730ac188404f803a013e5f5804f97aa013e086804f97ce013e027806b80d201ae5f8899080d32fac034c00900d32f54034c00700d30434034cbe700d32f1c034c5b700d316a4034c3a700d320c4034cbf300d321fc034cbdf00d301b4034c7e300d320bc034c28700d32f4c034c5ef00d3260c034c97700d3164c034c11f0051013e5f5804f8012013e003804f978e) (q (ReplayFast.packedGroup 6 0x23520adcab117cd055e0ab815b8fce22b20abc4e102af00040abcbd702af2fac0abc9c502af17a40abc55102af20c40abc5cd02af02640abcb9502af0edc0abc3b102af10bc0abcb7d02af10240abc0fb02af139c0abc4e502af19d40abc15702b7115c0adc4c302b713040adcbe702b725bc0adc40302b7089c0adc3a702b71f5c0adc9bb02b72b3c0adc40f1101055e04c815797d6055e1c68bd48133138404cc00101332f5c04ccbeb0133271404cc5e90133154404cc0fb0133146c04cc4fd013313e404ccbdd01330e9c04cc207013302640abc83102af1f9c0abc5cd02af21e40abc8db071d02661038099885e02662708099800202665eb809997d602664e2809996fa0266204809981f60266272809997b2026602f809997d2026604c81578fbe055e566815796aa055e2e18157826e055e5ef81578ada078204ccbd90133081c04cc4090133046404ccaa7013302640abc12b0f41017e07d805f89c2017e000805f97ae017e272805f885e017e4e7805f8846017e5be805f97b2017e22c805f826e017e102805e823b01d432640fb81f6047615a8bde81f7000407dcbd701f72fac07dc9c501f703ec08ec349023b28f408ecb39023b16a45f940fb823a03ee5f980fb856a03ee16080fb97be03ee0ab80fb97aa03ee5f580fb978e03ee59680fb951a03ee5f380fb97ba03ee22b80fb89fa03ee2c580fa82af2fac2dc414597ae0516311889c82872f5c0a1c179028705f40a1c653140d04f633d85c8826b11fc584412d948204b649d812d97ba04b60b38bd88253273437f411d885e0476270811d975a0476000811d97ae047615a811d97be0476478811d938a2faa08cc4090233081c08cc50d02332f9c08cc00102332f5c08cc7b702332fac08cc9c50233259c4b7411797be045e4b981178ab6045e4bf8117822e281a077c5cd01dd040e2d484de81ff040407fc46d046d03b61a480ed85e62faa071c00101c72f5c071cbc5051903865e283a6818b2a845ee40a1840e02863eb80a18bfe0662025cbf300970004025cbd500972aa4025cbd900970284025c5fd00972f9c025c0c50097115c025c5ef00972f4c025c5fd00972f9c025c04b01c32f5c070cbeb01c32714070c2f901c3170c070c7ff01c31a64070c99101c3260c070c38d01c31f84070c82501c30f64070c4fd01c310bc070c49d01c3236458340dd8812037654580dd95122b8a06acbdb01ab1c5c37340c597b203163f380d681432f64050c7e701430354050c14d01430374050c0e10143038c050cbd301430314050c2590143050c050c0a101af0d2406bc8ad01af01e44b840a194ba02865f380a194b2028600480a197ae02865ed80a18fce028607f80a1978a028645c80a181ae028603c80a190f202865f980a197be028607680a1885e028614680a197d2028603a80a18872028608180a189ca0282081cbd5155103b65ea80ec81ff2f5407fcbdb01ff1384076c053155103165ec80c58fce031606a80c581c2031607180c597a6031606e80c5818a03b649e80ed83ea03b65ec80ed8fce03b600480ed97ae03b65ed80ed829a03b65e280ed915a03b645c80ed81ae03b635280ed814a03b64d180ed954a2fa2071cbd901c71584071c705018903865ec80e18e06038638b80c481bb2f6406ec70101bb1c4406240d78582035e15a80d7847e2f7a06acbd901ab1f9c48f40cf80ea033e5058bd2819b0ad45aa40cb8af2032e61e829e818f21fc45c40b980022f8205bc7f90ca102d60c181f2815f10bc057cae70fc5026e57388028113140c5b5407f885e01fe573859e80f32edc1f94073873a2bc2036c14d00db04dc3f1406b966a01ae54086a880c3148c03040698f32204a02dc55100b71b5c5c14041881201062488041891e051201dc133007704c400740338aa200ce36b8b80803b123c16d4011829e0ffa007c14b00b100065f5800197aa0006000800f97e22642000cbeb00032f1c000c00900030074000c67700032f54000c00700030004007c00f002316c4008c30900233194008c5a900230e9c008cbf300230044019cbd9006701cc019c13d00670cfc019c7bb00671ee4019c7b500672c1c019c8c1006720bc019c97700671c840fb4011803a00460078011861200462d88011800200465f58011978e004633b8011867a01a2007cbeb001f2f1c007c009001f0074007c677001f2f54007c007001f0044007cbd9001f1164007c033001f01fc007c033001f003c01dc01100772f6401dc4590077000401dcbeb00772f1c01dc0090077007401dc293007719dc01dcbd50077001c01dc48f00770b4c01dc13d00771a8401dc1e10077033401dcb2d00772f9c01dc991007701e401dc0cf00772f7401dc803007716242c04033801e00ce008803397b200ce22c8033800200ce5f58033978e00ce0048033803a00ce33b803397aa00ce003803380da00ce09e803397d200ce4e0803396ca00ce587803391aa00ce2a88033873e00ce2dc8033932200ce4c180338ffe00ce5b6803383a600ce120803397ba00ce0c88033895a00ce0248033871a00ce5f980338b2600ce4888033823e00ce01d880280230044019cbeb00672f54019c0090067001c019cbc70067031c019c4e312d900465ea801197d600464bb80118b7200460078011801200460038011821a00465f3801188ae) (ReplayFast.packedGroup 6 0xb6183802d97d600b64e2802d96fa00b62f4802d80ae00b646a802d873e00b60168037903200de0c5803796da00de3298bd4805b1384016c001005b2f5c016cbeb005b2714016c5e9005b10bc016cb7d005b000c016c021005b16dc016c015005b0c1c016c057005b2354016c39f005b00b401bc551006f102401bc2fd006f03ec01bc4e7006f139401bc05f006f21a401bc037011b2db4046c0c3011b25ac046cb6f011b15e4046c2a3011b01dc046c103011b090c046c40f011b2fcc046c1e1011b0284046c5e5117100de2708037800200de5eb803797d600de4e28037804200de00180378b6e00de217803796fa00de2048037802a00de183803780ae00de0168037806e023607d808d831602364bf808d93020236509808d97ce02362c5808d80ee0236286808d81a602365f4808d884600ea02fc4e100bf000402fcbd700bf2fac02fc9c500bf17a402fc42f00bf2df402fc00300bf008402fc5b700bf005402fc30700bf015c02fc8d500bf0e7c02fc7ff00bf074c02fc5c300bf102402fc0fb00bf2f7c02fc85d00bf23c402fc86500bf1b0c02fcbf300bf045c02fc18b00bf0e3c02fcbe700bf284c02fc50d00bf2fa402fc1311339015e5ea805797d6015e22b805797ce2632020c1ef0db500de5f585b8802b000c00ac021002b16dc00ac0fb002b138400ac001002b2f5c00ac42f002b012c00acb7d002b17a400ac213002b102400ac037002b2fa400ac423002b2a4400ac20b002b017c00ac317002b173400ac155002b22e400ac54b002b1b6400ac96b002b02ac00ac20b002b102400ac5b7002b0dd400ac0150083010402bc45700af23cc5f3403797d600de217803789c200de000803797ae00de0108037809600de5be8037881200de10980378bd200de00180378b6e00de07d803780ae00de18b80378a1a00de2e68037806e0236472808d97ce023645c808d823202364b1808d811a02664798099991a0266000809997ae02665e980998ab202664b780998b9a02665f580998b8602662ad809992ce026632c80998246026609080998236026640780998baa02664068099918e0552046cbd9011b2254046c1370131015e1058002809727145f540418812010646a804188b6010624680418eee01060f48041942a010602b8964806f239c01bc9c517d500860108037806e01065ec80418fce22e201bc0fb006f138401bc037008310bc020c0e300832fa4020c00300830bb4020c0410097033c5ea4041800201065eb8041938a2faa01bc001006f2f5c01bca1f006f27145f54021800200865eb8021804200de50f8037938a2faa010c4e100432a2c010ca85004329f4010c4090043000c010c5cd0043229c010c42f0043038c010cbe9004303ec010c00100432f5c010c4e500432fac010c9c5004317a4010c551004300dc010cbf3004316ac010c021008321e4020c04b00832f7c020ca0100830bb4020ca29008304dc020cbd3008301dc020c6fb00832614020cb55008325ac020c671008309c4020ca5700832db4020c23900830664020c19d00832b1c020c705008301243bf40218006008601b802197e600862d5802189c20086000802197ae00865f58021938a00862f480218aa200865458021881200862e68021885e0086071802197d2008607d802189ce0086272802197ba008627e80218abe00861db8021808200865ef802190ba00862ac80218db600865e9802180ee008608e8021881e008613c8021818a0086010808d843a0236119808d8806023604687fe80832f74020c86100830864020c2a70083236c020c46d061d00de000803797ae00de5f58037938a00de2f480378aa200de00180378b9a00de453803781f600de2728037910e00de2f2803790fe00de020803797ba00de5ef8037854e00de1cf8037958e00de4968037878600de04480378b7200de13f803781d22f52001c831000700dc001c4e1000710bc001c00100072f5c001c00302af2fcc0abcbeb02af27140abc8f102af2f7c0abc5e902af15440abc0fb02af13940abc5cd02af05940abc5e502af0f0c15340ab873e02460c58b6c806f000c01bcbf3006f000401bcbd7006f20c401bc03700832fac020c9c500830df42f44037806e0106001804197e60106000804197ae01064188041910e01065ee804190fe01062f280418b9a010607d804189ca01060448041854e01062a880418bd201064e28bea806f0e7c01bc003006f2fcc01bc4e1006f000401bcbd7006f2f6401bc831006f21fc01bcbdf006f221c01bcbdd006f179401bc5cd006f03ec01bc4e7006f139401bc42f006f09f401bc27f006f0e9c01bc207006f1f5c01bc7e7006f010401bc2a7006f024401bc2a9006f154401bc4e9006f02ac01bc03702af17a40abcb0f02af10240abcbd502af08cc0abc90f02af26e40abcbe902af04740abc8b502af09b40abcbd302af19642c94041881e01061e180418192010626a804180822faa001c5a9000502665f580999452026652f809983c202665b6809980ee25aa001c4e100070004001cbd70007139c001c42f00072fac001c9c500072df4001c5e900071544001c0990007055c001cbd900070e9c001c15d000720c4001c7ff000716e4001cb930007074c001c3b10007100c001c00302b7156c0adca4502b50576103815d873e0576566815d88b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a60f58069815201a619b806987b201a62bb806980d20fa2054c0090153071c054cbd501531c5c054cbdd01532f7c054c7ef015302a40dfc84b037f2d0c0dfcb3f037f0f9c0dfc983037d071e00481c797ba071e5ef81c78fde071e0e382118172084657a821197e208165ec8205842208160a6820588b208160cc82058002081644c8205801208165ea820597d608160fa8205800e08161c6820592da0816390820583b60816401820597a6081627282058e4a202a0e3cbd9038f05340e3c009038f2f740e3cbdf038f1fbc0e3c205038f071c13ac0b904eb0d2413ac00904eb16d413ac2c704eb16dc13ac5ad04eb2ad413acbf104eb2fcc13acbe904eb0f3413acc9313e9071e0e382758f5209d65f082758b5a09d613a8bf284ef1da413bc84517b109d65ef82759126299205bc0b717ad047608e8be08227044c5ed427381da0d62097c349025d09ae2a88b8284d310bc134c4e11705099e4e28b7c84c70004131cbd704c7271436e40fb80e203ea12ec43d17ad00460088132836b000c0da405180a22f62037c06f17e503be43f80ee80bf017c5ed40f3932203ca114c22917b509664c8859a81630b0c058405d857a0172060c001018105e60bc8bda8197032c5ef4255945e0022129cb33001109461e48930849b1cac004424b8e320022124c0011425091e0008be080fb16bc03ec3ef00f90916023824597a6091632f8bd484830534120c24d0fc5020e0d68082847f1fbc49b423d85b20a8a119cbeb046726445ea41478fc6051e0a38802846327045f5422785be089e16c86e4800f1984003422180ee0886038821d97ae086e4e286d8842b01c410ac075042b2f5c10ac28d17d107fe22281ff88a20f0a0fec41317d107ee5ed81fb968e07ee3f18007800e2f5a0f9ca7d03e507de5f88af483eb16e45f541f3950a08e20f4cbeb03d107c65ec81f18406088a0f1cbf103c715ec0f141e9930617120a7c14f0fb9078e31581e3888a078e2dc882483bb2fac4c541d397d626420e7c86f17e102ae0558be083932f840e4c2dd062504fe5ed813f858a27ba041c1a5010503ee03b80fb80ea03ee07d8be881d319bc5ed404d81da01365ea804d800201365eb804d827e0136074804d83920136217804d866201361d5804d97a601365f5804d809a073e108872083932fac0e4c1c7039307240e7cbd50b3503a609f80e997b603a60e380e9839203a65f880e988b203a607481cf97aa073e1b381cf97d6166a09fc1c7027f072409fcbf1027f116409fc00307a503a65f880e997aa03a600080e997ae03a607680e9814a03a633080e98cbe03a65ed80e997a603a600180e9827e03a65f580e98a7203a607481cf97be073e50d81cf978e22e20e5cbeb132107265f581c997aa26420e3cbd5038f2fac0e3c991038b0d240e2c0ed038b2fc40e2c5b7074d01060208b8881db1f5c076c20701db2f54076c00101db2f5c076c0ed038b06bc0e2cbf1038b2fac0e2c98d038b2f9c0e2c395038b2fa40e2cafb038b19840e2c65f038b2f6c0e2c41917a506be4c88bea81db1f5c076cbd901db1f7c076c1af01db0714076cbf101db1164076c3df01db0004076cbd701db2f54076c1c701db2f6c076c66101db0714076cbf101db0d24076c5b101db16a4076cbeb01db2fcc076ca1301db1f84076c7b701db1ec4076c0ed039323040e4c63903932bbc0e4c1230c21071e3eb81c797b2071e00081c797aa071e10381c797d6071e0b281c7913e071e5e981c7827e1c820e2cbd5038b2fac4c841af800206be5eb81af97d206be0d781c593862faa0d7c001035f2f5c0d7cbe9035f18a40d7cbd5035f1f5c0d7cbd9035f081c0d7c89f035f255c0d7cbd3035f2f6c0d7c13f035f280c0d7cbe7035f2f540d7cbeb1319067e0ec819f83de106a0cbc00317b506560008be083272174418418d9622062603b81898c4207820c0cd8b0303237c6c440cd888603320bfcbe702ff1ac40bfc6b9081905e612d8179988e09820bbc9b905e903de3aa80f7870e03de76f80f78e7603de0d580f682eb30f40f341738b86281a093cbf1024f25145084067824e019e0f7806790ba019a0b8ca0d02e30d240b8cbd702e31c840b8c5a902e316c40b8cbd302e32fcc0b8c9510ab1059e03b8167840e059e20481678f6e21aa092c3f10b0902de5ef80b7816e04965038125937208d205bcbdf016f049405bc6d1016f1b0c05b41658002292a0b0c99d02bb188c54d415b87ee08ca0abc21f04bd00be5ef802f82fa00be369802e82ab3dfc0aac79702ab240c0d8411d90fe20c2050cbd501430f14050c3c301430534050c14901430794050cbd3014301dc050c5ef014104663298a4881f703ec5eb411783be045e5eb811797aa045e29681178d72045e08d85c8820705d454f4015802a23aa07dc6c3119103a655b846a81c321fc070cbad1171031616085ea81871024061c48f0c6102ae3f380e081432f5c050cbd501432f4c050c65f01431b64050c0a10b2d026636780998b2602660c280988143164c050c18d013306e40e3408d97ae02364e78a9480bf0ad42eb40038006017e5e38bea80af01dc02bc6290bbd00de0a68037814a2072016cbe9005b273c36c4021883e143a00acbd7002b273400ac6630db1000e27080038002000e5eb8003885e000e0018015804200562db8015802a) (ReplayFast.packedGroup 6 0xe200ec409003b124400ec8f516f900165ea8005800a00764c88bea802b0dbc5ed400584f200165ea80058cee0016000800597ae00165f88005807600165ec800588b20016055800597b600160038005800a00560c88015809200562c980158372005600a801d803a2faa018c1e7006330f45ef401d80ee00760dc801d84c600764c1801d8e420076361801d823600765e9801d97be007611a801d895200760f7801d987a007600e81e6800b0004002cbd5000b19dc002c1cb000b00ec002c0ab000b2f6c002c1f5000b001c002cbf1000b2f64002c459000b0a4c002cbd7000b0534002c367000b13cc002c24f000b2094002caef000b16a4002c309000b2fac002cbf3000b0d64002c031000b20c4002c165000b098c002c977000b221c002c87f000b0454002c123000b08d4002cbdd000b0bc4002c6e1000b2b6400240ab97e202ae5f580ab82ca02ae01d80ab97b202ae22c80ab8cee02ae09b80ab833202ae00180ab800202ae0fa80ab8e4202ae1e980ab82e202ae29a80ab97a602ae2d480ab861202ae5ef80ab81ca02ae5f980ab906202ae15a80ab91de1be201dcbf1007709e401dcbd5007719dc01dc00100772f5c01dc0ab0077000c01dcbeb0077059401dc107007716a401dc42900772fcc01dc87f00772f7c01dc2b50077065c01dc6d9007701dc01dc1f50077285c01d410797e2041e055810797d6041e001810797aa25b2055cbf1015709e4055c1cb01572f54055c293015719dc055c00101572f6c055c0070157041c055cc65015716a4055c309015710a4055cbeb01572fcc055c359015700c4055c0ab021f0594087c6d9021f098c087c887021f21fc087c115021f2f74087cbdf021f0bc4087c005021f1c54087c761021f2f4c087c593021f260c087c977021f0fd4087c11b021f08d4087c7ff021f2304087c409021f242c0fe400597be00165f9800597d600165ea800597b60016003800597ae00163f180059546001631c80058bb20016577800582460016056800583ea00164bb80058ffe001629a8005846a001646f8005873e00161ec8005800a043e460810f83de043e065810f8812043e106810f821e04a625284d4820f04a4083c253020f1164083412997aa04a65ed8129800e04a6000812997ae04a60a681298e2a04a65e98129825205ae123816b900605ae0a0816b82d607364ab81cd903207365c181cd96fa073613581cd80ee073643181cd8812073606581cd97be07360a881cd8506079a0b5cbd502d7001c0b5c90f02d7273c0b5c9b902d708940b5cbe702d7077c0b5c11f039904a65ed81298e2a04a65e98129829a04a65ea8129800e04a606a8129800204a65eb812988ae04a62258129887e04a65f3812983be04a60b58129939e04a64dc8129825209ee5f4827b839a09ee5ee827b892209ee53b827b882609ee543827b902209ee240827b96be09ee044884a82d7261c0b5c97b02d723ac0b5c07702d720640b5ca0702d726fc0b5cbdf02d710240b5c3c303cd041e5ea810797b6041e003810781aa041e000810797ae041e3f181078c72041e129810795de041e22d810788ae041e1eb810797ce041e3e881078fca041e0ef81078bfa041e08f81078eee041e0e681078902041e0b58107820e09ee41a827b937209ee1ec827b97ba09ee40c827b89fa09ee4df827b87ea09ee356827b83de09ee5f9827b841a09ee100827b955e08e213cc00104f32f5c13ccbd504f309cc13cc04d04f30c2413ccbd904f309e413dcbdb04f70cc413dc70d04f72b8413dcbf104f7160c129427997aa09e61398279861209e613c827b97e209ee4c88bea84f32f5413cc00304f32fac4b641cb84f2072e0e5827b97d609ee2d8827b89c209ee5ea896c819b113c066409997ae02665ea809997b2026609b809983c2026603b80998b2e026636c8099813209ee024827b98f61bca13cc27b04f309e413ecbd504fb03cc5f5427b8b6209ea13ccbdb04f315fc13c427b97aa09ee5f8827b97d6264213cc48f04f32f5413cc00704f319dc13cc00104f3026c13cc0af04f3203c13cc7a704f325dc5f541cb97aa072e5f881ca806f00dc3534277809209da04dc42f013509d60018aa282831fec0a0425397b6094e5ea82538422091e0ed81f484632d445f541f98ee607e63be81f983f2299a117c1db03e908465ed8211800e1f8a0cbc007032f065c12b41c785ba071e16c8068817302e40e3c34b17a906fe5f581bf97aa06fe57a81bf92da2fc206dc22f01b502a6003882e80d30024034cbdd00d302a4034cbf100d30004034cbe100d316dc034c069037f2f7c0dfc7ef037f2f540dfcbeb037f001c0dfc82f037f10bc4b64195800206565f081958b6e06562048195952e06565f481958a1a06563918be6815301a4054c00901532f74054cbdf01531fbc054cae1015320bc054c00717a901a603480a9838e02a60548195800206565f0819584a6065612a819597d20656204819596920656004819595c206561188b7c8153092c0ca406997e201a612380698b6e01a6000806997e201a657f8069848e01a61638069800201a65f8806988ce01a60048069838e01a6123806997d601a6086806997ce01a63868069858e01a65f880698e2a01a65e9806980e201a638b8069829a01a65ee806997be01a63f7806985ee01a616f8069849a)) (q (ReplayFast.packedGroup 6 0x2df403cc8df00f316240654037814a00de003803797b600de30a8037843200da033c05100cf2f14033c8b900cf0d64033c04100cf016c033c05300cf2fc4033c20b00cf019c03cc00700f3197c03ccbdb00f32f4c03cc0dd00f325f403ccb8900f32d0c08c4067978a019e00080678db2019e40c806780ee019e42e806790ae019e5c480679006019e0438a0e80b7173402dcbc500b7000402dc2af00b70b0402dc2c900b72f7c02dcbdb00b709ac02dc21300b7043c02dc87b00b7038402dc00700b7019c40c4053978a014e028805386b2014e10580539172014e0008053832e014e36c80539032014e03b8053882e014e5f3805380f2014e02d805397be014e070805390ba014e42b805397e6014e5c480539006014e2d58053941e014e001805280f301dc03ccbd900f307c403cc4f300f32f4c03cca0f00f306345be405b978a016e028805b9172016e000805b86b2016e020805b97ba016e0cb805b9032016e42f805b8b9a016e02d8079829a01e63f18079845a01e613a8079829601e62b98079810e01e6029807988b601e60fa80798b6601e629a807984d601e604482a680b72f1402dc05100b722e402dc00100b70d6402dc04100b72f7402dc19700b7105c02dc6d900b701dc02dc20b00b7283c02dcb7d00b7063402dcbd300b7016c03cc48f03d9016e5f3805b96e6016e2d9805b97d6016e0ff805b81120e32020cbc500830144020c3590083082c020c8b900830004020c87900832f7c020c2af0083010402dcbdb00b707ec02dc14d00b7016c03cca0f00f301e4067c957019f2df4067c48f101d01e60b28bea80b7010402dcbdb00b7000402dc07700b701e44ab4041978a0106028804186b2010645c804190f201065ef8041855e0106000804180b6010603b804180f2010602080cf8db2033e0cb89fe80f305945f5405b80b601e60b28bea80b7016c03ccbf10465016e5e2805b80a2016e1ac805b9172016e43c805b97be016e157805b8b9a016e02d807991b601e6067807997b201e606b8079800601e603c80538ae6014e0fa805280f3105c03ccbe700f32fac03cc00100f32f1403cc05100f30d6403cc8b900f321e403ccbdf00f30abc03cc19700f31b6403cc07901c72fcc071c20b01c7035c071ca0f01c72c1c071c18d01c72f4c071cb7301c72644071c33701c7078c071c4f90b49033e5e280cf80a2033e1ac80cf9172033e43c80cf97be033e15780cf80f2033e5f980cf8416033e2e680cf8002033e27980cf97d6033e20b80cf82ca033e5f380cf80b6033e46d80cf819e038e50780e3960e038e2d380e3822e038e071813d812604f627c8674819f0594067cbc5019f0144067c359019f22e4067c879019f2f7c067c2af019f01dc067c041019f0924067c19713fd010603b8041978a01060008041819e010636c804197d2010608c80419512010208bcbf115e9038e31580e383c2038e0f680e3913e038e0d480e38786038e5e980e38892038e276815280a30144071c16517d501463f3805197b20146279805181da01461038051978a014608b805197be014602880e381c604f65be813d97d204f6204813d819e022e0ba81e080a3045c028cbdf00a31f9c028cbd900a313cc028c0ed00a3081c028cbc500a30004028c1a100a3022c028cbdb00a3064c028c6d900a32064028c07700a30634028c16700a30784028c051027b2f4c09ecb89027b15ec09ec049027b011c09ec1ef027b2c8c09ec593027b2f9c09ec13d17b9064e3f3819397b2064e279819381da064e1038193814a064e12b8193832e064e32f819386d6064e2bd819390b6064e5e98193878a064e5f38193808e032208bc7e7022f2f6408bc4f3022f03b408bc207022f2f1408bc001022f050c08bc193022f068408bc117039b095c0e6c197039b198c0e6c65f039b15ec0e6c85b039b2f4c0e6c1e1039b2f9c0e6c0fb039b011c0e6c3cf036d045e5ec811781da045e10381178002045e36c811780ee045e0c6811783c2045e028811797a6045e24d8117808e045e5f48117822e2f9a0d0c0ed0343081c0d0c2cf03432f6c0d0c007034300c440141938fce064e5ec819389e6064e0768193840e064e5e281938002064e071819396fa064e087819397d2064e2048193959a064e067819383c2064e0d08193839a064e00381939006064e40c81938582064a0e6c143039b2f6c0e6c2c1039b20c40e6c85d039b20640e6c66316d9068607681a1840e068642c81a18062068655d883081170af4045cbd901170004045c957011701dc045c18d011707ac045c1e101170144045cbd3011706a4045c1a1011715d4045c497011715ec045c08b039b073411b4031800e00c6120803192ae00c640c803180ee00c60fe8031970600c65be803190c600c6204803083fb0af40fec2c903fb2f7c0fec8571061075e2d981d797d609620e6c1f501bd03260c880c98192066a0e1c59103871fbc19a417184162b920b5c00702d700240b5cbd702d702940b5c65f129105160a6814583be05162c9814584ee2f9a094cb270b2504564bd8bd4821f2dfc087cc9f1705041e105831681572f84055c20301570b24189403b829a00ee5eb803b83ae00ee248803b838600ee5f4803b939e00ee061803b828a00ee2a8803b97a600ee0a4803b97b600ee003803b8a5a00ee31c803b90ba) (q (ReplayFast.packedGroup 6 0x2f84030c5b700c303cc5ea40278932009e47180278636009e31c8027829a10b2012c54517e1008e5ea897680332f8400cc5ab0033071c44c400d801a006654b801997d200665458019800200665f08019804600662db8019947e006600480198e1a006654180199526006600c802597d600965ea8025832a00960128027840e009e101802783ea009e0ed8027923a009e0fc882e801b0004006cbe1001b008c006c00d004f10bc013c5b7004f2fac013cbd512d90036013800d801a2f52013c001004f2f84013c2c7004f008c013c467004f071c519400d97d60036000800d8046003657f800d804e0036000800d97c20036204800d82120036085800d8e4600365f3800d80c2003612a800d803200362c9800d800200365f0800d858e003600680638046018e00480638422018e4178063823e018e36a806397c2018e2db806388ce018e079806395ce24a2030c00100c32f84030c2c700c30034030c02300c30064030c40900c32f64030c20300c301b4030c46300c31cbc030c1e100c30664030c37500c3018c030c39302c5009e01180278032009e000802797c2009e4c6802797ce009e013806197b20186101806180da0186024806188c60642013c001004f2f84013c2c7004f0064013c409004f17bc013cbd3004f0884013c20b004f1f64013c24d0fc5009622b8025821a2f9a011cbf115e900660048019800e2f52006c00d0033000400cc20b17c10036000800d97c20036011800d8b6e003600c800d800200365f0800d80460036034800d85620036204800d86160036084800d821600365ea800d804a0036030800d804e00365ec800d947e0036066800d8c4e00361ba800d96a600360d3800d83520036032800d826e0032013cbdd004f0004013cbe1004f0064013c023004f01a4013cbd5004f2264013c1c7004f2fcc013cbeb004f1024013c723004f0654013cbe7004f2434013c0a7004f1434013cbd3004f133c013cbe9004f009c033c39f00cf324c370406197ba018600c8061800201865f0806180d20186158806195120186058806197d201865ec806193c6277a012c45b004b2f74012c009004b0004012cbe1004b0064012cbd5004b2264012c1c7004b2fcc012cbeb004b2eac012c2df004b07d4012c1bf004b25dc012c983004b076c012caf7004b2b9c012c0b50051008e5f88af48033002400cc0190047001c5ea4019817200660fb801997ba00660348019817e00663b180199af200665ea80198c3a0066011801986e6006603e80198012006603080199d3a006600c8025800200965f080258562009675b80258812009678c802580ce009610880258a4e00963768025802a00965b4802595de0096576802596ea00965bb80259dc2009682c8025a0c600963a780258ea200960128079874a01e65ec80799c2e01e62f380799c1201e671080799c8201e61b180799d5e01e63a58079871201e6243807980f202060ca80818e4602065f58081a00a02067258081814e02065f380819ed2020659d8081835602061c18081899e020628680818f22020671d80819d5602061cf808192ee02065f480819f26020652380818e8202063ff8081846a0206753808181ee020605680818f2e020639d8081975e0206075808080f3000403cc20b17c10096000802594fa009644c8025804a01e6103894080cf0004033cbe100cf01a4033c2b100cf1024033cbe100cf0e94033c25517b10186000806197c201865ee80618812018616f8061838e01861f5806197e601865f880618b6e018603c806180c2019e101806797d6019e5ea80679756019e033808784aa021e0a280878976021e102808790720f8a033cbeb00cf2a8c12c4061801201860348061800201865f0806187d601865f8806180ce018603c80618b6e01860e3806197e6018616f806197ba0186204806197b2018636f806184aa018606a80618fc6018631c806196d2018657780618fe601865ea8061810e01860ca8061814e018626b806180c22faa043c001010f082c5f04079801201e60038bd480cf0024033c06700f3001c5ea40679512019e5f480679516019e000806797c2019e03480678562019e5ee80678812019e0338079840601e65008079841201e65e9807984e201e611481f280cf2f74033c00100cf2f84033c1c700cf0b7c033c40900cf2f64033c25500cf29f4033ca8500cf327c033c6df00cf11cc3f1405992de01665f58059801201665ed8059829601660a48059826201665e980598ab201660ec805997ae01660fa80598ab601664b3805981be0166358805980ee0166310805980b22f7a02dcbdf00b7002402dcbd700b72f6c02dc6c300b7281c02dc11900b7029402dc5eb00b72d0c02dc25b00b70da402dc21f0f55014e1398be080a32f84028c2d900a3169c189404197aa074a01bc037008305945f54037808200de5ee8037978a00de028803786b200de1058037917200de000803780b600de029803780ce00de5ef8037806e01e636c807980ee01e603c808783f6021e0a68087901e021e5078087891e2df203cc00100f32f1403cc04100f32f7403cc05100f322e403cc35900f3016c03cc05300f32fc403cc06700f32f7c03cc03700f31b6403cc07700f3206403cc85b00f32f9c03cc20b00f3173403cc21900f3021c03cca0f00f3262403cc97d00f3) (ReplayFast.packedGroup 6 0xe64ad8bda802b005401ccbf100732fac01cc99117a90056027801597d600560fa80158592005610580158b66005600a803980f200e6247803980c200e62c58039904a00e61ec8039885e00e6001803997b600e6278803997a600e60408039915200e65dc803997e600e62c7803989fa00e631e80398072021e5ee80878ad2021e08980878fde021e0f080878cb6021e33980878c8e021e07d81b88103013c040c5b3010307d4040c06101032094040c42f0103000c040c4f101032f4c040cbdb0103082c040c015010301e4040c58b0103034c040c50901030e7c040c48f01030204043cbe9010f1434043ca5317cd02060008081809e0206247808197d602061648081938602061bd808180ee020611580818c520206078808182020792030c04f00c30054030c48f00c307d4030c2c900c30204030c51f00c30184043c19717a902060008081809e02065f58081979a02062848081873e020624780818416020603c80818b66020616480818a7a02060b2808181a602060ee80818f2a02065f3808180ee02064a9808197d2020611580818c520206311808183ca02065e98081880e03c200ac04f002b0b2400ac0150103065c5ea403997be00e626e803989f200e62a18039878600e622f8039807202063868634802b123c00ac081002b2fcc00acbeb002b1f9c00ac399002b16cc00ac1f5002b0b2400ac20b002b0054043c58b010f2094043ca1b010f13e4043c07d17bd00560008015809e0056040801597e600565f580158fce00561cc801585920056105801580c2005650d801589f2005628f801597be00560b2801583ba005636c801597ce005603b8015901e005600a8087810e02260a58089829202261e180898dee2f4a043c04f010f01dc043c99d010f07b4043cbe9010f22dc1e140618b6601865f5806183ea0186164806184160186030808681032fac040c5b3010307d4040c2c90103082c040c48f01030204044c0610113162c043c53d010f2f6c043c405010f01fc043c1b5010f0784043c4bf17a502060008081809e02060fa808197d602062d980818fce02061cc8081910e02065ee8081891e02065e78081818e02065ef808185be020616480818416020628180818a0a020603e8081904a02060b2808183ba020636c8081903202065f38081901e020613280818102021e2f280878552021e044808791c6021e0a58aea81031f8c590407d885e01f6001807d89ba01f613a807d8b3e036203cc5b100f3123c26b4071857a01c6167807182262f7a036cbdb00db0ad4036c0030d6901a65ec8069833601a607a8069888e1a1a033c04f00cf05f4033c18308ed01965a58bea80c72f54031c98d17d50186001853c80ab00046d1404f80022f5a011c1f500471a5c0734019819200660cd801980aa18aa006c0470339002621783ac80030004004cbe10013082c004cbeb0013018c004c00100132f84004c06700130b7c004c06500130b1c004c06100130034004c00900332eac00cc019004701a4011c06d00472f74011c0c100470414011cb890047008c027cbdf009f18ec027c65d009f013c5e9406d803201b6000806d97c201b65ea806d80ce01b6032806d975601b6031806d85be01b6030806d801a01b6004806d80da01c6054807180e201e61258b8480e30024038c71700e30304038cb3500e30fa4038cb03122901b6004806d97aa01b6032806d975601b63f9806d804601b64c188d080d30024034c00100d32f84034cbd500d30064034c00700d30194034cbab00d3018c034c06700d30b1c034c06100d30ca4034c0d500d3200c034c21100d30eb4034c14700d30534034cbd300d301c4034c06d00d32f74034c06900f31fcc03cc02300f32cd403cc23900f309c4099402380c2008e00680239712008e011843680db0184036c00d00db0004036cbe100db0024036c0c100db0b54036cb8900db008c036c1d517bd00665ea801980ca00665d5801980c600660308019801a00660368019803201e65ee8079818201e65c486d4803301e400cc00100332f8400ccaf500332fc400cc06700331c8c00ccbe7003307c400ccbd300332f6400cc4630033002400ccbd50033001c00cc06500332eac00cc2df0033006403ec06100fb200c03eca7f00fb108403ec83900fb12ec1f14079800201e65f0807995ea01e65f8807980ce01e6391807997ce01e60f8807997a601e65ec807988c601e6004807997aa01e6003807980ca01e65d5807980c601e60068079826e01e61a780798d8201e603e807997ba01e629d807981a201e647283ca80db0004036cbe100db2bd4036cbf100db019c036c72300db2f9c036c1f100db2f4c036cbd900db118c036cbd500db0194036cbab00db018c036c06100db0024036c06d00f301e4040c13701031b04040c07d010302ec5ee407d97e201f6006807d818201f6137807d87960cda03ccbd900f3118c03ccbd500f3018403cc21100f3053403cc6c100f3192403ccbdd00f309bc1c6406d97b201b60248a7e80c7019c031c00100c72f84031c2fb00c5019e000806797c2019e163806795ea019e2338bf08033000400ccaf5003300645f840658002019657a806597e2019600c8bf280c70004031caf500c72bfc5f8403d978600f601e8bf280c32fac030c00900c32b84030c00100c310bc030cbf100c3)))) (q (q (ReplayFast.packedGroup 6 0x2fac043cb4b010f0224249402f809e00be000802f883a00be2a5802e80cb2f6c032c09f00cb028c032cb6700cb27cc12f405d80b20176487805d804201762da805d802a017602e806580ca021e5f38087889a021e0008087802a021e03c80878042021e5ed80878416021e2da808780b2021e487808780ba021e032808797ce021e220808781da021e24780878592028202ecbdb00bb000c02ec06d00bb0174438405980020166010805980f201660768059891e016600a8059859201661058059810e01665ef8059813a016602180598146016602c80a78db2029e03b80a7841e029e3e980a7887e029a02cc059013b000404ec04f013b021c04ecbdf013b008404ecbdb013b01e404ec7e7013b03b404ec5b5013b123c04ec015013b0b2404ec20b013b027c04ec003013b13bc04ec0a7013b019404ec20f013b189404ecbe7013b01dc04ec131013b090c04ecc51013b1b6404ec6db013b17b404ec18b1351021e0008087809e021e01c80878042021e5ed808780f2021e45580878fce021e07680878b6a021e2478087802a021e22d80878592021e1058087810e027604f809d800602765f8809d836e027604e80a980ee02a636c80a98db602a60c586c2813b013c04ec001013b248404ec7d9013b314404ecbd3013b05fc2ac40878002021e02780878042021e5ed808780f2021e3f3808781da021e2da8087891e021e00a80878592021e10580878086021e05180878292021e5e980878ab2021e35880878d72021e02c80878db2021e03b80879242021e628808783462f9a02cc04f00b30b2402cc25717a9010e00080588073000401cc021007301e401cc8ab00731f9c01cc0ed0073001401cc5b50073123c01cc01500730b2401cc20b007310bc01ccb79007300e4021cbdf0087010c02cc46b00b3078402cc0a51225010e0008043809e010e1648043885e010e5bc8043830e010e5b0804397b6010e05180438292010e098804397a6010e2ac80438d86010e39380438fea010e5f3804392f2016201cc005007316d401cc0210073021c01cc48f00732d8401ccb79007310bc01cc1f5007301e401cc8ab007303b401cc0150073082c01cc0390087037c021c1af17a900e60008039809e00e61648039885e00e635a8039830e00e65ed80398fa600e603b80398db200e636d8039814a00e6235803986d600e61d98039808600e60e08039846e00e610f80398a9200e6323803992be00e60dc803987ea00e646f8039847a106a010c001004301e4010c8ab004303b4010c005004316d4010c48f00430054010c2c90043082c010c021007300e404ecb79013b2d8404ec727013b061c04ec087013b0274054c0a901631f4c058c07701631b6c058c19f036102a601c80a98b6a02a60fa80a9885e02a657080de813b000404ec04f013b2f7c04eca07013b1b0c04ec81508c1021e0fa8087885e021e1ec8087962a14da041c0010107013c041c7d301070f14041c07701073034041c8ed0db100e600a80398072020e2258083889a020e0328be68073000401cc04f007301e401cc0ed0073123c01cc2c90073082c01cc0390107083c041c45f010701dc041cbd3010719bc041c6d9010705945f54039804200e65f9803980f200e63f38039915600e60768039800a00e62da8039891e00e600a803988b600e61648039841600e604380398072020e5f88083836e020e283808395e6020e053808397be020e04e8083810602a622080a984622f9a053c065014f27c41e1409d97be027659c809d935a0276027809d800202765ef809d904e0276409809d8d7202763d3809d881a022603b808997ce022662889208073008401ccbf30073013c01cc015007310fc01cc3c300732f7c01cc45700732f9c01cc03901130014044cb39011326b4044c82701131ae40d14087800e2f5201cc1ad00730694438402197d600860278021891e008603c802181da00861058021859200860108039885e00e6573803989e200e65e98039802a00e604f80398fce00e645580398b6a00e601c8087821a2f9a01cc0010073117c01cc45b0073314401cc4570073110401cc92100732fc401cc1b700730f0c01cc077007301d401cc98100732f7c01cc25d17d100860008021809e008603c80218fce008607680218b6a00862478021802a0086164802184160086010803983ea00e629b8039811200e65f3803998a200e60b88039889a00e622080398fea00e64908039893e00e603b803997d600e60b2803992ea00e64c080398072021e36c8087810e2fa201cc001007300e404ec25d1299022601080898b6a02260fa80898a6e02264c58bea810f01d4476402180f20086455802183960086027802187b2008603c80218fce0086455802181da008600280218b6a00862478021802a008622d8021859200861058021820e008621580218a5600862c380218b1e008623a80218a8e00865ee8021875e00864e38021906a008639e8021864600865f38021844e008627d80218042021e5f4808780c2021e5f589688043013c010cbdf0043107c010c021010f0d44043c1bb010f0274043c0db010f1804043c2170fd901e603c8bea81030004040c6d90103203c3f14079800a01e65e388b8800b22a400240618b0a0186092815a800b0b7c002c0050a1500e6000803981e200e6098803997a6) (ReplayFast.packedGroup 6 0x54008c5b70023037c008402d809e00b6003802d803200b600d802d802a00b600e802d8fb200b60a887e2804b013c012c007004b0064012cbd3004b002c012c8b9004b03b4012c01b004b20c4012c015004b265c012c989004b25f4012cae1004b2f9c012c01d004b00e4012c7d9004b00945ef400b801600b65f3802d931a2faa012c001004b200c012c7e3004b1e9c012c7bf0025006e000801b809e006e03b801b80ea00b2009c07700c9002e005801397a6004e026801397e2004e00a801388ae004e009801b8b6e006e2d082228027013c009c037002707d40ed400b8016004e4bb8bea80172f4c005c0070017002c009cbdf002700e4009c98317d5002e000800b97a6002e00c800b800e002e005801390be004e43080138072004e40c8013831e2d32005c04f00170004005cbd300170134005cbf10017115c005d04300171734005c1f500170064005c00700173b84005c02500170074005c4910017122c005c47f0017061c005cbe900170604005c52d00170f6c005c9cf0017030c005c8df0017255c005c551001707bc005c0770017032c005c23500170504005c12100171e04005c07b00172fac005cb2d00173da4005c00b00271cdc009c06f00271794009c0130c71002e003800b856a002e005863880270004009c04f00270064009c49100272fa4009c9cf0027255c009c0770027030c009c5510027001c009c3db00270074009c18700271734009c03b002711fc009c48b00270134009cbf1002707d4009c01500272634009cf690027002c009c7370027015c009c06f002709c4009c887002701ac009c915002718dc5ee400b80aa002e000800b809e002e0d5800b8032002e003800b8922002e5f4800b87b6002e725800b8036002e34e800b8302002e3b1800b837a002e15c800b8476002e71f800b8706002e758800b8716002e74e800b9d56002e3a6800b8712002e00580138186004e7c98013803a004e576801388fe004e2458013802a004e15780139e2e004e1ac8013890e004e3c8801383b6004e027801380aa004e00080139e2e004e4e78013a0b2004e5f88013a0c6004e2d48013897a004e802801397e6004e0478013a076004e53d801391fe004e03580139722004e34580138f0e004e5ee80139d72004e09680138ffe004e31b8013802601760aa805d8eca0176711805d9c2e0c7a012c04f004b2fc4012c457004b07d4012c019004b0054012c007004b2fac012c983004b0924012c263004b2714012c4bf004b237c012c05d004b16dc012c1c5004b16a4012c065004b2fcc012c275004b29ec012c345004b2f74012c5d9004b032c012c26b004b2bb4012c02500e318e4038c12300e308d4038c0ad00e31b84038c39f00e31354038c8970a6900960a48025856a0096012813280bb000402ec04f00bb001c02ec01500bb2fac02ec4bf00bb271402ec26300bb092402ec45700bb133c02ec50d00bb0e7c02ecbe900bb1ffc02ecafb00bb076402ec23500bb048c02ec05d00e30d64038c06500e318e4038c2b50a9501960a6806582ea203a02ec2af00bb1f6402ec80f0c7101364c88bea807300042ce4019809a006601c80198032017600a805d80ba01960328071800a01c641880718b4201c6000807183ea01c62478071800e01c603c807188ae01c621f8071889601c65f3807192f601c6038807d8a6e01f650d807d97be01f615e807d8fa601f61e2807d810601f603b807d829a01f65bc807d8f4e20ba038c00100e31734038c00700e310bc038c09b00e302bc038c51b00e30504038c7a700e30534038c07700e3203c038c1e700e30af4038c07100fb15ac03ec33300fb2f7c03ec0ff01dd01e626b8079904a01e62c58079943601e6069807997be01e615e807c80cb0174032c1f500cb0134032c03900cb0064032c00700cb01fc032c583104901764c88bea809b2fc4026c99117d5006601c8019809e00665ec8019800e0066026801980ba00662798019891e006600a801980ca006622c80198f4a00660248019803201e60fa807986e201e603b8079904a01e62bf81e080cb2fc41b8405d885e017601c827c80b307d402cc42f00b3116402ccb21104900e62d8802f91622fc200ac207002b082c1ac4005800a00565ea801593222faa002c04f000b0b24002c005002b0054017c02f007300e402cc1f500b32f6402cc20b00b32fc402cc5b300b3088c02cc6af00b32f4c02cc36700b302bc02cc18d00b309dc00c4039800e2f52017cbe700c500860b0804e8033000400cc593003306e400cc8eb0033061436c4015800a00565ec801597b600560fa8015802a00665f880198b6600660018432802b000400ac005002b2f6400acbdb002b04dc00ac2c9002b082c00ac48f002b013400ac1e1002b2f5400ac063002b026400ac989002b25f400acbe7002b013c00acbd9002b2f6c00ac137002b029400ac65f002b194c00ac245002b0dac00ac179002b2f4c00ac0fb002b032400ac019002b0f145ef4005802a0016002802188ae00860318be6800b013c002c001000b123c002c005004316d4010c021005f2f6c017c059005f2d9c017c05d005f2f7c017c185005f00e4017c079005f1f9c017c8ab005f03b4017c015005f116c017c2c9005f082c017c1b7005f1b0c017c065005f00bc043cbe9010f258c043cbd3010f)) (q (ReplayFast.packedGroup 6 0xa63f7809a804f1384013c447004f0664013c00917a90096270802597b600962238025812e009604980258b660096101802582720096012802797be009e0138029805200b65ee802d82b200b6281802d833a00b6023802d97aa00b65f3853280531fbc04d4027809e009e270802795922f6a012c4e1004b2f6c012c025004f001c5ea402589c2009610180258592009600d8025885e009624780808047013c011c077004718a40f5401d809e00765ed801d89c2007609b801d9286007612f801d814a0076142801d804a007603b801d83d600760f6801d8c5226da00dc005003716cc00dc0ab00370abc00dc90f0037008c00dcbe90037126c00dc01b003b2f6c00ec4e1003b04dc00ec28904bd006e2d9801b855e006e002801b8156006e16a801b85be006e101801b804e006e014801b80360072014c9b9009d0076028801d803a2fca013c9af009d008e4e7804e803b2f7400ecbd5003b183400ec447003b025c00ec093003b164c00ec049003b008c00ec75d003b05b40344019809e006600c801d878e0076002801d8b660076055801d85920076101801d97b60076270801d826e00765b3801d9286007612f801d806a0076012801d80ee007600e80278c52009e5f4802797aa009e24d802783da009e030802796b6009e142802784da016a012c0010db100765ed801d826e131a00dc9cd009d00665f5801993062f5200ac04f002b080c00ac4f303110046454800b801600464c88bea801f013c007c48f0039002e009800b9062002e0fa800b8016003e5ed800f97e2003e001800f801e004615a8010801f002c007cbdb001f2fc4007c003001f004c007c831001f07d4007c00f00232f7c008c11d0023286c008cbf3002316a429b400f809e003e5f8800f8026003e029800f832e003e005800f97b6003e001800f9062003e0fa800f802a003e036800f8032003e2d4800f97e6003e5f5800f938a003e124800f8022003e50b800f80ee003e007804280332fc400ccbdb0033000c00cc96d17d5004e00980198b6e00ba009c01300332fc400cc99117d5004e005801397b6004e001801392da2faa008c0010023013c008c00b002301b4008cbdb00230ad4008c00300231734008c409002300ec008c491002311fc008c48b0023097c008c05f00232fa4008c5e500232f74008c9cf002300cc037400b8022002e005801395c2004e5f8801388ae004e5f38013931a2faa005c0110017002c009c1f500272b84009cbf1002710a40ed400b8026002e008800b95c2002e5f8800b885e002e005801983ea006600c801b8a62006e22d801b88b2006e5ec801b8e2a006e3f380f88033000400cc0130033004400ccae100332fc400cc0070033002c00cc08d00332fa400cc0150033124400cc50d00332f9c00cc98d17d5004e009801997ce00664c68bea80270004009c0130033001c00cc00b0033023400cc49117d1004e0008013809e004e2e680138022004e570801397e2004e0c38013885e004e00380138016004e046801397d2004e0fa8013802a004e00980198e2a006600c801b8b6e006e0e2801b98ca006e2d4801b872a006e5f5801b86b2006e5f9801b89aa006e4bb801b931a006e124801b84c6006e4e2801b8222006e560801b823a006e443801b91be006e5ef801b97ba006e2ec801b8116006e065801b825e006e07e801b804a006e31c801b942e006a012c04f004b2fac012c9c5004b2b84012caed004b10bc012c123004b08d4012c0ad004b1b84012c025004f0e5c29a402582de00961008084803718e400dc0270cd5006600c801b8022006e570801b80362fc2009c01900270044009cae100272fc4009cbd90027004c00dc04f003716dc00dc5a900372fac00dc35900372fcc00dc9c500372b4400dcad900370df452d40138002004e02780138022004e570801397e2004e23180138b9a004e0c38013885e004e00380138016004e046801397d2004e0fa8013802a004e45780138b6e004e0e280138b52004e5f5801397e6004e4bb80138492004e13180139582004e08e8013910e004e46f801397be004e5ee80138026006e045801b8bb2006e095801b8276006e29a801b9122032a008c01100372fc400dc99117d500460008011809e004600c8011806e004600e8011800e00460058011811a00465f48011802a0046008801b8a1a006e5f3801b931a2faa008c04f00230064008c0110037006c012c5cd004b001c012c5a9004b2fac012cbf3004b260c012c977004b098c012c9c5004b0474012c887004b00a4012c177004b048c012c26b004b2f7c012cbdd004b200c012c2b511c1004602780118016004600c8011802a0046012801197e2004600e8010804b26445f5401b809e006e00c801b8016006e00a801b9062006e00e801b8022006e5f8801b93222faa008c0010023013c008c0370023001c008c08d00232fa4008c5b700231434008cbe7002326345f5400b809e002e000800b802a002e003800b97a6002e005801191720046418801181da0046008801b805a006e160801b9006006e02580308023004400dc00b0037001c00dc1870037006c012c97717d5006e000801b97be006e503801b96be02da008c02500232f4c008c00b002322e4008c0ed002320c4008c1f500230abc008c02d002310bc008cbf10023001c008c01b0023) (q (ReplayFast.packedGroup 6 0x2fac010c9c50043080c010cbdd00430b54010c31500430924010c5d90043005c20a4015826e00560a687e280230004008c04f0023007c008cbdf00230abc008c00d00230014008cbeb00232f0c008c9c50023080c008c6d900232064008c011002b005c00ac023002b048c00ac025002b04e400ac13b002b04dc00ac12b002b1a1c00acbd3002b2f6c00ac021002b099c00ac409002900864a2802197d60086217802195c20086577802195da0086013802183ea00860ed8021824e008617d802197ba0086010803c804f16ac013c4f9086100960008025809e0096002802597d600964e28025903200960118025824600961018025803e00965ef8025855e009636c802580ee0096006802597860096507802584ce009652d8025885e00960f78025804a009e5778027846a009e5ea802797d625da012c15717b5008e0008023809e008e1018023800a008e5f58023938a008e00f802397be008e15780238db2008e03b8023801a008e5e18023804a008e17d8023849e008e507802384ce008e217802397aa096200bc04f002f01dc00bc1a9002f005c011c139004704dc011c15d00472f4c011cbdb00472fa4011c0291325005e03b801783da005e0118016804b0094013c01f004f2f7c013c2af08cd0096006802580262f52010c14100431fc420a401185be004600f801197be0046157801188ce00460088bd4803f013c00fc001003f007c010cbdb00430b04010c00d00432fac010cbc300432714010c021004b2fcc012c5ab004b1b64012c077004b0bb4012ca1f004b2f5412c4021809e008600f802197b6008609b8021858200860068021800a00865f58021978600864e280218406008659c802185de00861348021870a00862048042803f013c00fc00d003f001400fcbeb003f2f0c00fc9c5003f007c010caef00430084012cbf3004b2ce4012c2ef004b0004012c04f004b2fcc012cbeb004b2064012ca07004b05cc012c6b112b1008600f80218b56008622c802183b607d200fc04f003f003400fc005003f2fac00fcbc3003f271400fc267003f0a3400fcbe9003f007c010c2c10e0d007e027801f800a007e5f5801f801a007e4e2801f821e007e401801f809e007e000801f938a007e4318818803b2f5400ec5fd025100660278019800200660bd8102802f12145f44013978a004a006cbeb001b0004006c04f001b0064006c2af001b2f7c006c2c1001b2f6c006c459001b16dc006c005001b080c006c9c5001b0084006cbe7001b254c006cbe9001b06cc006c6d9001b2064006cafb001b0234006c077001b2f4c006c047001b003400bc025002f016400bc01b002f200c00bc01d002f2fcc00bc1c3002f1fbc00bc863002f0c3400bc135002f00fc00bc017003f2f7400fcb7f003f056400fc15f003f102400fc8d5003f0c9400fc1e7003f01cc00fc01f0055009600c80258b6e009602c8025855e00965ef8025858200965ed8025803600964018025847e2fca010c04f00430004010c9c500430064010c2af00432f7c010c97f004325cc503401d809e00764e2801d978e0076401801d90c62e0a00dc04f0037271400dcbab1631006622c80198b6e006610180198032006e5f4801b92a6006e5f380628033000400cc04f0033273c00cc0190037057436c401997aa006610180198b6e00665f580198032006e189801b88d2004a00cc0010033013c00cc2030033001400cc9cf00331b6400cc0210033102400cc3db003301dc00cc08d00332f4c00cc14f003314b400cc5b70033006c00ccbe70031006e5f5801b97a6006e22c801b801a006e2ab801b81ca0e3200cc5b70033077c00cc11b0033016400cc5c9003323945bf4005809e001610180058b660016164800597aa001600c8005800a006e247801b803600765f4801d939e0076000801d80421b6200dc48f00372f5400dc50d00372fac00dcbe7131900660b58019800e00662708bda800b013c002c01d000b001400cc9c317d500160008005809e0016012800589c2001626e8005885e00160028019803a006600c801b97aa006e00d80278b66009e05580278592009e10180278db2009e03b80278042009e31480278906009e059802797be009e0a1802783a2009e5ee802785ba009e0f48bf2801b118c006402597aa075a00ec5b3003b0074012cbd5004b09645f5401d803a00960278025938a2faa00ec4e1003b10bc00ecbe9003b126c00ec2c9003b080c0404019803200765f4801d8d022faa00cc04f0033009c00ccbdb003304dc00cc13f0033087c00ccbd50033138400cc0c50033006400ec005003b16cc00ec0ab003b0b7c00ec2c9003b080c00ec49b003b2fac00ec025003b1bec00ec01d005b010c016c1ed005b1e345ef402797aa009e003802797d6009e013802d88b200b65ea802d800e00b62d9802d815e0252013c001004f013c013c681004f2fa4013c49b004f0b24013c203004f203c10d4025938a013a00dc01b004b16cc012cbd5004b09645f5401b809e006e101801b8592006e217801b804a006e5e9801b89c2006e5ed801b8cde006e013801b97be006e00d802d800200b6027802d8db200b6279818c805300044b04027809e009e012802797a6009e21780278406009e2798027809e009e270802797b6009e3378027812e009e0498027804e00a60ac802997ba) (ReplayFast.packedGroup 6 0xbeb00030004001c99117a900065ea8001800600065f3800180420002001c10d17d500060018001801200062178001800200160028007977a2faa002c1f5000b2fac002c4cd000b0034002c58b000b0f64002c009000b000c002c42f000b0004002cbab000b2fcc002c023000b2f74002c007000b2f6c002c02b000b00a4002c01d000b00d4002c005001700b4005c21f00170094005c031001500365f5800d80060036008800d80120036217800d800200365d5800d97e6003601a800d97be003600c800d805e05a2004c009001b2fac4c8400983ea002626688248007004c001c00f0007000c004c00d00132f9c004c4cd001100365f5898c801307d4412400380060026004800d801a005a004c027001310bc004c48f00132f6c004c009002b007c00acbd3002b084400ac14d002b00ac00ac033002b203c00acbe9002b00545f5401797d6264200ac015002d002e005801a803b007401bc00b007d00d600e80358016010a019caa5003900b616f801c8057082c00e402985820072013c2c90039008e27e8bf08043011400e400f801e00765f0800b801600765e38bea8017002c5ea4003800600765f8804080072f64001c01d0007000c5f0401d97d600765e3803c80372f8400dc3130037072400dc2df0c8d005e003802680272fac009c99117a9003e2d98bf0801b13845f84005800a003635f800d814a0036003826080030004006cbe1001b002c5ea4001800200360058bd480032f54000c001001b2fc4006cbeb13210006007800185820006000800d97aa0036233800d801a004e5f580138022004e5c1801391ca05a2007c001001f2f6c007c00717a90006007800197e60006009800197d60006000801797aa005e008801792ee005e4c180178046005e5ef8017841600da000cbeb00030044000cb83000300d4000c7e30003200c000c001002f0abc00bcbdf002f218c00b4001881200065f580018002006e105880e801f003c00dc01300372fac00dc0350037102400dc01100372e0c00dc02d0037006c00ecbd5003b0074010c20b010100765f5801d8022007600b801d967200760fa801d932200764c6801d82d200765f3801d8246007608d801d803a00862f980218002008603b802197be008620480218786008610581e4803b263400ecbe7003b264400ec1f5003b000c00ecbd9003b102400ec445003b073c00ec38d003b2f7400eca37003b034c00ec8d9003b082c4e340138b6e004e5ea801397e2004e5f58990801f003c009c013003b007c5ea40138072004e0148bea801f2f54007c00f00272fc41b8400f8096003e023800f97b2003e01c800f8582003e024800f8056003e5f4800f8076003e5ea800f8042003e007801388ce004e2db80138a1a004e267801397ce004e22d8013802600763dd801d8f820076128877a802700e4009cb7d002723f4009c013003b2f7400ec01d006704540194021951600860108bea809700ac025cbe900972f54025c39500972fac025cbe71319011e5ea80478072011e001804797e2011a024c2070093082c1d3404797d62642021c20b0a4100fe16086b6806f00dc5f0403d80162f5201dcbeb00772f5401dcbc7001500e65f0803981da0e9a01bc2ad0a2d0006000821c806b099c02740338232013a018c6a3009d00be0008142805b05dc027402b8846013a014cafd009d009e00086d8804b1b9402740238002281a010c7a3009d007e198804e802f000440c40159386013a009c9b9009d00464e2804e801b194c02740058cbe013a001cbeb00070034001c003000b0b04002cbdb000b001c5ea4003809e000e001800585be00160028011801a00460098011814a00465ea8011800e00465ed801184c2004610f80118dca004602780118ca600463318922800b013c002c00d000b0014008c2af0023000c008c2d900232fcc008cbeb00232eac008c011002b10bc00ac177002b2f5400ac04f002b2fac00ac9770231000e00680038026000e0018bea8027013c009c139002704dc009c0e917a5000e02780038002000e002800388d2000e4e28003801a000e10180038022000e217800384ce000e5c180038812000e009800397a6000e001801585c6005650780158f86005644a801592d60242001c04f00070004001c00500070034001c9c5000711a4001c01300072f4c001c42f0007099c001c409000701dc001c21500072254001c4670007000c00ac37b17b5004e02780138cbe2f52008c00d002305ac5ea400d8022003600f800d97be0036157800d801a004e1018013802a004e18a801380262f5200ac04f002b005400bc01f002f2f7c00bc2af002f003400bc005002f2fac00bcbc3002f271400bc203002f0b7c00bc021002f092400bc2ff002f15bc00bc077002f005c011c1eb0047283c011c0bd00470a14011c267004708bc011c42f04bd008600f802197be00860088021855e24ca00ac011002b007c00acbdf002b0abc00acbeb002b003400ac203002b053400ac139002b04dc00acbd3002b2f6c00ac01500432bbc010caed00430084011c023004b0b7c012c2d9004b019c012c2290079008e18a8023820e008e2d5802380ce008e114802397e6008e443803c8043013c010c13700432f6c010c12b004304ec010c14d00430044010c01f00432f7c010c2af0043)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000002000000110000010000000000020001000000000100200001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000002000000110000010000000000020001000000000100200001000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000002000000110000010000000000020001000000000100200001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 45, 56, 96, 113, 160, 184, 188, 217, 253] 0x2000000002000000110000010000000000020001000000000100200001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 108 ≠ false
    have hv : Q7.OrbitH7.ext p d 108 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 43) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
