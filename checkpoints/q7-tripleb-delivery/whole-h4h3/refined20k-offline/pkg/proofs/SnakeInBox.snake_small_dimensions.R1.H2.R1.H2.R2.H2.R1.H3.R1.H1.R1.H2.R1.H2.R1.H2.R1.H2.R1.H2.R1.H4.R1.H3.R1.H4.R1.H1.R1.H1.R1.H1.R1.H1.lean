import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1528f4)) (leaf 0x1da2b45288d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1822f45689d)) (.fork (leaf 0xf21a433865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x16a2cc52895)) (.fork (leaf 0x1021842e851) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16228448889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a23346588d)) (.fork (leaf 0x1021c436851) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c48821) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x63e)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xc21742d855) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f636c6589b)) (.fork (leaf 0x13623445883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x14227c4b88f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x13225c4a889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635c69893)) (.fork (leaf 0x108175) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xda19416825)) (.fork (leaf 0x1622a453889) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(finish h)⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15687c)) (leaf 0x1de2c45782f)) (.fork (leaf 0xf21642b819) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646a899)) (.fork (leaf 0x2022043f861) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x102169) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x16e2cc53837)) (.fork (leaf 0xe619c31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da394628a5)) (.fork (leaf 0x1aa2744a893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1622b448831)) (.fork (leaf 0xc217c2b84f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2744680d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ca35462845)) (.fork (leaf 0xe21bc3384f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xde1a433847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1762744d893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c69857)) (.fork (leaf 0xee19c2b837) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xda19426845)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1548f8)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xf21642b855) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c64859)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1822fc5d8af)) (.fork (leaf 0xf21a433829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1ba2844e895) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xd619431843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1d2394718c5)) (.fork (leaf 0x16625c49883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3344684d)) (.fork (leaf 0xea1cc29833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e821) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21742a84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15a2744688b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13e26c4781f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f22e45a839)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc39857) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x18ff1862e)) (leaf 0x1de2bc5382f)) (.fork (leaf 0x1b617c2d84b) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1be36c698cb)) (.fork (leaf 0x18628c41803) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ca1b434865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e27c4c897) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16a2cc51833)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b6334658c3)) (.fork (leaf 0xde19c2782f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x6704e)) (.fork (leaf 0x1822844f89d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1822f45d89d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b627c4d893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 63 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1538f6)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c6a899)) (.fork (leaf 0x1f61ec3986b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe21a433849) (leaf 0x12589a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2744d895) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1722d452895)) (.fork (leaf 0xe619c32863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x12e25449883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3346288d)) (.fork (leaf 0xee1d439833) (leaf 0x12c828))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e899) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822c4578ad)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1ac2682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ca19422825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1422644a889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba354698c5)) (.fork (leaf 0xf21dc39837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x620bc1682b)) (.fork (leaf 0x1722a452889) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 58 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x15787e)) (leaf 0x1de2fc578a7)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c698cb)) (.fork (leaf 0x14622c41803) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d61b43584b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ca1b432863) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c234466851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x16e2d459833)) (.fork (leaf 0xbe16c2b81f) (leaf 0x11a804))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13e2444788b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x5a034)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xee1bc33863) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be3646b857)) (.fork (leaf 0x1021e43a839) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62b45588b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1558fa)) (leaf 0x17e2c45788f)) (.fork (leaf 0xc21642b819) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3783f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a432849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744681d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xe61ac33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61cc31853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba1340e80d)) (.fork (leaf 0x1c629451883) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822c457831)) (.fork (leaf 0xba1542681d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2744888d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023f460881)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xee1a433863) (leaf 0x122814))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d638c5586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc2b837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b45588b) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2b9)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1b634c6585b)) (.fork (leaf 0x15226444809) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023045c8a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ca1a432845) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ea1d439855) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1111b3)) (.fork (leaf 0xfe17c2781f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224447889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d63346588b)) (.fork (leaf 0x108a0f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x79072)) (.fork (leaf 0x1c22844f899) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124818))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1b23542c855)) (.fork (leaf 0x1d62ec558a3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(start h 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(bitC h 24 1 2 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17aeee2a4)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219c32829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744d81d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2e45a895)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1a22c448889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da344668c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f821) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc21742d81d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19623445883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b43584d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1be2844f88f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822e45a899)) (.fork (leaf 0x1ca1d432845) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1722644b889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b2354698c5)) (.fork (leaf 0xf21dc39867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xde19c17827)) (.fork (leaf 0x1d22a453889) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 57 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1887092ac)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x1b21642b819) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b23544c859)) (.fork (leaf 0x2022043c861) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61b435863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xe61ac31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ca31452865)) (.fork (leaf 0x16a2744c895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba1540e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x16e2d4598a3)) (.fork (leaf 0xc217c2781f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xee1a433847) (leaf 0xd259d338))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1762744d88b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e43a869) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 61 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x181efc2a8)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1b21642b855) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235c4c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c4778b1)) (.fork (leaf 0x17a2844e88d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xe619431843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x16626c49883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf61dc39853) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x19222424809)) (.fork (leaf 0x14e29451883) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1622bc54831)) (.fork (leaf 0xc21742681d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1942682d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1cc33857) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2b5)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1be36c6985b)) (.fork (leaf 0x15224444809) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xea1a432825) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc32855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2b452825) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762dc59893)) (.fork (leaf 0x1be17c2b84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14224447889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x72064)) (.fork (leaf 0x14227c4e821) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e6f52a6)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xc21642b855) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1f61ec3983b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d21c434867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc758af)) (.fork (leaf 0x17a2744d81d) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea2d452895)) (.fork (leaf 0xce19431823) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d6394718a3)) (.fork (leaf 0x16625449883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x19a3144684d)) (.fork (leaf 0xf61d439853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe214427849) (leaf 0x18620c21803)) (.fork (leaf 0x1822844e891) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e22c4578ad)) (.fork (leaf 0xba16c2681d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15a2444688b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43282d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1be2844f81f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f22e45a899)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121892))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1b22644a889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21dc2b837) (leaf 0x1308b0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722c454889) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 58 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x18bf102ae)) (leaf 0x1de2bc5388f)) (.fork (leaf 0x1b61742d84b) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63746d89b)) (.fork (leaf 0x14624c41803) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ca19431825) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2744a815) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234466851)) (.fork (leaf 0xf21d439865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1762d459893)) (.fork (leaf 0xbe16c2781f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x5d03a)) (.fork (leaf 0x14227c4e899) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xde19c31827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62744d81b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b235c63897)) (.fork (leaf 0x1021e434839) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 62 6 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1857032aa)) (leaf 0x17e2c45782f)) (.fork (leaf 0xf21642b849) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043f87d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d21a432829) (leaf 0x12681c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xd619c31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1aa2644a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe618c29833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xda1341680d)) (.fork (leaf 0x1662ac51883) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1622bc48831)) (.fork (leaf 0xfa1742a81d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1aa33462845)) (.fork (leaf 0xe21bc35867) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1762cc5583b)) (.fork (leaf 0xd219c31827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b627c4e89b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc33837) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x20230440841)) (.fork (leaf 0x15e2b45582b) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2bd)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f636c6985b)) (.fork (leaf 0x1922a444809) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19631461883)) (.fork (leaf 0xe21b43584d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xea1b432845) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b635469853)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1422741081d)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2d4598a5)) (.fork (leaf 0x10aa13) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16224446889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c6588b)) (.fork (leaf 0x1021c437869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f891) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1ec3983b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x20238440861)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(start h 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a6ed2a4)) (leaf 0x17a2b44682d)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c32849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17a2844e89b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1021842e821) (leaf 0xba56d236))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1a228448889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19a32c4684d)) (.fork (leaf 0x1021c434831) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f821) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xc21742d84d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f636c6585b)) (.fork (leaf 0x15623445883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a631c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1be2844f897) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f22e45b899)) (.fork (leaf 0xea19422825) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1422644b889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635c69853)) (.fork (leaf 0x10a175) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x15a29416825)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 57 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1568fc)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043f841) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x16e29c4b837)) (.fork (leaf 0x1c61cc33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xc217c2b81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2702e03c0400720d81a018) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xde1a433827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b62744d893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xea1942a845)) (.fork (leaf 0x1762b45588b) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 12, 60, 92] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1816fb2a8)) (leaf 0x1622bc5388f)) (.fork (leaf 0xb215c2a819) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23646b859)) (.fork (leaf 0x102a03) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21e434867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422744a81d) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xd619431823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a625c49883) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61dc39863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e821) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21742a81d) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2744688b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc778df)) (.fork (leaf 0x13e25c4781f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2f45d83b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1b22e44c889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2b3)) (leaf 0x1de2fc5788f)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13224444809) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xea1a432845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b452825) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1762dc598a3)) (.fork (leaf 0xbe15c2781f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x12223c46889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1d6334658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x6a054)) (.fork (leaf 0x1c22844f89d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0x132834))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762bc5582b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 1 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17def42a6)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe21a433829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xce19431843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1d6394718c3)) (.fork (leaf 0x13625449883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1da3346284d)) (.fork (leaf 0xf61d439863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14620c11803)) (.fork (leaf 0x1422744c821) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1622bc56891)) (.fork (leaf 0xfa1742d84d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x13a2444688b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x19a324628c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2844f81f) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1722d454839)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1722644a889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21dc33857) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 58 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1578fe)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1b61742d853) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6985b)) (.fork (leaf 0x18622c41803) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61bc35863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744681d) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ca19431845) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1762d4598a3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1c23746689d)) (.fork (leaf 0x15e2444788b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a824))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xde19c31847) (leaf 0x123896))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1762744d81b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021e434859) (leaf 0x106605262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x1762bc558a3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x184f022aa)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1b21842c857) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23646a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd619c31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ca38c62865)) (.fork (leaf 0x16a2644a893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61cc31833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c629c51883) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e22c457891)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1da1b42682d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023c460881)) (.fork (leaf 0x1be27c4781f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219c31847) (leaf 0x122894))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17627c4e89b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2bb)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1b616c2581b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f636c6989b)) (.fork (leaf 0x19226444809) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b435865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca1a432825) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf616c1d81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1be17c2781f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14224446889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021c43786d) (leaf 0x12b826))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4c821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124898))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(start h 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x153876)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3946686d)) (.fork (leaf 0x17a2744d895) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xd619c32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x202384688a1)) (.fork (leaf 0x340580a012223846010) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a23346288d)) (.fork (leaf 0xee1d439863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e899) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1622bc568a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15626c45883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c634c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x14227c4781f) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822e45a839)) (.fork (leaf 0x1ca1d432825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1b22644b889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21dc39857) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xee19c1b827)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 58 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x188f0a2ac)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1b21642a849) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1be3746d8cb)) (.fork (leaf 0x12622c41803) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ba2744a81d) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe61ac31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2744c895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x16e2d459893)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x102139) (leaf 0x1ba36c6685d)) (.fork (leaf 0x11218d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x5602c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd219c23827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62744d88b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be3646b897)) (.fork (leaf 0x1021e43a859) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde19c27847)) (.fork (leaf 0x1762b45582b) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 61 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15587a)) (leaf 0x1622bc5382f)) (.fork (leaf 0xc21642b849) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xe619431823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea394718c5)) (.fork (leaf 0x1a62cc49883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1cc31833) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16629451883) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822c457891)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ca334648c5)) (.fork (leaf 0x1da1b43284d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc60881)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xde1a433863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13e2744d893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2b7)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1b616c2981b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19224444809) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ca1d434865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a472869)) (.fork (leaf 0x16e27c4b893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d439865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d452825) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16224447889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x73066)) (.fork (leaf 0x1822844f899) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1ec3585b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d62bc5582b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x154878)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xb215c2a849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23646b859)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a433849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17a2844e895) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xe61ac32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1d639471863)) (.fork (leaf 0x1a625449883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba3344684d)) (.fork (leaf 0xea1cc31833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12222408809)) (.fork (leaf 0x14227448821) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1622bc56831)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19a2444688b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1722d44c839)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1722844c889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1dc39867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x18c7112ae)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63746d85b)) (.fork (leaf 0x18624c41803) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea1b434865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2644b893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233448851)) (.fork (leaf 0xf21d439855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1762d459833)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d236464889)) (.fork (leaf 0xfe1bc3382f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x6604c)) (.fork (leaf 0x14227c4e891) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xce18c23827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4d893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235c63857)) (.fork (leaf 0x1021e42c839) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762bc5588b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 62 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x185703604)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1b21642b849) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235464859)) (.fork (leaf 0x2022043f879) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17e2ec5789f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2dc59837)) (.fork (leaf 0xe619c31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d2394628a5)) (.fork (leaf 0x16a2744a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c62cc51883) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e22c457831)) (.fork (leaf 0xfa1742681d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15a2744680d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ca33462845)) (.fork (leaf 0xe21bc3584f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x85)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee1bc34867) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e2744d81b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc2b837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea15422815) (leaf 0xba15426845)) (.fork (leaf 0x1762b4558a3) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x2bf)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x11e23445883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a631461883)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x14227c4d897) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822e45b899)) (.fork (leaf 0xea1b432825) (leaf 0x120890))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239454869)) (.fork (leaf 0x16e27c4b817) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b635c698c3)) (.fork (leaf 0x102175) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x14227c1081f)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0x1021842e859) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a224446889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d636c6584b)) (.fork (leaf 0x1021c437851) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f891) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1822f45a89d)) (.fork (leaf 0xe21a433865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1ec3585b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd219c32863)) (.fork (leaf 0x1622b44682d) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(start h 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e12159cfbb0a0e3ef209ad00f026a404214ec29d16c90aae53286dd15060aaa156cb65103e206c14e42ab92ea292a14ec75f184a1d8214bc7db16da23e448f86db168e2392149c7e515c90a263718732850b2db411282648507240c5b4410181c6040409242778e663094398427596ce2dbc13687a50f560484092897112962652136cb67100e30e440240f181e20482135c11b024909a670f82571c41099e14b8b6c8417082c5b9426585262db2131c91f11c909765b8824317ce0de2122cb4512ea2b82121c37d16e1090614e8b6c847f168c5bc423d929e265211dc3370662047a11cc18709e108de14e8bd7052d08d6209840f024508ce24485aa84631264107c5d70b3d08265028208841b0ee41dd811e8417044c4ec820994120492103cb6b0bb2028412341f79652169a0fac5d90b3d07ce4d989b5024107c62cf81ef876a0ecc08f41ed96d6093c5e3824a82272dcc4ea811313b107a62dc889083cf0eac1d4811e83bf26c452641d987060e2409141d5a06241020b2c1651d09074e0b28e82839f059474041cd82ca39fa0e5c1651cf904ee09d8d94838b04ec6c941c3827636420dfc13b1b1d06ee09d8d8c828f051c6c341b5828e36120d5c1471b0506a60a38d80834b051c6bf4149829235a20d0c1491acd067e0a48d64833b05246b1419b829235820ccc00b1ab1065e0aa8d02832b0554680419382aa33fa0c8c15519f9063e0a28ce08297052c668418d8296333a0a6c14d1985056e0a68cc0828332cc0ad81411949062e0ad8ca083132d7c33240a996c202a20c0c2fb12c22dd20bdc3b1023d05de18b837482eb1df43bf8b8482e704a435189bb0d3105be74c8e9b02d70c645b841659cf2000473d41639ad61ecc6b64161811a021a017cb6f06aa00bc1ae415f96ce2034608880a82b3336466d814f8d5a2da2053c0a716d505266ae812b1abd051e6bd8d7d02872dac0c48b76827f35ac5e18d6c827b365c6cc81b50fba2d9a09dcd89025e362a09ccd491a8e2ef468e400b8016350c698400b82be04f40aa8d0502a633dc0a78ce70296335c0a4813b027e050c0a38139001640fc81e8c668017002c63a41398272320a0a3c1471919050e0a18c9a827f04fc655413b827632ea0a4c149199104f60aa8153028a052c0a68d191a3634246818cf319ea33ac6718cd1198605640a0813d1946329464f8c93016a32420acccb3195e05620afc15502a605146968d2f1a3a057468a8d0319ea338466c8ba719b5057668e8d07176a34220adc15b191e049c648415b827a324a0acc74f16c9055667c812d19f5054e0a2814f19c905160a98155028a050409e8cb5196e32bc6518ca5193e324c0598c9082ab053466241538296334a0a7c14f029a0524663414f829633520a6ccbd000632fa0a5cccb025233320a4c13b028a32e209dc13f027632a209fc143027e32620a1c1470286322a0a3c147029240f481d8c648293002c6394147827232020a2c13b0282329a09dc13f0276325a09fc143027e32220a1c143028a40ec81c8c62828b002c6384143827231fa0a0c13b027a325209dc13f0276321a09fc13f028240e481b8c608283002c637413f827231f209ec13b190a04f409f90352066317209fc00b18d504f609c8c78827704ec09e9037206a317a09ec00b18d904ee63d813996c231da005cb5d18d100260048c0f001504de0048c0d001504d60048c0b001504ce0048c09001504c60048bfd0015001e0048bdd001500160028b95000d04be0028b93000d04b60028b91000d000e0028b8f000d00060008b8d000504ae0008b8b000504a60008b890005049e0008b87000504965b18b5f1701048e5b08b5d16fd04865af8b6316f9047e5ae8b6116f5047659c800a823725bc003411992da001a08bc96b000d04564b480068227259c0034111928e000a087c7d1000d04363e7800682171f3400341038f96001a080c7c9000d03fe3e3800681fb1f1400340fb8f86001a07cc7c1000d03de3df800681eb1e7c00140f18f32000a076c6d1000d038e367800681c31b3400340df8d96001a06ec6c9000d036e363800681b31b1400340d78d86001a069c6c1000d033634b800281971a4400140c98d1e000a063c683000d03163408006818719fc00340c18cfa001a05fc67b000d02f633a8006817719cc00340b98c8a000a05bc643000502d63208002816718fc00140b1800e18f400240af800e18ec00240ad800e18e400240a5800e18dc00240a3800e18d4002409f800e18cc002409d800618c40004099800618bc0004097800618b40004091800618ac000408b8006189c00040858c320022041c617001102062f3800880ff1794004407b8afe002203cc481001101de196800480eb0ca40024073864e0012038c2e1000101be0d0800480db067c002406b833a0012034c19b0009019e0cc800480cb065c002406182ca000202fc0c10009016e05c800480b302d400240558166001201ac0b1000900ce0428000806301fc000402f80ee0012016c075000900ae0388004805300cc0004027805a0002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3cfc7a0832b07c90f7e5b6891f07bd0f6e5bb85d507b51236572857316e1059e095848d02da059a1c0cb6710960e02130cb79073e16d41308bd70b5113ee1308b7886e7049c1b9448b96ee2c4413a84fa85c704a4050808680030004175848b05c50ede5bc83b703e908c61188b7889f335243ba8d4689ef1bf4436817289eb1cd460d873a89e729246168a5089e32de42d48bd70b4513ae2d38b7889cf167c5bc44e589e22dda270c89516d1137e4498b6889b300044a444d595562dd2269c1370c2913464718b6c899f275c5b940a9814e02a2266c00105c5132e4ec8b728987000c34344bf82622a2225ec99d16dd12ee095816687d30fa45b943ed87da2dca242c131090912ce094808686ab0d545b74037824e00da1a9c35316dd0cbe002832e8963134c5ba44ab899e2dd2254c4cd16e9129e2798b76894b13ec5bb449d89f22dda24dc4f716ed068e09781a283c7078c5b341dd83ba2d9a03ec00300f907860f08b66849309245b5424b84962daa126c24d16d50dde1bb8b7086bb0d745b7435b86b62dba1abc35716dd124e5568b7489232abc5ba4483901a2d9a240c80716cd11fe5588b7488fb26545b7447b826e2d3a1bfc37f16e10dd61ba8b70801300245aa447991222da223bcaa716e911d62d08b7885330a645b6429b85362db211bc23716d911ce3b28b6488df04a434c446d8ed22d92234c75f16c911963b38b6488c71d845b2445d91d62db2229c76316c911464728b6c889f23845b644458012186a0cfc5090a1e2e0a028c22516d5013e028804f16de198c5b3414d833e05346a88d471a921dd45b2443d9a0e1bec684414d829a34c221dcb6d11c630f447341db83b62d9a1a2c3450696047a219cb770bc22ddc0c3818e885323d43558736884f291c6278a4c882b372c4278dcc87fb2b946288adc878b0f14658414d829a34ea1cec39d20090fee1ce900282b3056466e4391872233b21fcc99716dd0fde7f08fe30ae62dda1fac56d0ac22e0a1c5ceed07163bba1f9cf3f14163d021f8c85d043a04941f7c00502450fae72f82bf1cb90f9e7178e131c150f9650d8b8486b30d645b743e3923e23821efc6f711c10f6e18b84fa87b32dbc1ae8b9906b10f5e5b585e10136091a107c20f16f10f3e32a8994878f1f843f48120857f248c5b682bf16d50e665b682a505c90a565b682a5052a0dee117822d023d0c8633881a186f62dc20ccc7f90ff604820cac4f516ed063e2b8832082bb049c32441558fea1fb409041538f522242030c06100e2047a0a4c9bb137204820a3caf3151e0ca20a2c411081a2e0a09fceed07323bba09dca4b18ae291a005c13f034204ec0a3814b1af205240ca818f001605140a981551ab2356c0ae81991a1235243808cda8333338467a81991a123524675873f16c906666818cf11a02345c6948d311a7d063e0c78d11033204e46924195833204e40ca8d291a82002c6ad41a1827a368a09fcdb71b6a06846d2813f1b4d06860a58d75036a07140c9c13d1b41052e0d08193029a35040a581951a55064e6ab814d1a7634c20a6c14b1a4e34940ae81411a19052e0a0818f1a2505060c983c7079e052c0a683c502810f3e0ac8cde878f0e4467743c596ca32bc3388cac878739ac0038e6c87833a9c0028ea8877f3ad44bf8eb6875b3dcc1668f74874b0eb41d28b751fb22c1c7eb43ad96de0eb41d28b751fae2c247ec43ad96ce3f5c2ad8fd8874b3f5c15b8fd8873b2de480083271ffd0e5681081372045065e8148009205506560c78d17032e0e440a98cf2831f06541ca8159031d0e561c88cf0827b365c09e8b6d0ffa3662123c24716d50e4667480a719d50e365b7897714ca194c4ca43818cae203a1bec89716d10de657a8ae286e71b64328864886e3050c053824686d73eec2868fbc86cb2dd45568c4d155d0d465b280db01da1d821a7c9d316e50d364478b688683087c5c140f9907603e441f433d96de156c017433b8136048a196ce1f1c4223445b4432b9e7e3d0416f8a2316e505ee1d6817a849f093c5b5432995be30fc57343278b6e0c745ba43258b4a2de2191cb650dee247c3af4321862e13c218fca8b151a048207fc80916cd03de07b80ff10790c765938b6886372d943b180d706331dbc09243098a0614140914307819e034408f430596e20b341bf4303934a26bc092430196e6276462689da81af2d943b180d70ebd0bfe4ea8b7285fb2aa45ba42fb95f62bd457f8b7505ee0d5217aca1f144a0492160caf312e62b7a15bc55715fa2dba141c1a7046d09d618b8b7084c30e7c160403f9c3e0984710403d92e2048201dc843182e210201cc03b16ce00f45b78039007e000c0938b6515f60a0c15b827516d10bce4b9899485df0de45b842ed9ba2379a173c9dd16e50446244811085cb0a545b642dd93420b72099cfeb02663fb2170cbd3052909ae06d826a850b2db415c828485bf3cfc20a8f4085bb1dcc54442db89122dd216cc39f0b4909d65b78a650d4a09d216bcf111e4d0b567bf81311f010b3e80582ce85a712642cf42d197e6169a09ac13520290b3e09a9012859b11d45b842cb8dba293a164c6dd0e690b1e4ba8994822316d42d440f1822203c2162c2c50ec909d634f8274858b305c3b342c385fa257c5ba42c18b6a168a15dc60b0c1a0aaa15bca65050609da15ac849109a) (ReplayFast.packedGroup 6 0x11c2e546358bc20c5c1ff8bfb081512fe25f8b84893b2ddc0ca8be7093918ce7ce8fae8c63064c0e2462f9b9621746e642f59e7e0bd47a0462d81b6034c26540e185ce038417f462b8442088c08f4629953211e2313cdcb10aa3732312cb771f560acc2c18fb31f86184a311ce8705863a22308ce8703023a22280c5010c21188670f88cb1c4118662bd85950afa3d7c2bf81cf0c310df66a48d4702a2055c091410382060df230fcf371e99022604484b28c3b3a1c17c8e888c37120406084828c33160c7c986130c2f3e8430acfb31f85184e2c783ad026a14dc0c982cf0389002658780088c2313fc5c1437b86920d0c1bd43f99bfa384a063cb6f0cb20fe42f280c718321ce2307c2fd020611fa14ccb6d04ca2f2c14c460988da3084229460196de2bcc2ffc95b018711f406184bc8bf719643b787388bf32d943b686b308e517de1128b6a8be72dcc4ad8b2505fd17c65b7865d160a11f22f7ca6f0cba17b635589030e6517ae3ed87f707322d9a2f4cb6d05460abc14c45cd91f2173218ecb29063a2dca2f3cb730d5216422f2c0c701861cd206fc47901be0df22edc76d0d4a1cda2e9c4e70bb22daa17cc18105f22dca2cdc2250b35173e47985cd8fae23b22e5cb6703ba2f040f145c58ca605720d7c1af023d170e05384688b8319540ae45bf96f2128e2518b768b7b029c23445bb8baa2dda2dcc35717c20d6a19ecb730d462c942c8402f805e0cf45848b668b232dcc4ad85908b6f1a9c3b687368b532dd423f849112ae1ebc09241158922045417e45a791e61f94476459b81aa166a127cb6b049a2ebc1274315862a1332088c11116f116965bc85d909ce08ac114811e8b472dbc022859c83fb07f410082348b43128424f811e8b3f07f410081228b3b2dbc17b855506a9166e15c82a5034e0a7a18ec31d0b762dd2237c6ef08dd165e2cb8a6108b62dca2cbca6716dd06060c0895d16dd16567a68f4f05be3ccc78a8f1e8b232dcc52d82fe8a832ddc28085cb094914d65bb85e1030a1392294cf9b1f6107367c78f6b0399149e7a28f568a4b3c6c79a45219e363cba28ecef31e11146e7648edc87873b2477143bf87860efa28cce251c75143e7128e4083cf079c707450b9bf2383a1f5cdf91c2906ee0dd8de6827b04f46e143c19b56370a0e5c13d1b7906a66d58dbc831b05bc29a8f4682df05bc2948f3082df05bc2938f1c82df05bc2928f0a82df05bc1f58ef482df05bc1e08ede82df05bc0c681a903963a3a0b7c16f1d950636284818d0a3a394a284c3f10a3638f21f8c2dd0a32389a16ec1e70a1e38420f3c1e70a1637ea0f3c1bb0a1237a20ddc1a50376374a0d2c13d034a36fa0b0c1290026079c0b0413d833604f46d6413194d604c416e40878252033c0468223010d0e9642a821507e104de482813714da2c2c5918b4e873b2cc443c43958c2614820a0c1410a81056e0a08d3702b60e946a7419b8282066c1ca8d38826704cc1ce43c5878a0e7229dc1330a75163e1e2853a8b133ee47e445879f6e3f222c2cfb91f8d160e7db8fc68b033e547d3457f9f2a3e922becf6303a515ee79e8f528af33cec7a945779e7a3d422b7cf3b1ea115ae7888f288acb3c4c79345639dd23bfa2afceeb1dfd15767758f008aaf070c76a41659c8e05922a9ce4902c9154670d8e308a9b3874719454b9bde38122a3cdf11c0d002e0058dde8a87002c6ee45419a6e066a0a0c5410282343a2a0cd0b1a45065e80c8196838b405c0cb41b5a03240720c9d0172039052e0a58dc68317052c6e2400b8296002c6e4414d831636ba0a5c541032607140da814d029635da2a0c18b1b6514fe0c58db0832f406c0cb4135a01a04d21cecffd073914ee7fd839c87f73fe41fd45379fee0fea099cfd502650f167e98132875b3f3c1e243919f9a0e420e9cf7103a5073e7b781ce85ab3db416a83ad1ef10b5616a8f848a6b3cb4294cf190a4f3c1c292cef107d73b6c1e0c16f1d8d070e74b81c2837f3a540df41ab9d2206aa1dfce8d035105be0e583bf07823a2c0b78e9c87830f0475543bf877e3ae20b2ce5b02c9067672c819c832339540c843c39ca206320e5c51d03960f0c72783eb1cc10f0e1e18e6e8a3b38e428dce230a333834287cdf70a173794284cdcf037736ec0d2c13d1b51066e6a6815a827b0e9409e81bb034a35bc6a5819a827b04f46cd43a59a6a0e566858d1e82b3327c0ac41d5993a05620cbc1d5032e0e548134197832e40ba0eac1d5074a0e5481243a5832e40b2099c1331fd20e947ef413382663fca1e2c3c51fce0e947ee43c582663fc21c8c3911fca0e947ed439182663fba0e9c1d3075a3df20e9c2d51f11073e0e783ad1ef5073e16a8f86839b07341d68f76839b0b547c141c3838607340b78ea4839b0f0475941c3877e3b020dfc1bf038605bc75141c387823ac20dfc3bf1d7d06ae0d581bf02de3a820dfc3c11d5d06ae1df8ebc835306a40d5816f1d3d06ae1e08eac83530efc75d416582ca06a41f58e6883530f0c73b419d83a606741f58e66833b0f0c73a4191839e06441f58e6483230f0c739418d839a06341f58e62831b0f0c738418b8316070c0a68d730355062e09e8d9e82b7056c0df81a9033a35c20adc13d1b3905660c8839102b206340ad818b0789140e3db8b6883e32de42ea81f087cb2de42ec81f08657))) (q (ReplayFast.packedGroup 6 0x277a3b2c49916ed1d8e7af81ce8ec3018c01b475f8b42191a3aec0e7023d1d6e5b386510ca91b1633786c48d8f19bc36347598d2a0d723abcb790c160c923aacb2308f5118e11284628ea7141430587128ea3125424b811e8e371c6c5ba44b381ca12ca0efca5f03bd1d3e18f83288afb15f42bf474d87260e5c5c1474b834a06ec17682051b711d1e1cf8f148e833d2439fc6cf1eb60b5239acab71f791cbe39b8c110e71056e425815a8e57043409247298d5a2d9234ecf971f3a3ed42c4858f026a1a1c16785370d3a0eb2391c7271492297c3914689963e11ea294c2b316ed0e5e77683971ddd136618f895309b10e4e7778eed07262dc21cbc39716e1149e29381cc81bb3e7c7da80dd0b123e5c2c78529026a3f143444727937a0e7c5b947259dde0e2c4c08b6e8d130eb4344419992f60662391c39f16e5140e281803d92ee00f2306cb7908ea2fd427545058c1a2d245b6431d863a2da224ecb770a0a05fc24e47218e1e04844bd8a468ddb1bb468481391a611c760d681b1023d1c6e3d88af505f901d603a81228e33384c714469b96ce197434d4715875a185e3668616897b1bb425e471394a230a452342ff85fe2dca388c03f04d22e0a387c9bf13820482386c3a90e170ba419886468e130a6c5d9826483432dc40d08be505dd0b161628b648e0f047c18380368e0b1f64328815c8e07144c5c1470194be29221b9c7d906e5098e1318b6c86af387c35e8e2084372dbc1ac8bdf06ad085e10b821b170505c60b887b316cd141e2838b7688ab11545c146ff8b2e293237ecf4d1f863d7c7d981cf0df71b347d046f5830a1272379c6a702491bc628a8b7685f310145f2840283030be40c08b6e8ddf23d435587328dd715d400181228dc3000c20f81228db3060c27246d7943e0492281c6e9097b29945244145842e086c0a2417182e2140c5ba4117897a030c08b8124844f089c5b5444996f208940fa421d873603542338448842b372c6e68215043a048a18cc76d0631019e0ed806703b91b565328a4a80ef01dc091465596ce1ec457a84808b9f247c2e746198dbe1cda131c6f704c5184e097812488bb2dcc32a84ce83ab07547da85890d3a184a22dc6db08b90fde0ea845b07ee1862312c1d50c491b4e0ea8612878b07541e2457d88b615f20e6c3f708b607321c8c1d507210b5622d82d48a7f058c29f43bf8c220efa0d5c61103550fc60b1815907e239020dfc611037d155e30885568317058c0c5414d82c6053209ec15902c604f20a5c1630295079e0b1815903cd0b760b1815905b905be0ac861102c605ba0e5c15902c6072a284c16302b21422368c15902c60fc471d41bb82c605640dd41a582c605640d2419b82c605640cd413982c6056409c454b8016152a2a3c00b0a8d163e0ea858e82670754099453b83aa14ea1d6c1d5075916061fb85808aff0fdc2bf41cf88b6073a0e9c45b1eca074a367c3f71f211b361fb8f9285871b843728120830306041618b728d97061425d41bd91ea1ada0dcc1b9037a047a1f1c3e316d91b260c3824c8d8f1b643fa815c8d8b1b643fa85c48d87071c0e4811e8d832d9c2aa81db009a014c13b46bf87ce37cc6fe448d96ca0294336831a87032d9c1c086571096123235ec8cf1196049235dc2cd14fe2dc418b83fe890b1a542428b828d6f247c3f888ec8d6b133c62484ca891b30cc07f42ff94be0bfa20cc41908422e0a024cb6f071201241ad433f891a2dda19cc339067e047a358cb6d035a0e62356cd490eea351a354cb731e2e0b7c0a046a185720a6a34ecfc51f563eba34dc90309011a667dd85751f791a5e0ac8163034a10541764695870a0e1c5c1469383b20c341bf46919db22dc477d8efd0d1f0e2c7708ec31d991a3677b8ef907163b0c28d40dd83aa3ed406e85890a760eb4345c1350d1314dc16786868d0b145c5bb4623859a0dd22a1caf315cd002e0b185430c4636e430e86850015188e0c5800a8c3b08146d243f79f1616fc7c641639ad60fdc6b58d6d0c3a058c5b4461d82e22d9a1fbcb750a0635b20eac3f716e1056630e81590cbe075230ecb670c3a056433081d48c3b2dbc0ea805302b118463088b730c3a188c5b7445b9ed2116c7b34687a03e065a342c14d029506ce0d986838ace14e22e0c6f50cde1702340c4151b4d19fe5bb83170ace139233ec1b1008119ee512834e8073015c01c8036831f063c5bb411196f217540884575957e2af409245698aea15a457046798242055433a4677859a29fc20446758dea19bc0ae411996ea2dbc4ab84bd023211da224c449087d19ce18b8467081119ae37886f5024100265a080088083010401b46698f4a12022d4cb7516de04942d48957023212f2332c76f0cb217ec60c87348cc71dc43b98b848cb72dcc0c082ff8d560bfa32acc1b05cd193e481865d04ed1936583864c84db2d9c58287b104d9193615b8b748c9306c45b3464786261332322caf316dd116e3228a7508b62dba322ca7316e503ee0228036812b03ec41e4089812a02222d5c5ad0b55190e3bc8777170918667928f370c310e3e1c7812288c7175c2d5415b908e049206ecfc31f8a0acc7d48fae81a70374069846282833c7c7998f488273050409c815a8c83023c2cf463f9dee18f67668ee08c773eec55f8fbc840b372c1028dcc8c733cfc2128f408c6f) (q (ReplayFast.packedGroup 6 0x1422368c43d0ffa1b420ddc43d0ffa06ea0d2c43d034904e621e813885db1ff4176454b8ffa152a005c7fd001637bc70341358bc604d2167c5e3059d208e3c98f0c903b1ff46f648178ffa37aa40ac7931e1d17ce53785f282032da43558b2508ba0402407c31d08f1201608981008eb315fc3ac468b94be2d0c3748a488ae72d0c37488ec8977178c29d868a86e31bc4096857480d30a34148827f050e03445b8880f00d22052127c007170501a64bf831716ca2de40f885d50256139c4ba877707460e7c5b78b73102e01a4127858107ae2d0c1d1831703b21c34121424f89ca15cc2b8891f0fe220ec5b58371100901a625d8069049d205e0c28b6a902b2d0c40780d5050e0a4437c8b790baa1c8c273481395ea1f9456f480f81a2033c2d08b78901b1bc4253480b80be11c2287c50f032120265b3804d02d9201e3e28b68900b11bc5b44471859a29fc200416d96ce05b42aa81da80db25d4036417988e21112036ca5b09e61c9c273406b80da01ac0f1416982f205a425d480396de15541a945e396ee401c2f190088a8f1ff46f6854687cf38641f3473b8e6e304c39d4103821e040a270c25f16d5040623c810109c120065b989b114be132a3fecde10406378a35fce0b1c2e1afa3fdcb790b6a0e9c23a47f396f20ebc2ec87c882bb114c38b815c8f932de43e484e68cbf012c1c4821a87431bec7d941b796f2176427d41af836e06ba043c519077d014e32f805316cd01be05083a1010d0196032806f049d1f9e2038baf08111f8e21e841516ce1ca43a547e19c3e096c71047df84be37cc7108dfd0e31002654080088f871ba43e147dd887a2d9469886ad0349066e0cd843d887a2d92113cdff1c261eb2101c22704062db216cc5d905b11f6652d87d5829213ca3e9c6cf1dc91f465b98a6f0d560d3a3e7c97312f204823e6c11f07ff02841ff47cb96ea2bcc23f47c998020c923e3c3c908111f16435886d0241133e5b9834f18ae133a0cdc19b02721ab469947c391f211422e0c9770b810e6e3ae846707351f065728c5315c51b665bb85a1062e1b622bfc4430afd184e20f8a1f0c2510ee5b688f508750b860c88e291c7d0b5652f86ab13bd059e0c28166833b1b3416a81630c2205640c68f5c83231b340c841658d9a12ac70c81651c5a155c7218563033a0b5c367856f1dca15f477d85831e1e0b8436943bf8d9a0efa326c6cd0339154e36685528c831b340b246138c26048a15bc64d056e2dba1f6c7f1123e20fa132cb6d057209921f4c3ed07d20bc432047bf96ee0c5c1ed806509c9134e2d984d28f7b07bc11f43a3874626f45b94075859a19dc02c80748c2f0454087812489fb061c27e4033806200cc1ff4059881201641ff439b888e0e6c21f45659d9a3b9c3dd855d1e1e1594791856f1e6e15f47a685830ec6185c36947bb9dce1a423dcc6db11ea23b2343cf1f1e7215ec2be85830b1e04d434382cf0a6e0eb47e18fb30df61d8c7a685950f6f0fcc79546f18de21a1409145c58cde171235ec6bd16d11ed66e588611b991ece3108b688f5b38ac6f9850a8f473e5c7ce46eb8d0a1baa395c61b0e56120a1c7ceed1dde04fc1c7417182e22da2105c20b16e51e860ad87b102bd1bae37886ea8de70194252420b8de6082a22ecb73140a11720e0cb6d03820a123cfc017002207ba3cec567067d0c0e77683031ddd08e611c8b768f371df42918ae4847315c411c479983b22dba15bc2b70ab62dd457a8b668a9b153460885b68f2f2de43068b69063a16d417f46cd9c9a1da4725414b8d9a052c3ca8dc08297052c6ec47959b9637345e88db88f273c1478183a3137a2dca283cfbb0a0e3ef22e2c6e50b8905ce37181728ef71dec3c081248f23314c526423996ee175c11c44d596ea13546258490840721bc5b441ff840607fc5c1478f8026003c5bb85a10bae06140ca478d95ce30ec56e478b96ee063c2b8831717fe129a170cf231f863cdc7d98f4d0ec61bea102cda707822d9c6ea8dd7040a36e40d4426796da0b84133470182921c023c4c39f0e4e1c045b946719e923d2c1f98f2b0a4119a65b388470f5a120a2c0c67116c911764ac845c8aff112c5c1454d8d4e1db439c44a396ee1754251818e8957153470b8e0a892725f456f411d85fa047424941e196ca34c421e8138808301045b38127006e04840278668805b2dd425581e103b600b418441d383a616020d5c1d30afd06460c881aa8317062c6ec46cd8296376a2c0c6cd0b011e1e3668fa283870b547a28f5c837f06fc30881c31dad1dfe0df8ed28d9f06fc76842d585aa1b3a0e7cf61039d1d76072875c8efb15cc5bb46df8dbe2d922b9c57316e11da64858b688df31be45b2475f802a1d7a26cc09909b106f636d81bc83db2dac2f0809b03da017c201470d88ce0b343bc8b648e1329bc3b4445b96da247c22d45c18fb21702246c0a309191a8e5bb8b71062e15cc272464991ea2db448589030c92099a2f5c7f10bd5166e305859a8ba72de443785d288df21b4351846e82c300340b046c592f21b12381c49f0e190dce33783728d6b3eec7de836b0e0519f63848b6c87631ad45b942e381a219f2111c22301ca0ec417145b98b722dba193c505064e0c921e0c53f07811de652f86dd14991dde4be897b02411dae4ad8af308f901ee03d8b828ed31aac3b3c95b164a) (ReplayFast.packedGroup 6 0x59c2aa888f03dd12a62548b748963025c44644a989622f0425446718c7e208c78f85951e661d8c37d88251f3a1cfc7a486710c721f8c4658215083d18c65bc83af0f91178e097838e8b13025418c447f9b4e22dc5b3441f91a60efa1fdcbf908110e46002877a8677172c0f1817105f90b3e38e82e48283012c40141339c3e388412d847e80bf297c279897f0bb22dc438686ab1eaa3cac28587ad1c7e064431f88231e4a3cdc2bd85950afa1d8c37d8fb30b123f0c1d68133026a18c416783fb07223efc7d78f9d0e7e178c46583bf0a32387c710862100be096c37087470281017e5b78e1f1c42236402f825b06ba048c19d83cb083d0f660c8862f1c7d0d8668e8da716ce2d9469886ad03190b565b78b6706b21c341b0805907fe0764463806684572dbc2aa8b790dd2297c16a842f0f9102e605c87c480c32de41d787f30b4a08ac030436996f2089430587c882db2d9c1528b6f009a15542ec897f07b21c341b0836907fe0b8c3a888c702da22a2463c1ad0362231c38e48db808a0d62317ce0b1c521eb4317835684bf387c710835704be096c1f748d99c3e388412f825b03b1107e20f84ca8e671e1c7d9444d88ce0ccc226442f96de10e4217852706aa014c39948d585420a7a469c8830a31234611282d8887b34746d382ed0879232e7628b6f16e23b641c5851c91532dbc026897f07b22dc41b488a90e0e231e0f783108c5f18bc17648c586320b1205bc0b70e6502fe05f873291872db4183839891832db406a8398917f3b8444948b58b7e22d245eca5b12ea292245dcf3f1e8222e620d8423170522de27c818c916b12242a18b7491673d3478f87631e66074c3a0819c9163390c32648af8d2a090a378cfbb0de23ef2309c4250c25149e5b7804d0a4d22b66ea881686bf0d7c1aa48ab95c2316c56e48a981a2223a453c31f02aa2b92452c3390629228e0d681668f9b05ec3e6469d847622520e6cf971e563cdc2bd857d16ea3c7c2ca8f330ec63e5c0e686fb1f763ef431d869d0a2e22863708740913f1094200489d8ec63d2437d873f0d39226e073888e91330e946e643ff876a0ffa44bc41b07e922560f7875f023d224e77b882286bf0d7c1a9489183520bb202fc05500be0be2447cb6f066e00da23ec6cf03220752027c04f009a11f222acb6f0d2a1152446c6e30e01115622a835c842f3cfc7a087fd0846106c10b488b87060cba444cae318822b9a37ecf230b063cdc37e48879a3a1f72442c2ed1bfd220e176850a90ff0adc570487b9e7e3d0431c861290f30e441fd82ce90eb3b3c770406580ca01da309ca250c251a9e3538a25060121ce79988719dee208c78f486f8d1a208a316cb650eda18b423647cb92b61f2a434cb7106160e0c1214867844e219a085cdcb1b9a0854096810a90a338fc428486790ca18fa37ec6fd0da512ee37d8ff5097510167958f2510b10cee204840506160cea432ce3f0321218e09181d9065d21861768dff1c2501de204805900ed217e5b7804b07120d6242dc8151e4a15ac42ccf370af616542be88578ec6160c37d84bb9f663f0c1d684ba899b0adc3e0435d86ba2dba188c311099921565b783330afe1a541ad475996de0ccc3ac485380b20762428c191109f18fc411435d86ba2e741ad45098a120efa424c5830df6185630a86d290873eec1b88fbc907b1ec424845e39e423ccc33885e31e9111361d7844d01aa10fa41dc97d0f8920d652d897514a511be35c846e87c7247c1f18c4508a120ce5ba883192b62bcc59282fc905f0e2c761451d8a361472416c90508f5149e5b7844d06a9138670f84e11c4105660ac816f1e560fcc29344f58cae1dbc27a482b8e921e263a2883e8cd32d9c3ed8af50cd107d61d781f48a63231c5c2452f96da1f1421d452b875e1e2207fcb671096195c07f42d584060894268411b96ea2c944ac811b05a9148e5b885310a5a14ac29785230d062dda414c6dd16c91e8e6dc87a2817f02fc39b4153964a054a31fced916e22dbc762838b0c7d209e52f87328f47072c3d145f38d5617ca23fc4e10245046e08d847e8ffb18e409187e39e7e107c7a047a385da1a040c6468d9db22dc47678ee10d191e4e2fc81248dc33cfc7a086390dc20bd222ec45d041519ee353867a8217215442e812481ef0c64246866d018b308423640c18eee29fc52940bd9c3e38a205dc0bd0e7202ec060883e817b02f4062883e812b03dc1a6810b012917262bf842309950ac61588b6c85370a6c5b645ab8b9216aa14dc2a1055e0a6a3a5cf3f08363d02366c6e70ca61cca343c9f310010ac615082b1053518964a982fe806f2dbc022803706d20d622f1c2df1e2914de29b82ce80f7159462985e280f30d541ac807900f5178e52f89b10bc516b65bc85ad0b9213aa308c5ad0b622e0a2f1c6dd14fe293a2b2c9b114fe1de221ec7fd0fc507563c985e30ac907362f18686833b178c3c381d50c4a1e8a0c6c7fd087a1d2a06ec5e301b9058e3c987fd087a06720acc793087a1ff436681cd0c2205640b1818d1ead05963c985e302c91a762f1869c904b178c0ea46978ffa10f434b43f78bc60fda369c5e30da514763c9851c87e310f43fe83f08ad71e4c2b542d78f260b5a09ec43d0279079e21e87fd03cd0b7621e87fd05b905be3c987fd087a1b340b741cb887a072a284c43d0ffa)))) (q (q (ReplayFast.packedGroup 6 0x81440b425b8fe200b212acef9104508ae0b2802d16861df44ba87f1115507363be85bf09122dd45798975111105960168b4316f22d9c0b28b7516d22ddc0168159075e175435588f5039a08ac5b542518db60f8a0e6c7f1005906de305844c82cb05645bb802d16d22dc42ea877d062e119c1fd8b650fe206f441d88aa82b300b45b4868b12fa25ec3e28b43037a2d92042cb67054a06b440440839d9a22fa016c02d16f101e619c80fa80eb0c5c429402d96ee2da40168b6b00ea0f641d785d50912020c5ba407596ce2db4016860b16d6089403c8b770baa2da40fb86ab00ea2dc2041c03f0ce62dc203acb6d075e182c2318b6f044a175418b85610ada119c339833300b20ffc0408315118e0a6c03a857f02d207641ae407996d62db4112802d0c162d9c5bb84a1093e1d7414c82af010a2da42448b75164a2dbc1d785d50d562dc403ac75d0ac2119c33983330736297c2e4843e807f17cc5fc8708805b2d9401f8ff516ce2da45bb8b6d16d62dc42b880751b7215b42b083171db225d452d82251eaa3eac2ea8e371b4e05340a5881d1be6380479585471f961aac36e8405149e2dd47cc82cd056612240db87c90b5a0ffc0fb860d0f2e3c541d983b1022616c438e81670536230c1fa874d03c20cbc332874b0836081425784b506ae100440b809b1bfa00b40b287691d86263413b407592ea296c28284f316c9017e38e8167118500fe5b28b7101062db45b5822516ee17545b48b6700ea00fc6298b7716e215b418b808316de2db45b582250baa2da45b386ab14be1b7452782cd07fe017c18b85d507fe15b42b08b6f16da089422f81cd0c1a139c0ac83b306021c74461829b07321e3c07580f300fe225c242405f80be3e5c24485550f9216b430683b3096e16c438e878f00f1017e76c8da7029a052c2a3881d1be638042558e370c823b142ab8b6f16e20e2c2b18b770baa2dac5b486ab14be0c5c2b88db9007e314c36e8a4f059a188440b8dfd07ce390c32686cf1dca3bec40a856b1fea2c940418b6d1eaa3eac7958b671f9634740cd81a904a238dc7e584d71f760fdc1b0805e84a3056478a81131e4634c479b847f0af60fac2be8e0b04b501d65ba8489093a07dc03a8b6f0aaa12242b68b6d044a17543e485ad0c1a0ed41d985b10e3a059c03c40758d56297c5b7855509120c5c11285d50e1a1de427983ff12fe231c42f81670d3a01141ac807503b20e7c04d889f099501e614d87510c2208ec0128078839b2db424f84a10e3a230a02fc8231c16219a01fcb7716e20c5c5b78b6d16d608942ea8b6916ce1aac52f870d0ef213cc1ff897f007e122424e8555118e217c0b38895008a0d6403a81d9073e026c44f8300807f3b646d3814d0296151c40e8df31c0212ac71b86411d8a155c5b78b710716158c5bb85d516d62da452f83170ae236e43868621102e13cc35f8e430c9a1b3c7728efb102a15ac6fe8e0b1c2625fc1ff8b250ada15840418b6d044a3eac7958b671f963e5c01f8ed91b4e05340a58547103a38042558e370c823b142ab8b6f16e20e2c2b1856b1c16297c279897f062e175438683ff0ae236e45b6822516ce135c24f84a10b423eec38e81e11a62230c0d4843d00be0e2402b8242807f231c14d81e1039a06a422f84550ce200fc71f81910a31073676c8da7029a052c2a3881d1be638042558e370c823b142ab8b6f16e20e2c2b18b77062e188440b86bf1c8619343678ee51df620542b58e0b0ef22db47d58fcb06c2089c71f81910c7e208c0e6416d85da00143ef821482b30e7c27883d50fcd037605386ba81072d945bb8b71062e2dac2ea85050e1a0ffc52f8b6d0bea020c5b7822516ce13cc4bf825114be1414279897f0ef21ab46d3814d16ee2dc42b88db9062e2dac2ea870d07fe2dbc1c5814b0a8e20746f98e01095638dc3208ec50aae3b642b1856116d21aac5b685f5010608947aa8fab1e562d9c7e58b250c42205c6fe83e71c8619343678ee51df620542b58e0b1c2619c471f81910c7e208c7928f370af616543b181d31fea0734244816d036e12742aa88c71a3a3c54089885f02ce3c7c3fe869d1e6600dc0228f491a62009c1ac873f10d223643c3815901b909465ba8489093a155446381670d3a00dc022827d04de0b541ac858d070a076425485010136138c12a825082b3042c0ac467196e22d9c71487ad04d200fc22a8360839b3fd47cb8f550baa3c940e683f71e2a1d1c7dd867709ae0f542784621840a0782202c31714b617542f9870916ca0e7c5fc86dd0cee293a1fbcf2b080a14141fb46118a0a07c228ccff51eaa38dc7e584e7073e3c547918f370af615f433843fb94be1aac592895305fe277c1cf83fa87b32db430583af08910cbe6d3814d0296151c40e8e01095619040f08205102e37f41f38e430c9a06fc78a8b6514b625d4279850509d607dc7fa8d311eaa3cac5b38fcb1a3a0d8435586ad0dba17cc1f583b102263b642fd8a4f16ea3e641ab82cd0b5a16c43088e290e9a1d2c20d8e3f0ac610040c882d701361dfc2b78ee50afa3bec40a8f231e6e3d343b186fb104a3e7439f8f491e663c7c411868d1dee0efc77085191d9a0b7476182150d2a0cba12dc3d904b5117e5b7804d08be15641af425b8c7e208c78f8f330b2a1d8c37d8671104a387c71086211f3a096c450475196de) (q (ReplayFast.packedGroup 6 0x85610a841516cd06ce2a481b289b31f3c26c8120847f175c11f46a194de197439845cd923e1732346c0a10c8d1a2e16b856e88e72c0c2394679936219e21e7c3cf01c11a266a487831a8d17fe2ff8b6e8bbf1cac24841798bbe05e227ec5e1062e13f2177c05d05dd14362868b828cff1cfc4398f48887b3b343dd8ee70b8a157479b856b0af610f231ac2d70f763b8431a447d8aae11f233cca7f0dee109a338c86b0eed199e5bb85d50f7d197e39a8fba8cb32ddc2ea867e8c9b021c46543cf96de315c4dd8149007a0f3a2e8c5d102f1191e5b585d7030e091a320cb6b0bae1b2231fcdfd0e32219231bc3c1082a22b231ac893012518be3d382fc8c4317643de455396ee17542a941a180ba0e240d0443f88ce10fa308c50516f1134647a86e909a117ae714858c8bc7229408f40d58dca03522b9cc550fa1150e77d856a8a5f0adc17e452d96f212242ea823e816f315c05b81488a4f19bc0a4425d804e0972127cf410846093a291cb6f066e236a049cf970b8a3cdc2bc857d012513a617a8f4889c72dc476c838b117d0d0e1a18610832f3b844384135826a065a266c8f50ae512ce10184e688ff08a40b343ff96ce1ff410b863685cf382c0c8416b82d627bc20440e181c2045c17340f7814603da142cb6d0eba0a1201bc523006d0b3e3bf8ee4839f3d2c0e742778bc60c0a104c007170907163d482fc83270c74306416d832607120a9c5d907fd00de0a98b43006d02f60b680bc821f35243bd8d4681ab29bc32986ee806f00dc579877d16ee00b402d8b6716da2dac23f810f01aa0a944ba82ce821f2d9c5b5805b005a2ddc0a9803708fe2d945b682250bae2bcc3be8b6909521c241d3810f074e2c945378ad3041216d41fb8a450f5e12ca104c2250bae1d5a087c10f0ed20b3c07380e50b42139a087c6ab164a29bc4ad82770cb208243d7834d021e0da423b42cf859e099a259c66504110b3e5b682250fee06b457182cf0b7e083a23fc07b16c911d6602847488b723d422d43bb827206a21dccefb0b8900de0a98b43006e2db41128b6a806f00dc5b842cf96da0ee41dd875d059d0f661d784548107020c78f403796ee0f640a9805b168600dc5b583af041d10be5b681a70d410f66016807b16c90b0e7728efb0ad615bc1ec415396ee016c217815316da11fc5b4415396d21aac47a81530efa11fc3f883fd11562a2c4bc82c30a5d11fe3be847f09520e9c4ba88b5096608945b544b3841e2daa23fc8bd12ea1b8c373831f0a8510be0168b65085e11fc5b4415396d221ac0a9447f923e1fc423787b910d6030222ec7c50f7110be217845d16e110be5b6842f16ee016c5b58225075e083a22ecb6d006e08945b544558baa139a217c02d00f62d921eccee10b8a224c79b88b280b714b402d439d9d860c02124c5c910b1062679c8f4c80b72da40c4824900b508666e582191b990c061e182551db2146a124c5050fe2182c1288b648313062402d85050dd222f20b6ce0b16d618bc0b687ac831306243058b6700b62da4355877d0a0a297c3f888f50dd210bc43f86e912fa25ec297420b815a027c1054189805a14142b28b64823722646e541018e3a08da07dcfbb0dd63ef2049cf1f08a9016e0168b6d0c1614142b28b64806f2da45b3877d16ee16fc3108b6f06662db430584a1093e1d742668b65005a29fc5bb848916ea2c945b38b6d0c42182c250849f0eba0a6415f8b6f0666135c27484ed0b7e15845f3856d0efa297c35586dd16d60abc246805b0ae229fc36e8b6716da182c250849f0eba0a6415f8b6f0ada1584274848d16d60abc3558a5f066612245ba85bf0fee1fb43fa82e50ed20a9c13b873700a6062442a8667073a024c3558b75164a1df45b780fb006e160415b809502360c6a049c5a1041a04a419284e30b5e040202dc7c10ab611fc42f83d90b420c9431a830108ba282c09788630126092402d84b2899b149c2f584cc8c6b16cc2d787588c432d9403d802c8c2b15945b246118772191a1f4cb7308b20fa22a9c013001e1b62258c08b096106fe2a981be8be719040df45578aa6155a0dac6410aad04d609a81b4832704d40c9456b902a15aa2e4c8151e49171640a8f228317062c40e414b829620722c6ce450c9915fe6eb881687370ccc1cd45478eee19e2128c25116d90f8e1f18b6c8a63197c5b742d985b22de228cc7ef0b89136604884d88a0300443af44e3840621da254c5f316e500264978008890b0adc3cd447f8362226a1eccb6516de2db41dd83b9086e10ac38e826706be1da41ec43bf87960d720e6c1cd077d11f67218e3f0c9a11f21c8cd491a8e0e441be415382a62da2239ca710d11117e36883be88ab3d34799889c889b3b9477d443d8afa3d3442b441b848e015412644059c52143a1fdce0b044d03de5b280a501ed0fc640a86fc83230fc40c843f796ea2bcc4ad82fc87bf29fc0b243d980a609da1d8c6e30dce048219cc5b50c190cbe53f8834818b2d9418c80c506350c5670f8e21065a14c2131c5830c2908ae17683ea839b37cc36840c194be1b7406041658f22293a0acc6b9058900b65bc8b7702b200b40b283af039a2da411585d30c1614145b287f1188a098a115cb650455093e3a5824f0655096e053847284572ddc01681590456096c5b583af16ea17541b48b4307bd0b562338634840b) (ReplayFast.packedGroup 6 0x2d94356813d0ef6380c25586bf0aae158c7058b6b16ce369c1b082270a1616343678ee51df615ac12484e31d9a143c5b4819106ae36e40028571030e167c10387ac84b73eec34c84dd0eda096a2cec3190b39215e09d8a5f12fa05240b2425b96d61764123825a90ab0e8c1cf8854907b2dd416c8b69063a20f242ac77916e50a4e57a829290a708d4178888a8d5f1abc16247a392fe0cd4455445585220a1c5bb83d916ca2ddc5a1845506022dca22ac779074611545bc46a985a62de231bc0a71189064e143829103262da403485d50c6e0e8c273430196f2175416842e986021aa20bdc0e501ce1d74174817a8d2723e45b487c50f621a7c23c420180ba08040fd459d91ea16720aec15d16ed152615b85490f8105763498b6b02ba0a441438b6510a610dc3d1485380f610f45b9469396ca2d0c0de8b68890312045b3443d96f2175c16841d59e2e0752177cb7103b215c4177869287070e0c21e483b961a2bac3e0481d96e23b641c78562889b2dc476c838f089905765b486f9103a237c46b88dd10d621b45bc8b770942127c3ae815c906b292c62c8a48904b1ec4408434f94ca0d3a0aecb6514fe1c843bb866f02ba292a411c2b706a920765a181bd16c90b9e6f982e6902b1ea438746098c122d923a1c5a10062191a113c2271c1506660cc8b7709122de2038c0710052047a1f7c7e107de0d5a11eca6f04791676352873a86730ce45bc42338b6a08ca25ec975097906660cc8b7305220a1c5bc85b50c1913de5b78459009a1672240c65d090106665b2829103320a1c1ec8b7683332dac40a82911686297c14386f9076e1de4279897d12f606645a1828705220edc3bc8a5f0df21d242148b6883332da447a87090f8a23b43a184f7033106460c68df30a16066c1bc83fb16d2143c0c884e106ae001410a48178ca61daa40ac06916ed186635586188f2312643c848099b9a372c70f8e2109c2233c1d2468d8d1a2daa0fec1fd03b9201604387df89c21f7a21ec2f106b50d465b98f1705be10f21a7c03d1495034e1a880d3069d0c465bb856709320f6a175c2eb062108ce2ea823285a7175416946a18bde240c3558c250d4109b65b3865d04d91f7e1ab8b6b00061f8409141e1829614fc0f047cd8fb608122e6c0d1008617322e8c5fd0ba11e8e101820e881f0c3c20784028bbf2d9c5ba87b115ea1cac1e385de8f2315243c84629952e18a23c8c3350d051d7e337815c8e572dd43d88af502291bfe5bc85b5091208fa372cb770bae122424e46938d26048a369cb6d0e3a0e62223c4470dfd1b2e79c857b0afa160c3c886d28d371cfc16f8f4888eb2de423a832481e703cc68e46978bc21f3231bcb730dd2297c47a86ab0fbe10a2310c05316dd18565bb83170a69178e0cd87a2831b1a5c0c68b66829f0c5c0a7410f815e02b40878b648ba72d9436e8a7f05890b963b488f505c9062e0c58dcb029605346d38da5179e37321e7c3cf16e505ee0bd85e2832306ec0c840c1936203020ddc1bb0dc91736008872a8b4b06ec3af45918c422de2197c9b1065d13f604e869a89a312245bb44738ae213f2237c6db0b99116e2688b6c889f116c5b641a183422dc21ecc3d916f1082e057820a88731d7430a4229894208a436542d196f20b44273422f889e2db2000c331000102261da822f019e022221ac90d08e50d0e24f8342886326d423743798c6e08121a3cb6d044a0a6a111c01d003208520a7c5e1080101863ed8378802b00541a38b70802b00545b7833316e100560308b6d002a10e421a8b7908922ddc2d0834916e1018621c843516861fc4402844916d2174c268401580c22d0c21a8015087200342d2406180c209d45bb406196da088c0a78015001a18ac0508431087210d45bc80610b4a17645ba8a3d064e102c3ab83d30b2120165a18439086a01c45b883490b4b25fc2d280610fdf051c5ba402b86fe00ac1ba47df817e20123e8c7d116e11f562c085c28fa301d418b837e8f971df457247a38f461bca3e3c90d08f504c65068a7b02611efe5bb84a5178e126a3dec88110fa1cea34dcb67078e2bec34d446596ca0c6409286b308c919565b389030ca91a6e3d2869a861b0c345bb444f88a2311422747ad823e06e403181fa80030c4c000436996f20ebc1b447a7866a2dc2186c30d04711e6e79c857b0afa160c2c781350a6e0eb43c8cfc31f661bec3b1878785be3d3231ac00b1c16380c11384ab0d7e163443285570d9e3b342b186348f072bcc194477b915a105410246f39b722d9c6d284151121139637984e48deb2ddc2eb86f482832dbc1c481408ec32994332475f8dca21923accf4b0e7d0fa6207830b0ced094e5c28abb07b507f60fe83e882070e3c129874c81bf037c0818124847f08fc5bc437797d60dda163cb6f12b62dbc57982c68ea32de42ea85a109e118be5ba897d0eee0c7c317474796da0c1c14c822f0e311cde3bb87d485072db415282828e6b047c11d872a8e6316fc3c68c3f0da20b6c5bb472b83721d8236ac9750da91c665b682a502011c263558a5f0e6d0f7e36e83de877b0ef43e346fd862e0162375c7cb16e91b960cd853f1b8222b41fd46d98cba2c1440846d195ea2b7a191c0a70645011e5b38201008e0cea104ca1b1172288c104424f849e3cfa22fce0b08bd1b262df848907ed0cf65b989bb0679))) (q (ReplayFast.packedGroup 6 0xc1a077cb7515ea240c5b285db02b6209432b85750915036e32b85e51096130a066c3730e9d00be5bc802f0b1600fc0328b6b16ee17540f0800b1be638042558e371d8a06d45b6860b0e4e1bb47aa86071f9617f42fa8bd704fa14141458b690dbe3fd45b28d310d5a03345b8818308663c5c2f181191a3a25fc4be80ef019103365bc802f0b1600fc03282df16ee17547958ec516da182c39386ed1eaa181c7e58bd704fa14145b486df03c23fd471b80cd1a3a03bc06d897f12fa05140648f1681b72d9416f8f551f962ddc08c8f17028903365b286ad1a620b7c795800b1be638042558ec5036a14fc7d58b77027a1dec35f83fb116221943678ecd0f763b9c2ae856b019a0f540ce897f01b506767958f971eaa0f741f0835d16e2213c18b8389049207b437840cd96ca1ab46988f551e2e03320c1ce0b16d60b7c7958ec50a7e2ddc71b8b6d16e23b64385831707160e8c219856303da36e42f182d71b8234743bd83071bfa1afc0b486151c2622c42b086cf0e2211347148851012505165b5853f16e23b641c584330c6a36e46e0877a82330f5409d82750ced036e5b8813b062e19da017c03f00ca04645b58b7716f2175479581e1001637cc70084ab1c6e3b140da8b6d0c161c9c7cb8b750dda14fc7aa86071f9617f42fa8bd704fa09bc282828b16d21b7c7d58ff509da1d442df80db0e86033c01882071b72103c5b284ef09ba05fc6e086ad0d76100c7dd81230ef604fc0a2804b0d7e0fec45888650d9e0d4459289cd02760f441e5871b12fe00bc19d411996ee2de42ea8f2b03c2002c6f98e01095638dc76281b51f2e2dd45b6860b0dda14fc7aa86071f962f5c13e85050dbe3eac7fa81270052009c01280d116ca34c468e86ad027a1dec35f88b10d9e04647628b650d5a347469882df1e563d547e5850516d2162c0648f17019904662768119027e0fec4328ecd0f763b9c2ae8270827f2f5c2828607051a0d84518873082332d947dd8fbd0c76136c26e84d7157a091c311863681b70f5c27781ec819b2dac5b88ed9071610cc2f1863481930c745ba83dd029227341f083550f522a34297406596da2de4305872716ea17d45eb827d0a0a181c145803f0dbe2ddc23486d512ea051c3c182cd09da175418e85af16d62d9436286bb063e2dc401880cd01920c5c1d18677079a01941c480db16d62ddc2ea8615030a08a41fa824d02e2095c26f40db8476097434e40c79b4e2ddc176836103520c1c6dc8183094500fe5bb8b7916da2dbc01f81d512ea031c303850504fa2f5c06d84890fdd036e5b7846916ee2de42ea86df0daa3f2c376897503c238dc7fa84fb16ea1e0c5ba8a8d16de0b7c5bb85d5059a3cac29f872714ca25d47aa8ec316d22d9436287d9063e2dc476c8f17019a032418b83e90cee016410a8b6b047236e46e0877b00ca04fc31a82ed0352369c48186290be1031e5bb8111018d019618b823500ca05fc0ca40c796da0754376853f007e2de43938b6f14ca25d47aa81e1001637cc70084ab1c6e3b0c0da8b690dbe3eac5bb8ff516ea3e5c5798b6b1c1608940ae8475046216fc250849f063a3f2c0a38307167e2d045198d1d018e2d9469886ad0d8a04f4146877b07f6142c35f886511621dfc76687bb1dce15742b586af1e2e17140ce8b6516de2dd4579897514ca031c7e58f970fda1ea441d811905fa13541ab808710de3c7c79c87870af61d8c0d586fb04c63eec31d869915760c6435285db0e720b1447f898701b612fa0cec70f1e560b7c79b847d0ade3d347dd8fbd0afa1d8c55e819d06ae1cfc04382e88d5f1b243d481488a1f385c71641d596ee2de45b68bbb01ce03942d0815d16d500fe5bb8b7916da00fc5dd80e701ca16840ae8b6a807f1b7c5b78a6512ea293c1668b79097a14147aa8b6d0dda14fc0f0800b1be638042558e371d8606d45b48fab16ee3fd45b8850f0b7e1264250849f091230147e5830716ea3e5c5b28d311a3a1ab453f813d1e5600cc3bd82df073e0c5c3be84d70ae21afc33b83e900b201847dd8db9116200fc10a8da70b4a1b3c0ea450f96de2de425e850516ee2db40ae8b6a89db2de42ea839f09e1121655a8ab9170911be41a8a4d13821dda234c6df097a316436a43fd92ea20d21bac917125e2e12138c84f10b500ce5b883170baa00cc138429392ea1e0a146cb6b09122dd424c85bf1a6234741b085e30fb62bd415c86470f82029c41c883708d109fe5bc839f0ea10666523842712fe14c2088cb79073e04420aecb79044a10f2002cb77050e09fc00284ed16f206641eb4005800a2ddc0ae8b71062e0b3414685d516f10a360198b7904e312842d080710487009c1ba41998b7e0014166815d03322dd414682710baa126425087f116862dc418b80330b4201c401380250c46090c3be848505260ff4033879888ab2d9409283190d5d0e8e230840d0fcd01760b28427148e165c5b7897f03b20d7417881230b3e0174025807c84b7297c355873c844f2d0c42b419196f20f6418085d516e6139c52f83a302c900160ae8b7700d23eac22a8f2b03323e5c5ba828704fe1be45bc8ff50932128424f8fcb0eba2d947aa891f168612345b888550daa0c5c5b78ec503da096c0c88df3000906465bc849916861cc4237897d12f61f145b440059db22dc41c58d1d033614fc0a5800b1a62) (q (ReplayFast.packedGroup 6 0xc745ba831705f219dc01881650b4201c409380250d5e0322055cb7903c2002c6f98e0109561afc71b88b1037e2d943568f5516ee0b4c7e582df1e563fd45b8838b018e2d945ba8b69013e02943b08ec501b60fec1b087db12062bd43d880aa81b722c40df86cf0abe3cac4328ecd1db20b0a063c0c716ee0c5c68e8d31060216fc5bc85d516ea2db45b583fb07460d842f18af5034e061c2b882b9056220f425381790a19031e432877f0abe036c7628ff516d23cac16f8b7916ee0b4c5b2838b00ca369c3568d311f96299476c8f9705ae15bc2be8d1d16ea37cc5b48fab1c6e3b941618efb1d9e17145b58f371e9a1d8c37d82631f763ef44218699157a088c2ed83570ed2031c04340db916206fc432877f0abe3b3476c82c2818f10bc6dc82dc80cb3e5c16b856f0afa3f2c7d58ed91dca0b0c3488ecd00ca3b14532864e8157056c32b8810815317142ae809385ae1b2a048ca6515e60f7c40a811480eb2d9418c85d30d6604943b0884e80cb3e5c5ba86a50d561a6478b83f080ab2de45b6822516d5012e5b6800316f22ddc23a822516d500be1128b6a8027000c0888b7680072de45bb8b6d000612242da84ec80072db45bc860b0dda14fc7aa86071f96141401f81e1001637cc70084ab0dbe3eac5bb8ff51c6e3e5c01784bd1d8a06d40018f2b0baa0b7c1cf801316e23b64381838b062e158c5b28d31060e1ab468e813d0ef61afc45886cf1dca3bec2b5804b0dda14fc6988d1d16ca1ab409e877b16e22f5c36f8b7716d60fec2f18571086600cc166828c80972194427809304923c5c7dd8fbd14be1de43868685149219dc03a897f07a20efa009cb7916ee1284001839f05be3cac0f0800b1be638042558e370a0a2db4305802f097a3b140da86ed1eaa181c7e585fd0bea2f5c13e828b007e3fd45b28d310d5a01945b6803f16ea2de4001839f16ca2ddc5b8831707163b64007801304fe16bc5eb828b094205a400b82df0baa3cac282860b005e12f476286ed1eaa181c7e585fd0bea1b7c0f08ff51c6e0b345408a790d760fa433b807500b20ef410a8123081a0f341ea804b06ba0d4c78b897f056e153c5248329170629a4003809116ee128400985d516ea1df4586848b0c2a094c02a40918f461f343ed80c70c6901963bc8f170306051202ac0a90a3e0e540554003800629fc5b2400380aa00fc5bc8b6d0c1600bc5b8838b16ee1c0c28284bd1f2e2dd437686071f962f5c13e828b1be62da436f81e11fea38dc523816512fe25ec4be8a5914d201940958003024101965bc81e1001637cc70084ab1c6e3b140da8ed90ac61b7c2828b6d0c16077c78b82d7161a2c3c376853f1eaa181c7e58bd704fa3eac5bb8ff5060e2d946988d1d0d5a04f43bd86bf11621b3c7728efb0b8a01943238839106e16f2032c5e307f621944278f1f0f363eec7de863b157a2aec18c8b85058a245c02ec6b301ee1a6202acb7903c2002c6f98e01095638dc2828b6d0c1600bc25e8ec5036a3b6401f8b710716158c5bb87031f2e2dd4376853f1eaa181c7e58bd704fa0a2c5b486df1f563fd40328b6b1c1601544bf800308720c1c78b8b651a62347416b86ad14fe1ae409e85d30ef61db43b787751bfa1afc34c8e1311621b3c7728efb0b8a1e6c78f884f10ca0fec71485e309c21f8402e405596f22db43058505005e1c4c53f8b6480072ddc5b585d71c16002c70084ab097a3b140da8ed916e20e2c2b18f550dbe3eac2508169030a08a437a824d048e01540ec8091088e0d741788123000606640eb8da7040a37f435f8e1311621b3c06d86df0352221c6dc80eb00b9036e0ef80bd10ca213c22685c91e2e15ac4278f1f1f2e2dd43cd8fbd0c762af422a409194fe2d92032cb7903c2002c6f98e01095638dc2828b6d0c1600bc25e8ec5036a3b6401f8b710716158c5bb87031f2e2dd430386df1f563fd4032809d01221c8453f8b6480cb2dc425e8ec516da1bb47aa8fcb0dbe38dc0aa88ab0f4625f43bb831f114e04ac41d854915e22bd421c83070a6208141b08f1716ca1afc1fd82d707be22c44328a590d9e3b3442787bb0b923c7c3cd8fbb1f7a210c55d837501ed00be01f8065005e03365b68b790c1626fc4e089b11e2e31640f0800b1be638042558e371d8a06d43768f550c0e3f2c28286df1f562ddc7fa8b65019a081435f88b10d9e03bc7628e371be62de40f08e0116da182c37680cd040a1afc45886cf16ca26c478b89c118b2002c25581b51f2e2dd47aa86071f96141436f8fab16ee3fd43bb8b711db204ac381838b1dca0c1c2b18efb06c20b5c2e283fb10ca213c06d40ef906a2dc476c870307163b942b18efb05ae03bc427886507f60d84183872d0256151a077c5c516ca3e5c5ba80db9e3e1e6c7dd8fbd0c762af418c89f7058903365b286ad1a622db45bc860b137e27040aa89b11e2e07840058df31c0212ac71b8ec5036a1c9c7cb8b750dda14fc7aa86071f9614145b486df1f562ddc7fa890315ea03344be8a290eee2dc476c88a702560e2c2b182d701de1c0c1838d1d027e176c09e877b0d7e0fec45888650d9e3b3442787bb0b923c7c3cd8fbb1f7a18ec34c8abd063219b406d40ef96f22db4303850516ea2d9457a80cd16ee2da45b585d70eee04ac4be831f16e225fc3d88bd70dbe08fc18e862f0e5612440c080ef0a02) (ReplayFast.packedGroup 6 0x2dc406c81e11b4e2de41098b7916d6369c10b853f027234c210bc33512fe04445a187310865084e5b58217066a2d0c4bf818b1b721cc421941e19c6e06d40f0800b095637cc70040d99b4e084c29f814b001609345b88da5034e03645bc86070f222dda126c1111c0612ac2ab86be8497002c2558df31c0108e605387750ba5085e70181fb0d7e155a0fdc00b1c0612aa06ccb7916d6085c6d387e51b4a069c5b88005042614fc0a5800b054a013415c82250b360a7c3088b691be623cc70084ab0aae382c70b8e2d0fc213845b286f70d6e21ac43687770e62092c09d8a4b16e6165c17d8b7704720c342b4818701b2167c1b781fa84970b341778b76842f084c29f814b001638dc0da84ab1be63802109c1391a61084610b8211042622ea124cd490f0a351a123ca650dd220d20a8c15102b1090e2ee84448307060c5bc422d9b963734111885d1085087e30780e0840b1c9c5bc41f584aa3b6428d41e98fd61ee20efcb77062608e20eac11f008a1cd20acc15916c906e63b2865883531ba437741678c56059c08f419d8ee223fc30c41998406113c5b4419381621af20c1c499087905ee76c8b71018a158c41786ce82f3087c20c417796e2119c0bb41458ed62dba09fc9770a3104663fa897d0ce904466dc84150121043635f88b081fb185c1b240ef8dd2209a075caf312a20bca071c10d01fa210206dc1b904c9036627087e105dd03362f1850a800b00145bb40cb81360762064cb6b0136202c12540059686001200bcb79002212840644011802e00445bc849f03e10326166811f005300a4121400585220a1c0028b790baa139c37c852b12fa25ec4038291050e0c040c98b7880ef01dc25240c7854e17d42ac84d2818b157476c8ee4817b066c0d440ab9686116a054c7f1040613345b440a596e60524254409d96860a4a049c0bd10c902466e088ac80eb16fc56f849916ed01c630281f480cb26f41d784f2803b008c00e885280ab0894217405196f2181c11281c7039214cc1f2404b8812100c16685c2805f036407182c4804b0c641644013855e0af45c1400996ee15c42a940039f562ddc5bc81e100163fd471b8b6d0dbe2da46f98e010956000c5b38da5082a1f6c48186ed06f21afc45881bf00123cac01f8b751f2e0e04136865515ea1ec45b78ec50906004c3678f55004a00bc2df84990942127c7e58731067e2b941838b711db21c94019881f103620845b28d311a3a3b942b182cd1b721ab42d28efb0ad6035c4278699049100be0128b6d16ee00245b4800316ce240c01f8b7504da2dbc0098f551c6e37cc5bc81e11c02369437683790d7e22c476286cf0f621f6c57a84830eb60e047cb82df1e56002c25581bf0dbe3fd4276831d005e0c7c34f81e9069a080c0658b6b0602181c13e8fcb009602bc34c8b6f1b4a0de47d58b711db20e2c2198ee50ac61bcc77d856b07f62144124404b9eaa2d9c4818b750f621f6c57a848304da3b145b7838116ee056c35e80e3119a19043798b65058a2a0453c8145056a3c5c5348754805f2ddc276831d16d200fc5ba87b115ea2de448187db0dbe04542488b7102b6037c381879d0d4a080c1a6830116d6038c06c86070c2a1b445b282c5060e289c2ed402596da2ddc5bc8505004a2db45bb8b690006314c5bc850500122d9c481803f16ea09b45b780131eaa38dc6f981e11c02369437683790d7e22c476286cf0f621f6c57a8483070219a416f8f2b001612ac0df84150dbe3fd42df84990942127c03083070efa207c40d882116e23b645b28d311a3a00cc6dc838b0d5a0b342d28563063601943958b251e2d00960ae8b6a80132db45bb8b6900062d9c48187db0dbe2de42ea839f007e2dd4004866915ea1ec42828c53090600942df849900c2207c40d802f018a0c9c395402582ba2daa004cb6d16ee000c5b48b67004a240c3ed86df16ea19543ad800900062da45b3890316ea1ec43ed8af509061d6c5bc8b6d16ee00942348b6f073e31644df89c113ee01445b580cd055a08c4453400980962d9c4818b750f621f6c57a84830caa025c04e8a8d16ca0f7c52c8a690e2e174c3598a010bbe002458d82b480972d9453f83df0e421c5c35c85d2807f2de42ea848904c100c64ba877716e22dbc0958703023d00965bc8bbb01ce03942d0815d16d5004e5bc80e501ce16845dd8301045a05ea001cb79073e004c5b686ed0a7e000c01f8b690dbe2ddc5bc804b0b5e16cc02a802500aa000c5bc8b770062127c180403180aa012c18e80131f2e2dd45b686ed0a7e000c01f8b7903c2002c6f98e0109562da436f8fab16ee3fd471b8b6b1c16057411884a11f961d741838b651a623d5468e86ad14fe01ec09e828d1e2e1dec28583fb0d7e2194458877f037e00c47aa8fcb1f2e2dd47fa87b30c76021c76787bb1dce17142ae82d70d96138c78f4031806225f436286c70cde3b143258ecd08ca1eec77380af109e17142ae86991e3e024a018cb6500f63c5c7aa8fcb0b7e2de45b585d71f2e3fd40188b650b7e2dd403a8091109d00c678f803100f63c5c7aa8f9716ea0294057869900e202445ba40719d8a3b343dd8ee7015100c618c85d3014e1acc09280f70ec20afc76282471d9a13743dd8ee71f7602a2012c3010942127c3ae830716ca34c468e86ad027a1dec0558f1714be2dc41ea84a10baa))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c5b983ad0a0a2dac03780da890f2dc42198b6a875b092c5b6822516d50bbe7e583ac84ab16fc244825516e9088e70582ef0446143a240c6dd0da911f610286fe884f19ac21344619f2e18ca1b0ca5d120a1d52169c2cf1d9a0d84770857d1126160c169846088c715f43b18f9916ea2ddc7d582b308c511ce126813488d3113c799857d08a211a209ecf33014621c209cc1390c3a04f2234c5830ec612ea20bc56f0c3e15f420b4461888a1d8c230816c88c7115c25d44618e2a093222dc58708ae0acc7d444559f3a11520b1c16f1e96058a0e1cf490385115e37d858488ab1bec7da44519e723d3a227cf370af1113679b8f4e8017002c2a84287850e12aa223c00b095511167fa858e87c73fd429d424d9fea14da03bc07716ed02c6058824c87830e7c1e043d192060f8a0f4c7c316d9026648f81e88117026404543cb87962db2130c3d116c908be1178b64831b09d40c6400d801a09821f5c3eb16e109d605e8274827b04f445644198c1e16a2201c2d70aed077e5bb849f03bd06a652f81a88497092c2018b7709322de2201cb6b08662dc21bcc00b095637cc0c541758cbe0de40ba841880ef048c18780768723369420143459f763ef431d8517072100ae1a2802a843f2dbc5ba833d16e6256c5928a5b15e60c7c077821e87ef37cc31f424b96e2092c5bc8b4316d62d9448f81bd07ee21b43bb8731086510e6242831884972dc45bc8b6716d6092c00282b9044a2ddc10984330012061c5ba85bf093e2d0c1498b6f03aa081a1e5c7f116860f2a216ca7914ae292a125cb651686092a200c6db015a1002169cf2b05a50c261848472883f0b34233813a85832a2c160417d96ee05f4035c06b07110b4e2ca82d31e6d0d8679585790ade3cdc16f8f15022d0b4e1b082d28827049c2d043f18cbe0de45c24169894205a21edc4e90e7d0c0e04d841305f1096630583f08347144412c81a283fb2ddc24483da83272dcc5b3804d03f9008e71081931c3d0086011802106dd028e04f80a3060502be05780b10605006600c801b06dd107622f887488333eec7de865f0d322aec3214235873e08d417c44178ec63fd4424437796e20b341bb862285ef2dbc026845905ee13dc5f58802881f1214092440d8b7e0b4203cc0790b4103065a180c0880f1c0c0ea43f189120fc2201c3bb083d08ae115831283eb07d478f42fb9b820bea200c0af0b390f3670583cc87f7237446f8adc853f221414f43f790d61fe426643f1874e16d423143ef91260b4a14fce0b1c260f9414f43eb859e0b720f0c2e103c20c4a08bcecd022d0f3644283cc86d32214115421396ee1784109411785860da2076c0ed022d0d2e441834a87cb37cc441433180de0d420e2cb670f620cc2077cb75164a26ec0a4831f0389014e026805301dd0f8e3d886d8878738dc0028e348283217c1e1814087af044c316812487a30ba4117cdb91a62347435681cb045d0b761dc868f05b90f36709831287972db437b83e282f3372c6e6821902f208521e1c97f0b2e10b452443c18b8e16bc27842ad9d9a0ab21dfc40117ea101a1dec08703c207321cacecf07850e3e4de84e687132ddc2538c0509350e0e1c18b6e870b2c1459f8b2114c620b21c0c31d08e908be5b28d3109f208ba1bccfbb15763ef21bac5d50df90c0e1818b6f07162dc21b7c38f16e1044605e81111b4d0ba66dc82e886d30b741b0ced91dc10d4e11d85a10c290d46130811e8697101431e423d96de1a541ac403d96de00f411e812085e32de42ec836880a301445b2422f910a1a0413a405196ee178418b848705e2159c30a8b79045e0144303822507ca13ac1a584af06a108be5b68b430fe2247c37b822f16d10d46303848f0a710cfe5b8838508c20dfa19dc2050d510cc65b38b050901066e3308620817b066c456857f0f2a02f2193cb6d0fe20f8a189cdf30522382c441430d863a0c92185cb651a621ab40e542fb915a187409c42f39106187413e42f196ee159c3df41ff8b3e105c20e81fe848f00f412342ef85161afa176cb790c0e0572136c90304d9084e1098b76827304e4456857f0f2a0eea175cb25063e0fda174c1fb1b8215fc0888da707750b9e5b9895b164a15cc254410d8a96043210bc287051612ac35f8216827b07ec09e42dd9dfa1712169cefd0b910b2677e856a818b1dfc06242c38efe3b9a158c6cf01890ab63678ee6853f38ac2c642919c5621920c5c18b1c010a360c58e028017062c005414b82963802145c14b1c050a1e0a5800a831b06341f5427d831a142a13ac18d1bfd066e0cd83c084e3066c29f413982720f02126c0ad049906ee0dd82e681b7036c5b641e990d607a20b3c71d02cd022e0458692833308940cc407180e22de2055c0ab16d9015602a8b6c847b08f45b7426f86620baa119c39f0465098e1d7885484c30cdc2e640eb81d62dba12ec581057e114a063c457018d0076185801c84af2be459f8a690f8d025e04b84fc8327028c0c942558f6220c2129c7cf0e9d09360ad87ab1021092e3f88250844737040f088ac821b12ac0864217916217ca086c10d0be507ee09c853e81b3036471a81b504962db40a5814d0a7e369c09c87d71a66247c36d88f91686114206cc0d9029a052c698813906f207ec70185570d7d084e0c3878a83c3138411187b507dd0466396811881b3) (q (ReplayFast.packedGroup 6 0x1ad40ee4145862e2dbc5ba8af314ca05144ad83d50ca603bc2048b65059a0b2a051cb77012e2dcc0f28f151c6e3b0c68e827102d6036c1458287036a001c2828b69012e314c01e8b6b1be61afc45882b105ae2dbc5328b7309120edc35585d703ee044c15981211f323d5476c8fcb105217bc5b28d311b4e1ab42fd818d06ae0b847d580a282d72dac5b4800718a600f45bb8b6d034e0ae45b884890ae2061c2eb820108360c22090cb69000e314c01e8b7316de141425489bd0b761f2204bcb6f012e2da40038505024209b45ba84d10ff5048604b8b6900562dca04bc09716ed03b611584151012369c0ef40d58d42369a04bc0070a0a025c5ba848907b1025e0038a45146e2da45b68b71012e14141d384750b5e16cc233831707b200442ea84a10eba0a6415f8b6b002a0abc21f844107920fd420587d502ed025e5b78a3d0951001e0038b7080572d9c4818b6f0cba299411786ab0d9a00aa01ecb6f14ca2dd45b9821f0ca60b1a003cb69007a001c3f8825116c9001e5b7800716d200f406a80ed012e2dac30587f281db07fc4dc87c5037a2d9204bcb6f000e2da401e80d501da2dbc5ba8b6916d600f404b40ed96ea256c0c781fe812f182c1d7825304622dda01ec03d16de001c1418b64807b2db45b5800716de00f4303860b12ea12c404b80ed16de2db430389750c163d547e58e0b1c6e3b0c68e827116ee084c372803f16ca36e406d8f150dba0aac3918df300aa085c76c837504c2078c45887d3103a0dbc709829105ae065a076cb6f12ea2bcc0908328812f2dbc4ba8b7515e60484194403d96d617645b7800714de2da43558975007a2dd4592895b15e618041c6821f01de10341cf82d907aa1c343b388330dd6183c0b580ed04d61ea45b284d90dba1ef40b9403d8bb21f24295882880572dbc5b380970cba2bec01e4007800e2dac0158b7303062dda03bce13012500ae5b58b6f038a001c5b98b69180e181c5b686e9087621ac4368503048e0d3c10282cd0bb20c0c5bb81b90ace0c5c0bf818500ee054c015432f86161d8a180c01311aa2e0a144c6650f2509b61368b66838b001c5b983a70c0a1aa45bb40eb96de2d9c32e8903038a03ac1e3422f8d3e0a22003c331000e2dd45b68b73007e2dda003cb6f071225d45328f5516e60cbc1cf8f2b066238dc5b68fcb1e2e2da47618d1d04e22bcc0a38b771f5637cc2ea8317007e0c040a58243064a3e5c2fe81b516d60c0c21983a31b72036c1178b651a6207ac35f86ad0d8a120436e88b10e9e29e454083e905621a7c10a82d70c9e08ac6d38ecd022e117c1ce8f1f08d21ad407d80070bb624241f8438996e60cc45b6860b07122dd41198b7687130cc45b78b6d0c1625d40a383d916ed0cbe5bb8331065e2db45b9803f16e90cbe5b78af3065e0e245b5833116ee2db43058b7316de10f44ba8146871329944ba883515be0dc637386e3063d0cbe5b78af306622dcc3fa8b6b06e229944ba832f10690dc65bb8b6d0c1610f44ba814686c3168421e433196e62da45b7839f04a62dd42da852d16ed094e5b28af3037a0264362886d04a50cbe371874e861f149434d430b85be0622169c67b16e5028e16980a31e2a2dcc79582d3022e0cc2090cb6f14de2a2c54681210f9e205a130cb650d5a34c468e8dfd0272098215bcb6514fe17e214acb71062e1c341bf420d96d6061c15c85d708350006073875d041a0002141c6dd065d099653f848080333ccc00c88708487052c14341ff8dd222f20fcc6b30589078e68e81e283d7347418541e580f62d92085c021015e042a0f1cb651a621ab406641dd8772105a0d0c7730ee212120c9caf50fb62b920becfab0b0d04b63b6873a82230acc5bb40db84e20442006c00d16f1015614686be809f11ac3018242808f2db41108264801b011c0c980db04962d9c5b682a5034e25d45b78b71001a2dac15c8237019e16845bb404782fa2dbc0c985bf00aa092c5b680db16ce0a940d38a5b03422dd44198b2515e6256c2ff81710dd6011c20c804f06e204b40f1859f16da2ddc250849f061e0c1c14181eb03ca0e220d0c19309122dda0bec19302fa16642c9824b16da17d42fe850516e200340d0805501b62d9c5b28b77062e168404481dd03fe19dc36e813a83bb036c5b3804d04962db415281a7032605f430385050b7e07742ad832882fb092c06d8b6716da064c5b8800d16da069c5bb8009093e05f20d0c24b16da06dc5b8419396e210cc5b5418f95e603ba0bec29516d901565b9824b16da036c5b382a5034e2ddc02a897f12ea2dbc5b8804d08b2003438180090ae20c5c0be8383023e0684044812280ab092c06d8b6716da01540d382a5031e162c2df86070a0a2dcc1cf819304962db402a8b77031e12245ba86070a0a051a0c9cb6f03260adc194418f8496036c5b88b6d00aa2f5c5b9800316ee17545b6818f16ce0a940d381f904810a56183829480ab092c06d8b6716da0a9402a8b6a86a32cfc1b04331803221ec20b4255803219fa0efc18d05c1036e06d83ad16ee092c5b68b6b05722dc4219800903be09545b783510d19065e1dc8ecd032e2ddc5ba82b31f323eac2348f2b07e615dc0c4846281b72ddc243849909122dd424f84a10b7e2dcc1258b6d16e2036c5b5833105262dba192c5f50b660c9206dc24b16da2ddc24384a1093e) (ReplayFast.packedGroup 6 0x36c14586bf11621f4c1dc82870aae158c5b98b69079629fc36e8f551f562ddc31e887106e20c2c3b181d3061e232c0be8fbb1f7a18ec55e851506321f7c2e9808700ba2ddc5b58b79044a382c5b28c17030a027c07d820d1be6078a0beced916ca2de407b850504ca3b140038b710716347413886ad1a62036c14586bf050e155c2b18b69079601ec78b832f16e505de5ba8f990566122423e86ff05a205943a983ab07521414532859712fe25f4762817716e23b640ea855716ce36941c58e370ac610540d288b1079a1f4c1d3413184be0fda07bc12d000e2d9403d8b7316ee2de45b8838b1db22dac5b483cb044a3c5c36e8f551a3a09c43568d3101b60a2c35f8e0b1f5610f42448f9707822d0c59f8b411c6e07944588217057e0ae40bd8df301ee0adc6dc83f9019a1a6414883eb02fa18f443a8ec5012e021c6d3832d06ae1f6c1e8813105690f065b28a7f0dba2da41d68ed9000e2dc41c58d1d04e22d943568d3101b60a2c35f828704ca3b142ab856316f22ddc5b58b690796089403d8b73087a12247cb812d1e2e1b747aa8e0b1f5638dc0f288b1057e0ae43e98df301ee0adc1fc80cd0d320a441d3417d90e20dc4185817c875b247c0de80990fe20754436846f0eee1d7a1d3c63d071104b60038b7107163b645b2807b1e2e2dcc5b483cb1a3a09c43568d3101b60a2c35f8e0b16d60a1c5bc8b7716ce3694096826d15ea10543ed89030f6206940158ec50c36120c14f855705620d0428283a716ca29fc36e8699030a206415b43a7865e075471b81e083ab29fc36e81bd01320752197c7d307723d54197434196ce1ec43ed890315ea120c42681df0cd22d941e5822514fe1b742eb840d087a1f042448b0f103e206c304831b0cc62c6c395432f8c7a0cbc1a042f39c162dac5b286ad1a6234745b38da50d420ef4179439d839a021c1c6cda70e560d5a1c4c3ef10e20dc4185833885931d8c1d082cb049a05b4282813483bf2c840ef41e996da1f940f4428985120b240b641af835e2d9a1b8c2df08050d8652f86770096149c0b243518dba2d920d9cb73024a25640d9417d8afa05f217dc6a716e5091e13880db0516369c12388b107d62d9c08d82fb0161020e7aa8f2b032e020a0bec58302f9044616183b90c3e1d8c0e9887510e23ccc3a087330b0e0aac088816c803f2d9436e8b7900122ddc18b8571000e07c400f8190869f0f5433b432f90e20cba1a0c63d10e21f4c156830b04c10ab615683ef1db218f2130cfab16ee0b7c01f82611f2e074c16943398afa1d8c169430f8ec60c3c1924331845a0b2a192c7330b0e0aac09a8111849a0b2c08882d686132ddc5ba82b31f3207ac6f98d1d04e22d943568d3101b60a2c08685630d7e22c47d58b671b4e02f41f5827d0afa160c1558135049a0b2c1d087630c3e113479f87e31e6605e417dc41d10e1065e0cb86c515e625d44dd874e8107006c031cec50105007e031837680373ccc17d84510036007c3b186f105a70e8422b82d3059611ca17dcf3308a21d8c1d08587055604d412682cb05ae18ec450863285e73b1443a81f482fb0aac3b1816d07420b2c12640b19e6611443b183a102fa0aac0b6824d05960b5c07d80b10c65013e2b682bd009d0bbe17481fb05f50b5e7e282ee85a73f0c1f142cb9f860bba161cecf05850b267e5887885573f2c22242899f960f12141c2c9089d09f616b844e84eb150c2b7426b859215ba130c5430aed094e1648576848f09d41f3424391263c8203cc4a100f108c61b08b7883bf2cfc0ef416b8c0e05aa117c32516f1088e1118b6a84570bcc06642218442228a101caf906a107fe1e08b7883cb000c14c41df94d22bc423d41af835e1e420eec90311561d3c37386510e0a207c41241d590da1c820e2ca6507f906e65bb84e50fa105ae24c816a81d72dcc59289b90c4902f66f98d1d1b4e02f46fe8b6701d62da20d9cb7314be133c16986d6832f22f41b88292831f372c6e68219068105164818144808f2db438e804703a9063676c83ea830b3eec7de863b157a1192096cb67120604b20bbc5a302cd04e632885ec81b704e406d4173862e119c34b416b866a06ca012cfbb1f7a18ec34c8abd0049051642586571049009632b8024825b1fa43ad40b18c721d02055c65d12062bec3ed80b0800f04b43f88b69000e080c5bc8b6b044a02aa096c00716da2de41128b6a82433cac16f861e822b34745b28d310d5a09f2088c11108c1001e0038b7882171aac41340eb9a3a03aa076c271017a0a2c13a83e71162045c1dc810b0b4903ae076872880ef382c68e80bd1a621f7413a8076805709d47094007800e2d0c01540c38d4a04b2051c0c3083100ae051802b16d601445b840a396ea00ac003850502420e7c3548b76812f021c40481cc80572da404b802b16e62dbc5328b671206197411780eb16ea001c28284d10671025e5bb8097028a2dac0038505014610f45b28b6f14ca2da42448b7507be08141c089c1137e1b7453f8af30b7e2d0459f86c502aa000c387883b05321ea415f811509220a2455c866313ee174a0a2cb771c6e3b0c68e827101462dac003850505b237cc12181b5029616d47cb85af0b660e7c16f85d91e56025c6298f551db22dc47e58b69062e051413083a31e2e0f9c45882b10fa60b5c5b68fab00060a6415e82af0e9a))) (q (ReplayFast.packedGroup 6 0x1aac5bb8b71062e2d9436e8b7916d6066400885d7164a005c00f877d161a2c3c0198b6502622c9452f86ab07961b745bc8007040a0ed40b2871d06ee0b942c081df0e1202fc1eb86630f5e23241a6403389ce1f2401985bf0e562bd43d8812d04ae1cbc2a6849103420492019cd1d04e22d943568d3101b60a2c35f828716d2369c01581bf02f6007c5bc8b6b0332005c098804f01d62ddc0008b71062e3b6436e85d709ce00cc266886b0f8a089c09382cd02a61682019cb7716f22dac2eb87c91f2e34746988b650d5a369c01581311e2a297c0008317000e0e2c1e58f551e563eac71b829900ee0ae416782dd1b7209f42be808300660b34519867700b20bec6f9824680673eac5b280011f2e3c5435680771eaa15f40418ac11a3a34c40158a5f0dba3cac7058165006619bc40f80ef1b9a27140e68f41022100ce5b286dd091a1ab403b8b251e2a1aac0008f2b16ee2de45b585d71c1634c47d58d1d0096035c05881b310e2189c0f380d4804f2dd424487c90b5a12742aa82210c1a0edc0c881f7076a07c42d884cb05fe196c166871d047600cc5bb8011076a1c745b88317000a00a4013829b0ada22ba019c2e50072042c05f8613131a11c40658522803f2d945bc8b6b0332005c0988a5f16d21aac5b886dd16ee00cc57a85ed0e5e1ffc3e085bf0322007c3c4403396ca2de45b58199002e04c45b4804f01d62c9478a8a5f0d562ddc5b8831707961b7400880071b4e00cc10283b50cb6059438e803706ee0b942c080bf07ae03e4125804680672d945bc8b6b033204c45b483cb16ee175c27385bf006638dc0d484cd01720fea019cb7916d62d940cc8b770bae1f247cb804f1eaa00047958d1d04e21ab469880db05161afc1438b69005606fc0bd800716e20e2c76c84e70b7e1f045798ec50fa60ee413e857d0262297c35583cb0dba382c7d5807700ba18f414c8871057202c46dc80bb015a0bd4040401796d22c9478a804f14be1aac5b286dd16f22dac0cc8b770bae067400b877d161a2c3c01484e70f9216fc0198da715ea1ec412b872f0e5612443b9843880672de45b28b6b0dba0f2c52f8029033a0f0c356807700023cac68e8b650d5a34c406d827116e20f0c10b828b0d7e22c40bd8ed9059e0b7413e800707161b747aa8b7716f22dac2eb8e0b1f56139c3e480331f2e0b342be8083167e0cac088861f0ec60e842c382ab02da0934165822d02ea073416280e71b71005e52f8b690d562dc45b286dd16f22dac0cc8b77002e2bd42f6872f0ffe1f042df8191003e20aa00bcb69164a3c540278a5f16ee2dc418b8b650dba2de45b581991b4e03b410283b50cb6059401b82cd002e18540b940ed80023cac68e8b650d5a34c406d827116e20f0c10b828b0d7e22c40bd8ed916d201dc16782dd04fa013c52f819d07960014003838b0dba3d545bc8b6b03322ddc2eb8e0b1f56139c3e485bf1f2e1f0441d857d15e22bcc0418ec5168218f41958871010202c46dc80ed0b6d00a65bb8b71062e08141da8165059a005c014861503dd039e05380e682e700a40f840ed8ed210ba027cb6516d2013c1e540818d1603b42be861f0ec60e842c382ab02da093416582d7045a18cc0e68741072a07d4799404f96f22dac5b2819916ee00041d78475063a0f6425087f316ea00445b485d7000e1d745b88351062e0ccc233804f0ce605cc1cd843f01022dcc221859708961aac0c380130c9216dc05f81b30cd206c4180418796e215841c3837e830b1d8c1d08587055605b412682cb05ae210c12a863282c734741388b650d5a34c406d828b0d7e22c470583f903d608ac14883eb00023cac5b58fab16ce369417984150d420ef47998ec50a3a113429081ab039e160c1d082cb05123efc31981c302c6008c37040c196ee0c5c23381530bae0ebc3398703018e0e8c1cd84110e3a128429a834707e901767aa8b430afa020a000cb7916ee03045ba848900ba2da45b585d716ca001c5b88333030a1f6c3f887f50fda1fdc5b38b6d08fe1554112860b04b2013c000829b16e60b9413381f303ee0a9c36e8a5f05fe042c32d819b131a0d5411e842b0b55061602e8b6916ca2de40c28b6516d603045ba8b7700ba2de40cc85d70c610616282860b04a103567058b650d5a34c468e863d10ea3b1406a809682630afc48f829881cf2dac11282b90c8d00ae13880db05161afc70581a500560a7c072c8090bd503060988b7316d22d940608b7716f22dac02e8b7116d204c45b283cb16e626c45928a5f0cb6082c355811302fa175c11280e50686182c14c82bf16ee2de45b585d7044a0394305880116ca29fc00383af08921a1c16a829d0142160438e807881832d0c218809901810396305843701ce03942d084e682fb2d9c57a87db0f4105de5b286ad00ee0e34170413196f22dac5b48b650796089402e8b770c162dc40038703087a12841cd412d920613d207bcdb9039901765b48b7716f22dac2eb8d1d04e22d943568d3101b60a2c35f82871f56001c7aa807b0dba29fc1e58b731e2e08940bb8b6514fe1b745b48b7901ee14141d6812d16e22d945b483cb1c162dac68e86ad1a62036c5bb8e3700ba01dc6d38af5082a1f6c0a283cd039636e40c382b9034e15c4100813080bb001c5b8838b16ca01ec78b8b7901ee14141328ec51db2347413886ad1a62) (q (ReplayFast.packedGroup 6 0x2d943568d3101b60a2c35f82871f5600ac01b81bf02f60fac167868b024215f43b1832504c21d047dd8fbd06d603ec35a8f330a26004c15088710c7a3b1415d840102a60402023ced9000e2dc41c58d1d04e22d943568d3101b60a2c35f8287032e3b142ab856314be2ddc0008b7916d6175c1cf8303062e0e8c00e80050dba3d5416f8f2b1c163eac01587d304ea15f401b82ad0c7a048400d87630486098446580fb0d6a1db415782a1085238dc11b81cd034e36e201bc1a501b60f340dd8e37049636e200fcb691e2a2dcc5bc80170a0a2dac5b280011e562ddc68e82710d5a34c406d828b0d7e382c1438fab000e09443058f550dba2dc476c838b003e2dd47cc82b3042636e40f58037082a1a84096829f10c23b140df817b0fa60ee413e857d0b060aac09a824d05960e843b1861f089a0bd4799802310e218f42028df303c500de0008b6b002e2de45b2850504a2182c36e8b71003e2dd41098db9000e0e2c76c8f550bea17f478a8f2b006e1c8c4be897b061238dc48f845c806f00045b5801716f22d9428282510c161b745b98a5f16e2007c5ba82131b722ddc2448317000e0e2c76c8f550bea17f43558f1503323cac2eb84f1061238dc47a828104e60a3c04c8053085216dc0f686c10b96089c25a83a50e8a122c1f6401f802e2de45b2850504a2182c36e8b7314be2dc42fa85fd0d562ddc5b585d701d6007c20a8435025a04e42f6872f0a9a066c3ff87750ee61dc40198e37008a10cc01b82630e921d144228047107d00de78a800716ca2dcc5b8838b1db2065c7628d1d04e21ab469880db05161afc45887d307722ddc5bc8b6b0bae13c4219804b1b7200da025cf1500023cac5b28b731db2001c5b8838b1a3a09c43568d3101b60a2c35f8287032e3b142ab856304fa3d545bb8b7916d6175c7d5863d10e23ccc226876303a60c9404187411f2e18e4108887b098212dc262849d03b201f442f836d03f9007e5b98b25002e2de45b2850504a2182c36e8a5f16e21aac0008b6b16ee001c6d3804b0b320814391870d0996196c02d897f0cce0a5400f81d880973c540008f2b002e2de45b2850504a2182c36e8b7314be3b640038b710716347413886ad1a62036c14586bf050e065c76285570ac600ac3e983b904fa2ddc18b8f5516d606647d5804b09123e5c2be808300ee38dc12588f5050236e42db81ed023606ea025cf1500023cac00b8b7916ca1414128860b0dba2dcc52f8ed9000e2dc41c58d1d04e21ab469880db05161afc14381971d8a155c2b1802b0fa60ee413e8b2516ee0c5c2fa85fd0d562dac0cc85d71f5613c42198db9009638dc48f88f50502026421485b7017e07b41b082270e8a046c0d981bb01f2017424584b71f2d012e78a80011e562d945b98ed9000e2dc41c58d1d04e21ab469880db05161afc14381971d8a155c2b1802b0fa60ee413e8f551c163eac03b863d10e23ccc226876303a60c943a087591e7e3d043f18a1f02f237cc3ef816e808f050c35140458f622bd459285bf0912064c3958365161e103a01bc1eb079900ce48f87c50b4d007e04d8425029d007610c8215033e007200bcb7916d62d940cc8b770bae2da436e83cb002e2d9c481801f007e0b441cf8b750b7e0c3457a87b10cd21f04395815f1036207c18c846d01ba0c6a00fcd1d04e22d943568d3101b60a2c35f8287002e2d9c20a8da5034a0a7c0df817b000e2dc41c58ed9009e1b747aa8b6916f22dac0cc80011e562dcc78a8a5f0d4204e476287d3077209f400f8e37123e13345a1886d10d61cda00fcf15000e0e2c68e827116ca1ab469880db05161afc5b384151b4a069414f8b730d423b143e983b90dba240c52f85b700023cac5bb8b7916d6175c7d583cd0c7a21c4799844d0ec6074c00f8b7314be1aac592817d0162044c7cb8489071d007e5ba8f9905661224109849d1be636e40b14017800e2dc41c58ed916d22d9402783cb1eaa2de45b5819900023cac5bb85d71a3a09c43568d3101b60a2c35f8e0b050e005c5b98f17007e0b441cf82df16ea16fc1868df307f2001400f8da7082a240c57a87b10e560514248835701be17ac0df817b0d1600cc5a18813011619c2019ce0b1a3a2d943568d3101b60fe40008f2b16d63eac71b829902ee0ae40888db9019a0e7200fcb6916ca013c1e58b71002e2dcc0028b77000200fc7cb831716f20e7c5b583a305be3c5c003838b1db23d540cc8f2b1a3a09c43568d3101b60a2c35f82871f5600ac0df817b0d1615f4019877d004e000479582df0d1634746988b650d5a00ac70580db16f22dac6f983f916ee175c16885bf079600fc5ba82d90b5e16cc7aa8fab031e007c1258b43013a36e476281bb02220cbc28482690d6900ce5b585d705a212842df803f1f2e2dd418b839f07460c0c16c85af0b660e2c3e0854915e63b143e983b902421d8c1d08587055605b412682cb1f760dac37884dd002614c4103823a804f0af42e8401f805606947058b6b01b638dc14c8093057203dc0884005800a000a00bcb7700022dc418b8b6916ca013c1e586dd16f22dac0cc85d7000e297c00b803f05a20e7c16c83dd07aa0f845ba84a10cee0be40b280a1139a08c411d8127008a03bc5798822802f013c52f8b690d562ddc5b8831716ca0f2c36e8b7916d6066400885d7000e009c0278a5f16d2) (ReplayFast.packedGroup 6 0x18f40c6861f0309009e5b78b0516e62c9452d895b079d002600680a9004e189c011812f16d602bc7cc8b751d863d546dc800916d62dd40288b7080132d0c5bc82250bb21f241cf83b507663c5400480ab16dd00265b38da7054a1c74461805f029a19f424b8d311f52024405c82bd1db218341dd86bf1c160a7c2d883ff001102a62828b78804f2de45b5822516ea2d142ec87c907660ed45a1802716ca02bc5b58b79044a2dd45a285d90f9208141cf8b6f09a207dc005402796ce1c740548b768017296c35586dd0cba240c08980b6801314a400686270fa636e40058e37036a0ac443082e10c7a045c013857d0b060aac0b6824d05960e843b1818907ca002205dc07b16c902e66f9814a816f0c6412d40af96ea2dcc01f8b7681530884461400990e20024016409d85d236e45b38da5082a0eec43040978fbe193204ac18b088d022e146844681030bbc146404785be3cac31e83eb008d01f61b4831280e31d8c03840798c3e113479f8f410c723ccc512811b069621c203bcb4312fa25ec3e281bd16c901c60e98324808f0484438804680c729fc38983730e1d01762c1805b8ec60e8415582cb00b30934029c16d168a04d2027c26b04ea18f41c9839700971c4417040478ec63ccc0e98741064900de5b2876d03f100b61ca81f480572d143058700805312541d9826e802f1d8c00b402784a61edc141401788aa116c1558017026900962d083d88043115422d82ab02da005e12682cb05ae0acc7d48632800f2c9416d81f680032da45bc8001000e2d9430383ca801300840578804800f001c5bb800116d62d94004891f0152060a004c00716ee2de4000849916d60bb45b6400796ca00245b686db16f2001c282832716d1001e5bb8b79000212645b5800916da001c5b88b650fe20664107891f168607a43cf83b5035d00265b2800700022de45b98b7709322dac1128607041e26f40048a5f0f4e1b742eb84eb02ca2dc41668011076a159c1888317030e1b0c29c866700fe0dfc19f854503b2004c064400996ee2de45b5800109320894038400196d200243f88b6d16f200042fe860b0a0a2ddc00b839f16d6089437f8f9716ea001c3ed8b67018e369c01580471e2d00065bb8b790002005c1cf8b6b00121fc45b682250006001c3ed8b67018e0b7c68e8b650d5a34c406d82711c6e085c14586bf1162369c0d287f70fda3cac2eb8e0b1f56079414d82d9038204c415e8b691be602f42d78db9022a03143a68097058609d4012801716f22dac00487f116da00043ed8b67000e03045b840259eaa1b745b88ed9062e044478b83d506c1007e2b68026802f2da478a8b731a3a2d943568d3101b609c400487f11c6e085c14586bf11621f6c6d38b6700023cac7058b6b16f23eac5bb800700ee031400b8f5516e23b641c583eb04fa007c78a80011e5634745b286ad1a62036c13880090fe238dc10b828b0d7e22c43ed8da716ce01dc062801716e61fb43fa81490dba297c76c83eb04fa001c5b8838b1eaa2dac5bc8b25014a196c762863d10e23ccc226876303a600942828f1500023cac68e8b650d5a34c406d827100121fc471b821705161afc45887db1b4e2d9c03b80c5002e2dcc3f687f502921b7452f8ed907d609f40038b7107160294762863d10e23ccc2268f550ec6074c0b28b77062e2c9432d802d06ee1604355811316f22dac1668b6d044a1fdc61f85d71f5600dc01481c102620b942c48708806f3cac3e484091f2e0bec05840259e6611343b18b770bae3eac00d83251f2e1d042448555028212743fe401f96ea3e6415982130afa160c6dc82ab1be6045406a88711e661134164401796e61aac5b58b7900121fc45b682250fb62d9c3fb8c3f0fda2ddc2eb8b65000e0ebc305875705e2139c008831d16ea12843ae828502620b9436e80b714be03ac384811302aa0c6409480950b0201e2004cb6916f2000400f839f16ca005c0048b67052e182c36e8d1d04e21ab469880db05161afc14384151b4a069414f81bf1eaa14145b5819916ee001c4818037018a1bfc5ba8f9704da013c7628b711db238dc3e9863d0716012c1f78f170242297c3b1854d004a098200fcb69000e005c5bc8b6500122d9c14b860b0a0a1b745b98b710716347413886ad1a62036c14586bf082a36940d2829f050e06fc0bd8ed91e2a3d540008f2b1f562ddc4818037025a1a841f58ec504fa18f44388f33089a1d8c0e9801f0cd20f6c192401f96ea3e6415982d280132da45bb8b790002007c1cf8b6b16ca066437f8f9716ea005c28285d71a3a1ab469880db000e094430585fd0bea3d5436e8b71062e0c0c00283a3003a00245bb8b79003e0e7c5b58b6503321bfc5ba80170a0a09443058b71062e1b742fa85fd1f2e175c3558b2514be011c6d38903086a04b457a87b10a9a1cbc3b98771008a13c41ea834d0cee03f4546885680133c5c0158da71206013c71b804b079a072c6dc82b900121a34203404f95ea1b7448f85a7013221b43bb81dc809700045bb8b7916d6175c1cf8b710606001c1c58ed905be3cac68e827116ca1ab469880db05161afc7d588b1042e05ec1f582cf0d1604842be8763064a09843a080fb1e66030c031402b800e2ddc0008b790bfa17d45b88b6b0bae0e7c181831707460074002870307163b643058f5505be14147958d1d04e2)))) (q (q (ReplayFast.packedGroup 6 0x3cac71b8f551b7201547958f15000a00245b98b7916d62dd45b28b7107163b6400686ab00be240c03e8ec50c7a21c479980d9040600a471b8f550e821d6479f8f410fc6148450f87df1196021c04e8e0b1c6e36e400c88b10a1e37cc0c540198ac62de42fa85fd16d617647958b7501162dcc79f8f41143e28940ad87db16f22dac112803b028601fc12082bf003102766d2809480ab005c08b88b100aa0ba4698402396ce369c0a68d3105d2020435f82171162008a00bcf331f322dd413e84510afa005a04ac4151c1636e469883bb1be6220a045c07909122dda00cc83f0cda2ddc7d5801880ff2dac112827b040e1c7203ec0a90dba297c5bc822512ea2bec26885c1117a019401584b1065203c45bb823f01ea203a02fc00516f22dd45b58b71005234c40058b67010a0086183804a80173e647aa8f2b1e2a00245b98b7916d608945ba85d916ca3b640028b71071638dc00682e903f6085c2b18db901021afc45883eb04fa15f43e483b5040a00a43558a5f1c1610540058ec50c7a21c47998b7708a2001c3b18df3022600843a087590fc614843ef88cb00be0e42005cb7309a202ac0fb800a809f059c5bb40239b4e3cac7cc8b751e2a2dcc5bc8b771f561b94159802d1e7e3d043a586e10846063c0118df3009d01e67cc8b751e2a2dcc5868b0f09162ddc7d584ff0566093c016406d9c162dac6dc8b671b4a02741dd81e080bb2de42ea848900fa14b202dcaf3067a1d3a028c1f1002206c4461402d9eaa158c1f5802c809f0eec0a68091051a043435f88b1018a3cac78a8f551106021c16183b904fa15f42c182ab00a6093416583a10ec6113479988711db221d2016c27d0c3e00b2025cb79044a176436983b50f9100f630f805a80670344369401996ea3e641598f2b1e2a3d541f5863d04fa0064016c57d00b900667958f1516e6187c226801910f500265bc800909322dda004cb790c0e00240e481c703de11245b54009800a2dc419a8b790c0e2ddc18885670d060c5c2a2853d16d60894306867d00fe0cfc009400596de00244ba803d16d62ddc0258b67054a369c1598b790bae12245b886e51f560894016800d00661fc45b7897500122dcc52d8f15000a3b0c7aa8db9003e2d9433c86f700ca01b4795841f1db208fc2fa828f06ea37cc698807d07fe0dbc0c5809505d20eec7cc86bf0aae158c345857d0b060aac09a824d05960e843b1861f07721f4c705829f07f20392025c02d16de00245b9800516ca23cc4ba8a5b0dee13cc2e086b713721f12019cb6f12ea2de45b582250c0e2dbc0048b7314b600145b284f306762dda016cb7900122dbc0168975007900b65b7805112ea2dac01685d9044a3cac71b80091e2a2dcc0028ec31eaa00346dc8079040a26e44dd87c902aa17f42fa8b711db2382c1bc81b516ca2ddc7d58489056608fc6f98d3103160ba435f83f911620ac43e98033056625d47aa813715f61704570874f161a2c3c2458f9909fe093c345857d0b060aac09a824d05960e843b1861f0772045c1c9804a8067369c1dd807d16ce024c7cc804f004600ca03ec8ab096e122a03ccb6f12ea00245b98a5b000a13cc5b2405196d601445b840339e2a045c019827d067100ce78a81170c7a00ca027cf1516e60fe417081170c7a09f42be8583055604d412682cb07421d8c30f8079006618e4056827680673c545b9861f089a04f417a402d96de00140048b731362296c4ba84f316c9009e53f84268013002401f8b7680132ddc5ba8009000a2dbc5b580a305262a2c54683b1038900265b88b6b16ee2d9418b807d16de25d42f080051d8600345bc803f044a0e7c00f8b751f2e08bc5798783028e2a2c546840d03fe13b46f9803300120d3c01640099e2e2d944ba878315163b640048e37037a04fc3e240099c162ddc69882e907f217845bc839f060636e41bc80810d7e155c7d582df1e563d5445882b10d1600245bb8b6512ea1e0c5468a8b0cd610b40a385e116f20e7c18183171f563d541c287db0b8222ac3ec877d161a2c3c78b84e5062a0dbc01340099b4e0eec04980470012040c70f403396ca19ac5b385c11db200cc71b804e80fb2dac0518b76809f36e45bb8d3101020ba435f88b10fa6022c2ab82b10bc22de41cf830316ca25d47d582df1e563d545b38da5082a1f6c2e083bb00fa0da412287d9009e1df478b866706de011a051cb7909320bb2016cb6f12ea296c16387d9016a04ea013c2e1008d002616f8f2b0d16045c2be81210ec601c41d087410b0e3ccc155802d026a021c126833111050016004800516d6009c5b58b79044a2d0c0028b67015201bc5bb800300221b4a013cb6f16e6296c163895b164a2de41128b4315e625d45b380a9001a2ddc0088027019e0344183871d00be168411483b702e2028c070402796f2089400885d916de2dcc4ad8a5b164a0a945b28af312ea099c35881310da606c40f881ef014216fc24486bb043e009c33780d2816f0c5c1d140b396de2bcc4ba8b25004d028e5b98b6f12ea087c41984770fea02cc56680e2804f2dbc52d895b0145001600280ab16dd00165bc8b6f12ea002458287b101522dac1128027016e00245a18b6b01522ddc0028b6f16f208940ae849f00de1b4c13640b796e62c9452d895b1066038426883b6804f2dbc4ba85bf151a2ddc0ae8026815f) (q (ReplayFast.packedGroup 6 0x5e3be8b77062e122c2728535033e048c11d811f00ae1c1a008c06f16f2089411880110065003e78b8ed916f22ddc381838b018e0b7c1cf8f2b1f5638dc2f9817b0d161f4c02383b905c204843b182611f763ef41b585131be60fe4704806f016e00aa005cb7316ca01ec0108e37001a00640108e0b1c6e00346dc8d3105d200f4006800500122dac005802116ca005c054800f1f2e38dc6dc8d3101020ba435f88b103f6085c0268f2b16e62c947058f151eaa10543ed8af500760f345bb8fab1d8a2dc476c817b0fa60e2c1dc827d0afa008c0e58145008a16fc395835707ed01165b98a5f16ee0c5c5bc85d9044a0e3c028865b0d6206b4114853501e6075c1af403d9b4e0eec0498df307f100660368d30802f38dc0068db91a620ba40108e0b002e369c1dd80931be60fe200bc00d001600845b28d3105d2382c00b87db15ea051436e8b730d56297c5928e37151a215c0178a3102260d5c1708df307f1005e00687db00162bd45bc8d3105d2008471b8b73002e17d400c8145164a382c395835705c237cc1fc402f8dba0dcc38040239e563d546a48d47068a055c3c0858310f600f200ccb7916d62dc4004800b16ee0c5c57a87db0bb22d9411280050912088401483070dba00645bb87db16e62c945468a9b10ae0bfc1028a3100b9006636881930f9625fc2458541067e13fc25b80130a5a0ed438c4017801a38dc0048b73001600845bc8b6516e22ddc18b8d3105d210541e6801915ea1ec410187db000a01345b585d9164a08946dc80170022013c01181cb14be1aac4818145005e033c06880f304f20c1c2d080550a6a0e3c0eb865b06bd00be36e8b79044a00442ec83990d621b4c0d8805103de02841a685bf0d7600bc07e402396ee0c5c5bc82251a92351c087868904921e0402280510d6206b40b482290f1e14d4074837d03ae01cc1af402196e602ec5b9800b1e2a002471b80051eaa00346dc8f2b16ca00845b38da5082a05340488fab051a1afc10b88b1018a008c054804b0012002c0108b6716ee2de45b58225004602a46298b730bb21224306838f096e122c0308a9b0f2d012e7cb803b1d8a045c13e857d16e23b641c5804a804738dc0108da5029a00346dc8b67082a024410b828d0d7e22c4062800900163eac5b28f2b1e2a2dcc0028f5500322dc476c8ec507160fac31e827d10e23ccc22880710e823cfc7a08a1f144a05f2010cb651e562dcc0058f15001238dc0028f55001a36e469881fb05d2020435f8217116203140108f97004602a45b88ed907160fac13e857d1f5601645b9833d00b62a2c546831f0ca6151a02dc8330f521b1405240599d8a18f443880b1015a027c17a80ae80ab08a4461404f8cfa06b43a3404b8c7a21c479980b108a202b404f876305ea0e843a085870c660aac16b805880771ec45b9833d0b820baa011c0211f2e38dc0068009001634c40fd82e9042e36e404086bf116203145b28f2b1e2a2dcc0028f5516e23b641c583eb04fa15f47d5808280432dac01080a9001d00860028555009a2d945bc8b6b16e6002c112800916e200a40108f2b1e2a38dc0068b790012002c69881fb05d2085c6dc80810d7e22c40628b7316d617645b28005009a155476c83eb04fa2dc41c58f550fb6080c0078b771f561b942fe85f509120c5c00c8ec50c7a21c4799845100e21d0479f8f410c721b840ec884700461e8c01d8359028612e40ca4021810a2ddc3728489009e1fdc3fa87ed00960082027c04f16f225d452d806500b9013e01081b10e3a07bc2c8808900ba13140ec897f06b1012e4ba87d880432de404280210bea17f401483070aaa0134152822503b6019c12084c9098e12b41578591066e0b8c291823d06ce0d8c0ec809b08420efa011cb0d161e122c27f8208803325d42e0805a80172dcc005807b16c9003e5bc85d9044a1f2401083b50766003c027400b9c1638dc0068db90016012c5ba8005001a38dc0048b7316d62d94005801716e20e2c76c8f2b1f32382c78a8f551b7234c40fd82e90102085c35f856311621aac481807d1d8a1f4c1dc827d0afa006430f87630045012e5b38da71a620ba41dd80931be60fe2010cb790bb208943e483b3004100ae009871880472dd47cc850708ae0aac029824d05963eac1d040199e7e3d043f18a1f0fbe0b846f983f8802f2de45b585d9044a1f241d983b51c6e0034698806d00960344027400b96ca2de45b58f2b16ea382c78a8b73001238dc0028f55001a36e43558b711db20e2c00c8769054a0aa41518107020a2d9c6d28df3082a05340c580910446085c458856307d6002c05485fd00fa3b1431e88711e66005c3a08023117625fc1c385b880472dcc79f8f41143e1f8c3ef890304062de42fa85fd0152176476c86dd0d56297c39884f306e600ac4e387a51be611e40c580f50a1e1e344588078801700641528b67001634c200cc00516f200245b58b7107163b647058e37001a36e402f85fd0bea008c5bc805f015200145ba800916e62dac5b28b7100520e2c76c86ab1e563c5471b8f55001a36e4481807d1d8a036431e856310e23ccc00c80cf01a234c402782e90102369435f88b107d6005c3a087591e7e3d043f180950a42287c04b40199e2a00140048b7316d62dd45b28b7107163b6400686ab00be240c03e8ec50c7a21c406c85630152) (ReplayFast.packedGroup 5 0xc7d58011001e08947058005001238dc7aa8db9054a2d946988a7f03f60ba404086bf042e22c400e8b711db205ec1c5801f1d8a0bdc3e98f97002e08dc00982bf1b4e0eec36e8565006e123478b8699071218f40498df307f1005e3818b65009a0a9422c80170e39004e004801115ea0074007800516f2002c5b58b7700062d9453f804d054a089422c82370026023c08489030dba1dd40a8803504ba07740b0897f12f60104018401396d6002c00182a516f208dc157800900222bd4002800f16ee2d9400e801f044a2dc4381801b0bfa031c0108b6b0016000c1528b79046e00240088af50f6200745b88005001e2ddc5b2801f05ee08943818a7f009a060400c8b65151a018c4be80128033064c249883b06520bf408e8b0f12fe2c8436e80130cc604ac2e9825d014e0062010c02112fe0ca4002800b16d62ddc5bc80c70022002400e8b71044a003c0018703003617f45b2801f004225fc54680628043013422c838300920d741aa81230d2a075c0e8817f0345007e4ba82c105262a34013866b138220d44c78546803b003c3fa87ed0025006e5b2804d054a116400b86d2803305843834017811a058411c810880271c3c5b28a7f0dba0f7c390871f02b100460058b75007e2dda007cb7916d6089470580050016002471b8f55001a36e4795839f05be17641178b771f5600fc5ba8f9716e20e2c00f80b71a6207ec17480810d7e085c458800f16ce369403684150776031400880a91db20b3c13a857d0026002c5bb803f001e09b45ba40139d8a18f402383ef1e2e048400d876304860984465836b0e22021c6f98882802300240058b77007e2dd40078b670f62003471b8b6b16e234c40368db901020ba435f88b103f6085c5bc839f016e007c002838b1f2e000c7d582250bb208bc03782df1e56116420688d1061a08c42f4871b0b5e010c19b86b51db2060434a802d06b620cc78b400f9c6e00346dc800b16ee2dac5b88d3101020ba435f88b103f6085c5bc839f016e007c00287030bb20c0c1c5803f1f2e2dd40018fab00122d94112822f00de0b7c7958f5500221c6400e80a9055e1ad400c8b6b001a002c001806f16f200145bb8b710e061c64157801101521c740268e371b7234c404082e90d7e22c41cf80b7003e0c5c2ec8303007e2dd4112822f06f211640048f550f622bd4009877d002e16fc25085a1052608ec01c8ec5070604cc091800f02fe20341b2401395ea1f6c15780a916f208941cf85d9045e064c3d182450b7e07fc00986950a9e086a00ccda707760f340628ed9059e00b413a8f170afa160c1558053049a0b2c1d0876302420fbc31e81971d89))) (q (ReplayFast.packedGroup 4 0x145bc800916ee000c5b88703001e2d9c5b5806f0e3a0c5c03485d5073e01341528b65123e1bdc22c8303001a1df4005801103b20c14190832308a608d417c8157007204241e9827e801b000c5a1800d00122ddc01f8b750fe201dc45540138132075408c846e802305fc035400f80062d945bb8009001a2d0c37b85cf10d621b43bb87f1007e2dd457a81dc801b2ddc00480a316d500260018b65168602640018b65168600244be897b0f8a06f2004c00516e6000c5b28b7116ee2de4004877d0dee2dac2eb8b4302760b3453f831702a6002c3918701082606e2005c33706a500260018b65168602640018b65000a2dc45bb87f116862de40048b6702d600340028b7300062d945b88b7716f200245b386f716d62d0c005897d12f61f140de400d96ea22ac4be897b0f8a06f2005c13b059a29fc18b802902a6059c093870080132dcc0018b650dee2d0c2e7886d0eee00ba001cb79000a00240058b6b001e00445bb8003001a02a40ae849f0682089400d400d9c6e00346dc80131b4a05345b3841501220a3435f88b10022002476c8005001e1f6c5b2801f1d8a1f4c53f8b710716085c2b18af500163eac5bb8b7916d608947aa8d3100da18f448186550dba159407f872d006e3c5c34c83df071211f47cb401396d62de45bb800d0016) (q (ReplayFast.packedGroup 3 0x345b785e70165002e5b88b770006002c5bc800f06f608ca007c003043a2dc2005c00316e22de40058975000a2d0c3f88b7515e601d45bb800f06f60f62007c003043a2dc2005c00316e22de40db8b6e8013001448f8b64800b2de42fb8003000a2de45bb848907b100165bc8005044a2daa002cb790006001446081b116ee00945b58b7116f2000c0db8b77062e119c005800902a500362df83d880132dbc1738b74800b2ddc5b88b6716d60024002400b802a0872004c00316f20bc41d7822516ea11241c087b10d922dcc10e806f069208c2002cb7100062dbc0db8b788007000c5a18b650dee001453f8012800b) (ReplayFast.packedGroup 2 0xb690002000c1e58b648007000c002860b16f100160018b79075e2dac5bb800516861fc45bc8b71000608940038a39076e122403a8b75036e1912003cb7716f2175c00280090fe2001c24484b30999001e5bb800b16e62de411285d7000e2dc40018b75036e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4084008004000004080002000000000000000008000000010000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4084008004000004080002000000000000000008000000010000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4084008004000004080002000000000000000008000000010000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 87, 157, 175, 182, 206, 219, 230, 235, 242] 0x4084008004000004080002000000000000000008000000010000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
