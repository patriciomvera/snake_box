import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x152874)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1be17c2781f) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d234464889)) (.fork (leaf 0xf61d439833) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1d21a433865) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235462855)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2bf)) (leaf 0x1722d44c839)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ea1d439865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c632c61883)) (.fork (leaf 0xda1ac3284d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23a472869)) (.fork (leaf 0x14227c4e891) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2b44688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x15222414809)) (.fork (leaf 0x1622b448831) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x185703604)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619431823) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a23346284d)) (.fork (leaf 0x1e61cc31833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722a453889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822fc5789f)) (.fork (leaf 0xf61bc3582b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4b88f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1ee3646b897)) (.fork (leaf 0x19224444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x101153) (leaf 0x72064)) (.fork (leaf 0x1622bc56891) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee1bc33827) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da394628a5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c66891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844e821) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x154878)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xe619c32863) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1aa2744c895) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x107145) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822f45689d)) (.fork (leaf 0xf21a432829) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x12622c41803) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214426811) (leaf 0x5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea394718a5)) (.fork (leaf 0x1b62744d893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xea1942a835) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1942682d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f891) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235464859)) (.fork (leaf 0x15e2444788b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea1541a815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x18c7112ae)) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846c8a1)) (.fork (leaf 0x13225c4a889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de344678cb)) (.fork (leaf 0xf21d439865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15623c45883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c457891) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422744a88d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e234467851)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023f4768dd)) (.fork (leaf 0x17e2c45782f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x19231c62889)) (.fork (leaf 0x1021c437851) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4688b1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16228448889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x153876)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1021842e851) (leaf 0xba15426845))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746a89d)) (.fork (leaf 0x16a2744a893) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b633c668cb)) (.fork (leaf 0xf61dc39853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d21a433829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744a81d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f460881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21d432835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1aa334628c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844f899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xda1341680d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x188f0a2ac)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1c61ac33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12581a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf61ac2582b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e43a859) (leaf 0x128820))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4768d1)) (.fork (leaf 0x16629c51883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a224447889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x109159) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2d459835) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15587a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xd619431843) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61ec39853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xda1ac3182b) (leaf 0x11b806))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x18624c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x4f01e)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1762744d81b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21dc39837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca35462845)) (.fork (leaf 0xe21bc3584f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422744c821) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x15e27c4788b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b7)) (leaf 0x1822e45a899)) (.fork (leaf 0x1ca1b432825) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b435865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2444688b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45d89d)) (.fork (leaf 0xe21a433865) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de3a473867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12e25449883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x720dc1a833)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a6ed2a4)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x1021842f851) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x16a2644a893) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xea1cc31853) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d21e434867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a2544681d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3646a855)) (.fork (leaf 0x104a07) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f478881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2f45d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e639c718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ea1d439835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b45288d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1da1b435865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1d239454869)) (.fork (leaf 0x1c22844f89d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1568fc)) (leaf 0x1722dc5a899)) (.fork (leaf 0xd619c31843) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e27c4b893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3446684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622a452889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf61ac3182b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4b81f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19226444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x7506a)) (.fork (leaf 0x1622bc56831) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xde19c23827) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea39462865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c629451883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x14224447889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x15a29416825)) (.fork (leaf 0x1722d459835) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xce19431823) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a23346584d)) (.fork (leaf 0x1e61ec39863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d21a432849) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ce1a433827) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62744d88b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ea1d432835) (leaf 0x12789e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1da1b42682d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23bc738af)) (.fork (leaf 0x1822844e899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b23544c859)) (.fork (leaf 0x19e27c4888f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762dc598a3) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2b3)) (leaf 0x1722dc4c839)) (.fork (leaf 0xd219422825) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644b889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c6584f)) (.fork (leaf 0xf21d439835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023045e8b1)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d239c54869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1962ac45883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c457831) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ba2844e895) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e234466891)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622bc4782f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b232463889)) (.fork (leaf 0x1021c436851) (leaf 0xce595242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a22c448889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc598a7) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17def42a6)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b63346588b)) (.fork (leaf 0xee1cc31853) (leaf 0x123896))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d21c434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2744681d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3544a855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c460881)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17e2ec5989b)) (.fork (leaf 0xee1bc34867) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da394718c5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d432855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762d459893) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1578fe)) (leaf 0x1822e45b899)) (.fork (leaf 0xe619c31823) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19623445883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c457891) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c234467851)) (.fork (leaf 0x1021e42c839) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2c45788f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x121812))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c62cc51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16224446889) (leaf 0x130830))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x184f022aa)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1c61ac32863) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2644b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3346584d)) (.fork (leaf 0xe618c29833) (leaf 0x124898))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15229c52889) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde1ac3184b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1be3646b897)) (.fork (leaf 0x13224444809) (leaf 0x12b826))) (.fork (.fork (leaf 0xe615429813) (leaf 0x5b036)) (.fork (leaf 0x1622bc568a9) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ce19c31827) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1dc39837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844e891) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63746d89b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2bb)) (leaf 0x1722d454839)) (.fork (leaf 0x1ca19422825) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce39471863)) (.fork (leaf 0x1b22644a889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be33c6588f)) (.fork (leaf 0xea1cc32855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19631461883)) (.fork (leaf 0xe21b43582d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2744688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12222408809)) (.fork (leaf 0x1822c456891) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd219c32849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba3646a855)) (.fork (leaf 0xf61cc3583b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d232462889)) (.fork (leaf 0xee1d439853) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x13625c49883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2e45b837) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1528f4)) (leaf 0x16e2cc53897)) (.fork (leaf 0x10aa13) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d236464889)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2b452825) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d21c434867) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3646a895)) (.fork (leaf 0x102a03) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47c881)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x63e)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e639471863)) (.fork (leaf 0x1b22e44c889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc2a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1da2b45588d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1ac3282d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1d239464869)) (.fork (leaf 0x1822844f89d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x19222424809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(finish h)⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15687c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac33863) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3446684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf61ac3184b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1d239c728c9)) (.fork (leaf 0x17e2844f897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be35c63897)) (.fork (leaf 0x15226444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x108153) (leaf 0x73066)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da39462865)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1de1bc35867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14e29451883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f636c6589b)) (.fork (leaf 0x12223c46889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62ec59893) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1548f8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xce19431843) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b633c6584b)) (.fork (leaf 0xf61cc31853) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21e434865) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14622c41803) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea39471865)) (.fork (leaf 0x1762744d88b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0x12781e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1da2b44682d) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c48821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646a899)) (.fork (leaf 0x15e27c4888f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62d459893) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x18ff1862e)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1c61cc35863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x202384688a1)) (.fork (leaf 0x1422644b889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21d439855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023045f8bd)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19623c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc48831) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x17a2844e895) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2023f4768bd)) (.fork (leaf 0x1de2c45788f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a232463889)) (.fork (leaf 0x1021c436869) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a228448889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1538f6)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1021842c851) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x123816))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe21a432829) (leaf 0x11a804))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021fc3783f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023e460881)) (.fork (leaf 0x1de2fc5782f) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21d42a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1622b44682d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2744680d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762d4598a3) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x15787e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619c31843) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12589a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e25c4781f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623445883) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc54831) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422744d895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c234467891)) (.fork (leaf 0x1021e434859) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1622bc5382f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde19c2782f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c629c51883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x14224446889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2e45a895) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619431823) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16e2644b893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e61ec39833) (leaf 0x124818))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xf61b43582b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x18628c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5602c)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1ce1dc33863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x17627c4d893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19e324638c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1822844e891) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6589b)) (.fork (leaf 0x19e27c4788b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762dc59833) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2b9)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ca1d432845) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d439835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762b45582b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x18e31461883)) (.fork (leaf 0xe21b43584d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23a472869)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x18620c21803)) (.fork (leaf 0x1622b454831) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xf21a433865) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1422744681d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1de2bc558a7) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b232462889)) (.fork (leaf 0xf61dc3a873) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16625449883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2e45b897) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17aeee2a4)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1021842e859) (leaf 0x20230440841))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61d439863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e638c59873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1d21a433849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b23544a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f470881)) (.fork (leaf 0x15e29c4782f) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e639c718a3)) (.fork (leaf 0x13e2744d893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21d432855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622b45282d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4e821) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2d459893) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1887092ac)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619c31823) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd618c2582b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4781f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1922a444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb215429845) (leaf 0x79072)) (.fork (leaf 0x1822c4578a9) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e43b839) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622bc5388f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4768e9)) (.fork (leaf 0x15629c51883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16224447889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xea1941a825)) (.fork (leaf 0x16a2cc52835) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x181efc2a8)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe61ac32863) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da334658c5)) (.fork (leaf 0xf61cc29833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21a432829) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14624c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x87)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xee1bc33863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21bc35867) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1c22844e899) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc59893) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2b5)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22644b889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de33c658c7)) (.fork (leaf 0xfa1d439865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12620c09803)) (.fork (leaf 0x1822c4568a9) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422744a81d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2c45782f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d232463889)) (.fork (leaf 0x1021c434851) (leaf 0xced96242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc59897) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 2 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e6f52a6)) (leaf 0x16e29c4b837)) (.fork (leaf 0xd619c32863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2744c895) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x102145) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1822f45a89d)) (.fork (leaf 0xf21a432849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x20220438861) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238460881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xde1a433827) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da39471865)) (.fork (leaf 0x1762744d893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1d42a835) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2b45288d) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ca31461845)) (.fork (leaf 0xfa1b43284d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f891) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23646a899)) (.fork (leaf 0x13e2444788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x18bf102ae)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe61ac31843) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3344684d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13623c45883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c457831) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17a2744d81d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e234467891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1de2fc588af) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ae33c63847)) (.fork (leaf 0x108a0f) (leaf 0x121892))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1a224446889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ea2e45a835) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1857032aa)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe619431843) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be36c6b85f)) (.fork (leaf 0x16e27c4c897) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x19a32c4684d)) (.fork (leaf 0x1e61cc31853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde1ac3182b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227c4d897) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b235c63897)) (.fork (leaf 0x15224444809) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x6a054)) (.fork (leaf 0x1822c4578ad) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc33847) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b472865)) (.fork (leaf 0x17627c4d88b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1cc33837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227448821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1422741081d)) (.fork (leaf 0x1e62dc59893) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2bd)) (leaf 0x1f22e45a899)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1722844c889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc32835) (leaf 0x12681c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x19631c61883)) (.fork (leaf 0xfa1b435865) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4e899) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1322240c809)) (.fork (leaf 0x1e22c456891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd219c32829) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de39c71867)) (.fork (leaf 0x17a2844e81d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235462895)) (.fork (leaf 0x1f61ec3986b) (leaf 0x129822))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2bc5588f) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b234464889)) (.fork (leaf 0xf61d439853) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16625c49883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722dc53897) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfa46d9454987d236c228ec3e91b5d10062008da88a2310046d3450788023692282c4011b4513e62008da0880b10146c544f7880a362227ac4051b0d13ce2028d8489e310146c144ef801635ea276c4351a4913ae21a8d22899f10d469044c5886a347a25cc1bf1a0510362068cf2894b103467844138826339221cc41319c5100e66a84390806331a24cc43919850c2e18588d91741124e4f38c7713d512365028a1913d511ee5d18b4511da2a4223cc333096911de5a28b0888eb28644f244718f3230e43cb446f8cc62d9443944698e1a1e5a232c6cf0da22eca22bc8d315462412226c3890c1a180221bc0f71731105674980011d29102e041807880670d5c019835e881333ec67e808f8c2e023c5cf44059afe0e7c6c044019b3a367c0a9c7190e362e740a98ba287fb36345f28d8e87d336ac1d18dac87cf35ac6b48bdf1a7d039e6a980dd1aa9002e0058d651aa635540e1800b080e10d46b280e71a2a349469b800b086a06fc6b280e71ace352c6a68d3f1a66348c2268d12838734a45ee8d2a81cf35546a98d0b17aa3432005c45701ce10d469384071a321054684840d19f2070c1f483fd080210141f3800b208240fc644400b8016325a1f3c3e7194910162048cae8803101465e43fd880233321f4c3e919b9070e2058cea81cf10d420381bf081a104c69d8d3d1a5234ac6928d151a2e342c6868d0519e63394073840307fa33146638cc1196a070c65940e799aa333c66880e7086d115e21a8407037e353c6a88d3f087634dc6928d17089b340c67d8bcf19f910ee69f8d2917b234aa21cc43919620df4659443987fa32d221bc6a9173110d668d83a11a39101e0df84151a0d06fe21a8437080e100c1fe8cd719b233446628cc7198232d40df8cb2886f104c6734435881a33d220ac4150826102c6744415881a33da209ccdf00063382206cced071233ba205c3e9080e336a1f4c40107d2332a200c405080232ea202c409080a32b2204c409081640fc81e8c868817002c64a440987ce328a203c3e9080633221f4c40107d232e2200c405080232aa202c405080e40f481d8c84880f002c649440587ce3282201c3e907fa32da1f4c40107d232a2200c401080640ec81c8c828807002c648440187ce327a1fec3e9194e0ff42009037206a31fa200c00b19190ff61f38c9a87d30fa41fe9039206e32021fec00b191d0fa664e83e7972a3262005cb91191500260048c2d00150f060048c2b00150ede0048c2900150ed60048c2700150ece0048c1b0015001e0048c07001500160028bc3000d0e8e0028bc1000d0e860028bbf000d000e0028bbd000d00060008bbb00050e7e0008bb900050e260008bb700050df60008bb500050dde5cb8b93175d0dd65ca8b9117590dce5c98b9717550dc65c88b9517510db60058b8100110d965be800a86a72dec005435196ea002a1a7cb7100150d2e5b6800a86932dac005434195da002a197caeb00150cb6574800a865728cc00543299462002a193ca2f00150c96515800a8647240c003432191fe001a18fc8fd000d0c7647d8006863723e4003431991ee001a18ac8f5000d0c464798006861f23c4003430d9182000a17bc8bf00050bce45e800285e322ec00142ef916e002a176c8b300150bae396800685d31cac00342e58e52001a171c725000d0b86391800685bf1c8400342db8e3e001a167c71d000d0b2e375800285931ba400142c58dce000a161c643000d0af63208006856318f400342a98c76001a151c639000d0a1631b8006850718d400342738c66001a136c631000d09762ff8002849f17f4001424d8bf6000a120c5f9000508c62fa8006845b17cc00342298be2001a110c5ef000d087e2f68006843b17ac003421b8bd2001a10cc5e7000d07fe2f2800683db178c00341eb8b6a000a0edc5b3000507462d88002839316bc00141c58b5a000a0e1c5ab000506fe2d48002837b001c2d380048327001c2d280048323001c2d18004831f001c2d080048313001c2cf80048307001c2ce800482ff000c2cd800082cf000c2cc800082cb000c2cb800082c7000c2ca800082c3000c2c9800082bf000c2c8800082bb162c004415b8b1200220acc56b0011055e2b4800882ab13dc004414789e200220a1c40b001104f62048008824b0cbc0024123865a0012090c32b00090476194800482370c9c002410f864a0012085c323000903fe190800481e30c7c00240ef863a001206ac2f3000103461788000819b0bbc00040cb85da0002055c2eb000102a61748000814f059c00240a582ca0012051c163000902860b08004813f057c002409d82ba001204dc15b0009024e0ac800480ef055c002407582aa0012039c125000101c6091800080df0484000406d81560012034c0a90009019e053800480cb0294002406381460012030c09f0009017e04e800480bb026c002405b80ee000202cc0750001015e039800080ab01c4000404d80de0002025c06d0001012603480048067018c002402f80c20012016c05f000900ae02c8004805300b4000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x104e2018d2e881b100c25c8d348807133c4f089e3081a104c4ef840293c7102468049e1931234424efcccf0bc233424e3ce85000e3a1a4e1cebf000a3b024dfcecd12263b3a365cf75143e3dca26acfd709aa3f622a0c54120061514800454197421b2c801854120011b2e3658ba6937b408c1e0902489db40ac004902c89d712e469c84ed1312101c68a44b989d626f420484b8937b2624689417d9b7236ec0be8ba4935b3ac44778eb2934f098c11c8997811627ec5cf498f84a22e724c6c373121e27924c5cb9d0e2e228c40d49899a16026468649859ad235ac36f86d906ed260e77e8f0f1e223c0c7828ef7182e3bba4c0c37707420dd24bfc41905fe112a4bdc8c1174d25ae46a899692c31c343ca495b92de2eca4aac94d12ae1754496837712ce2eca496c96512d60dda48fc1530132203c12844839f76120c7de49198f260b6c1188376922f2e845368c6b14dd240e5cc8285057a1aca480c1e917610b6e3c782db0f2523fe1cc838f06e923f645787110f1d23ee5ce8149108923e65848ba684b7096c5ce4479974a137c23c45418a8223de2a28ba08a5314a45d348f59732198c45386b091e705e426581b28a8b2c942a28ba691e32e6435a888711bf1b041bb44bb84be09841328375071612ec5d848d983e207cc1b848bf86be00cc5d084490882048c45f48c1964228dc58948bf81420dd2078c0f106e922f65d882cd04be095a45dc8ed135d22de5d284cb02ea12b245acbd1047522ce13081330479227e2cc8375007a036244bc54b04ca08e244ac14f04a112ee25d838d06bd22460f9807888fb2e84261841908810c9e23e847f06e90bbe19382ef06a22eca05cc0b701720dc2447c431085e0dc2446cb9f132631ac4ca488797321ad413986b090eb160c1ac485385423014439484f931e2e7a426ca69174118de4d786371349211613082588dbb094412b80930db7098c1ba46d78db61b745d946d5954a2a8454f8aa306ee1b5436b8bb2907f3eec5538fbc907727b462689ee906708dc5e6823a903b2e942598c150959163e2c784ac90232d9433389e4901b182c349471d91061c722bfc57f0afa195c4418733115621aa404c7d70faa201e4858372900b242c4f3468391061a0a365d00120061b2c5948b9e90072e8c26f84b08ffb272c4e283768d071ccc32588a70d051fc62a883cc8fdf20cc5d947e595522abc5d946738ce61af23dfcdf31c111ef671e82671c7d1cc639885e68f7330dc35d47b7935e31044d440fb81f62e623c5c73310e11dfe5d2842309be1d6a3bbc997173d1dce31385e28ebb2b843ae4771882e18ca31ac8ed15ba18d23b7cba508461db6270875a8ed726bc62189ac8e3f280438f4769952a31bc54c475f8dee1bba3aecba50956307c257475b89562e923accfeb076a3fb23abc70d06ed18de14286368eab23ac548474f921227b23a1cfbb1f7a2acc55a837681fb03f45cc472d943a178a395c411174103de5cc8bd301ed18b65868c671625026604c862d17311ca678f8f3087673dfc1d98f808e37403438d4727983214aa392c81d17391c8e20b85248e43195c5b2886c8e3f195c5b2890913d11c762be857f0c961ccc31746a98d52405a38dc6a920291c665508a9f17651c0e32686948be31cc438985f08df7104437146f58a5a2fec29146f1952e2e8a376c6b7186a1ae2375cba3152631f454b46ad968a1ab2346c68d1739191e32386008dd3150c0fa85288dcf23844d646e58f961bba371cba70abe18ca342cb510d091b8632b8b6513d51b4e399889b0f3e1e5a368c79f0f462eca366cfbb09023ef2365d0010aa6400a364c95718722552356c8ed13491aa680883b720251a9638b8a908cf719ec5cc46438b02280448486428cf32e642ef86788d471f8c3f083728d4316e4584468d968e1a1638b88128d0721ac63388708cf71ac462286b28cf32e64453864b0d6119d63ef87dd06e519c632886928cdb242431846498e220dca322ca191359190e3268a2113d119063c78c590f2118fe4ae895f176518f615e83768c772cf45a18bb28c73239c4a64633974e07d4319463786460dda31ac94f18e625322d3c5a7173d18ce29f852a8c6328644f7462f914e21aa30bc7d9174d15be1db856e813302643178b9c8bff105c20e847b174d149e2938ba68bfb103c25845fb866a0cc41b845f99742110422480a108fa0dd22d1c3390b4517de27084e30f1d17d64d28315135517ce5ce8b49102517c61cf87d10dea1bba2f7c15108d517b65938b0a8bd71c541b945e98f6e1ef42d245e78e261e3a2f2c8eb1349178e4d68c711355173e1068b9c8b97254463789548b832c345d345b9948a291c1b945b592c2256c1bb45b3968a2e9a2d8c4230b5f157c29145ad9426286c5d945ab8ac62d545ce45a5936a16922d4c9f913e62eca2d3c58b132616964dc83768b470cdc1b845a1973a157c2cfc09704a116763898a470ddd166e3cc8c550f2510ce2118ba3082e10cc5d08b390b251666080810306e9165e60087f28b2b2cec593852a8b2723545518a6a8b232e7412d8beb04ad163e20e8a431741162e5cf898f063a264a2c4c7110e262e742af8ba28b0b0e741cd83708b070dfc1c283748af340cc8214415882a3a7a2b9c4151d3915b620a8e9a8ad7105474c4569882a3a5a1f4c3e91b6d159e1f48db48ac3)) (q (ReplayFast.packedGroup 6 0x270c76149bf937e3b4220ace750829131673984c4894b39c425249c79cda12622b4cad10ad2271c7358a071cf5271e4e38e8895a33954567ce41147b38ac4efce15137b381c4c4cdf10a3b377427cc17d1b9513c66b7842882fb1d640be851d09f236446b684f082fb05f46de47599aae15e66968d40881333042044573997e1022276c57309da26f481444ed89da40c22b9c5790ae626f4813457389da40ba26ac5731fd213547ef45738eb23fca2b6c56d1fce13547ee456d8eb23fc22b5c56b0d963df22b5c3b31f1115862b086cb1ef515861d98f868a9315242b089ad1d7915864e18eca8a9326fc76c45078a0e15244d68eba8a93270c7644507937e3b5a282c5050a0e26b475c450793863b1a282c9bf1da913ce2798505135a3ada282c9c31d8913ce4df8ed2882b10542798a071d0513ce4e38e90898b15cc2628a071d0113164e38e8e894b15b42528a071cfd12964e38e8c893315ac24c8a071cf912664e38e8a887310e42b080b51b2a141a21cc17d1b8110a621485490a0a13cc6c9442982fa36fa204c4c51312102425284390932277a20ec4291746107451e8ba092b73f842718fe292ab3da47b389551ece0fd47b4495593fa2e7a25dc26309750bd64108825104e208c4aa88e306ee17544a8892d12b503c6000835f006603c417a48c38a7e155458745638abe158c45d8ba28dbb1b745ce48918712025c4484127873e06040a581268c0f000448788e9118518061c486070c0125863ce896080f30e24040807893c3229c4f04ab1871202bc04b8078916b098409988b511651d7e1cf875e91830e24448484591822e9a36bcb9d028a211236aca9f15421b5c36a480d8c9e20322ffc3890c8d17be5a28ba316922d2c2f78b9c8b9f103c2ff4251973a118c233825086770cec23a4523968a2e9c5a98b510b9e148a22bc00508ad2abe5d38b23147e2c2a2cec39f0b3916c62d88ba6895712ac5d2444d8cce1f342264aad8d2a30f434d40fb83662f8c0da40f781ee03ea2f8ca470be102b61d080ac8a5714ac5d34aab8a462e9a296c52d174d11ae2358ba29037206c5ce4817902e2e7240cc8191739205640a8b9c9173001c45c43cd879a2e7a54dc00111850ed61da8af294d729ac5d04a9395262e8a54cca9b17452a5654a8ba2876f0edc5ae4905800a2412548ca911745161e54c8ba287830f042c34995932a2e7a4c8c991173d2aa600082f49327264c5cf444188822e8254bc39f024d0f2e1e58b9e879f0f3c5cf43d187a22e7a1eac3d5173d0f4e1e98b9e8e5f0e8c3974a8f871201e2546c37d006111262248ba0887f10fc5d04445888a2e82221c4431741111e2238ba088db11b45d1447388e62e8a0b4c3a302d101ae001806a896712cc5d244ad895a2e92258c4b1174912be2578ba48ddf0e7c377425584aa2e7212bc2571739094e1298b9c85cf001c173425984b22e7225ac4b5174929b65368ba094df29bc5d04a7194e22e82544c3c116ed2a065868ba694fb2c445d3400980122dfa533cb09174d28d65338ba08d772c4c5d346b9961e2e9a35bcb0b174d03d607a8b9881e703cc5cc45258a4a2e9a35ac6b717311ace1c486008d631aec5cc46658d622e622c6c6b9173113d63598b98899f1ad45cc44138012163205ac4f5016a35cc1f38d691ad635d43638d551ab2350c2098d290cb234aa0e1cd290cca34aa05aca35099e35546a981c3099e354c51a80b50826351469684c513121024252843913be126465f8bc71981070e69f8d430386104a05acd29016a34aa53cc1ef14eb0b4c15047fd9e8a1ff47a34a7390d231744364a6993f6195c2494a65867a0cfc1b84a63974e2d1c3ec88f894bf21f430a869694b7279463a89ea8deb2e9425984b116d21bd252ccded0f4a37ba528c41b06e103e607c8b9888d31e742344a4f8b360b6c3d083769497273c4e98bb293bf277c66944cf899e35722a0c541200d290e2a09004946b133c6af4409881233fa4c4c9891a1d28ce01f804906b128c6131826106ea0c0c25d835e945f3c0c1c38f04905338f44148e3e945b2e9426184e3081e12ca515cf4513763d1a511c097143a2e6250fca01100a279c486837285e7279c179884e942f0d5c0878358941f244c4f34a0b8f66079c1bb8a09800a0dd2503ce79115639da502ce4b1c9a38f471f8e31180638a24b1cf0312c63c12409c8131739278e453886693c3198c43346f592262792271cadf09c62e8a34fc35f178a0d6a335cba5084e16de27084aa87f30fe424945af829e228c5ce44ab8966304c25544ef8b5227aa275cba1060e154422044b9936e26cc5d9443b8b5e2e9a21acb9d0c5617ca107c211041e0dc2203c62b0d61101637a8ba688031c5c3c743fd827620ca1f4c13b056a06c20dfc3df13762e7a073cba1082e130422040db86fa16da005c3fd13c20fa4200840d1b36101427584b9001606fc20384351af635a46be8d290876036c6958d6b0cd633f206dcd031a2e039c6958d291ad635a46858d0d01b61a7c5cc40e79a4a344c6918d391a96039c6b044b9897234cc27783e71a8d13ae27783e709d6352c6b1800b1af927860be8dc487fb37646eb89e107fa37224f0c40d1b2e14442b384f782fa370a206c4f713c2133c6b1840d09d635324f0cd79099e35746a98d551aee35ac5f08d68899f10346a48d470876) (q (ReplayFast.packedGroup 6 0x161c174879699d726e431089aa99d33e747d7482788021c5c4134ce79bda1ecc6f74ce59c26386a671cb9d0e161e5c172872499c32e74385881b05ca1e5a66fc1390469337671e88351c7d336e16182a91325336609c844699af206416f881285631ddc158884e9193232454d4cd5840a081c1b84cd383f207ec1b84cd1812a02b2667c95118da254a666cded0f5637ba665cba31f561b345958fb31f863282664cb450aca2e8a663c62313560b0c40c4cc5935e0a144d24435969218ac21a82df1031209e10c8796904320844134cc38bbe2e62481c9031325330646b86ff154a28d265fcb9d104630a265ec6ef06e532ee1bb85a511c226c2413c827176532e679e8f4e80f701ec5474cb7831e060c10d8918996b3a841848ea29967137c25a4cb191c226bc1908956995f32a42d289aa995b16d41bb8cab91c2255a654cc430c46325a653cfa1194b3ecc7e14ca3837e0dd2650c6cb0ada1aa452184f70e36159a64fc82506ed327670d8e30971b2e345d24c9b8c1a1aca31ec2850c46158c5ce45f5973218ac4d585f50c7a1ad264cc8250c46206264acb99144a325264bc5a506ee23844d74c95973218ac2ef86649927182435945bb8b76036a648cb9d0e16208c40d42e185d60b8440d4c8f8d6231042674c8d8b8a1b0434c4c8b974a05e4644cba509862072643cb990d7e188435a4c85974e07f4641c5430a4932065cf88d71672213a63fc6270d6531d650685c918e71854449869298df174c3c98229099d31ae5ce87170c562d444094c5b9106307a47bc2fd06e115562aa88f698b325c44b68bb2975f2ebc5ce4c4590f61e2a61cc4e3095d0c261858309173d30de4fa8a030e3130ce27184e91299233e4678606985b132c020835697d309545f4825698570dcc5f080da98531c3c40d4c2790f6307e39988729837138c2574b918a7a2e423b6c1710ed9305627184df1299303e46a8a34905f10745ef482b8b6a20bc4154c0d8e8205e44334c0790ce316c4364c058c3e1afc35e4c0195ba10025f8c4cb02722fc40bd81b097e3132c09c82fd17ba06c25f6c5bf01b52f9615c82a510d92f8639f873d06e52f7e3a084ac97bb05d41b84bdb8daa2ea42e18aac97b32e845d98719158e29b246dc8c711b62a6a5eacad70f461e4a5e7c89d115a1c625e6c887099e08b45d447698ed22e8a5e3c2d105410c464a68951062224625e2c7390e6e0dca5e1c8ab013219925e0c12d029b053454b4bbf825a05ac54b4bbd86b2302c1ae4bbb8e6e1d7a5dcca6f063e21325dbca3914760dca5dac8cb15352ebe30f8825175b1c9462b8818971f28e45c745458a8a14f435c4bab86e223640934ba995462a941bb4b9b883a103c2118ba1172f2c8c35b4b9591560b4443641d783ae00fc07d4b938a862e462a286b6971f23343034b8d895a2fc425a4a51883229425c5cba10272134418384eb183a10fa5c4c2fb15512e1e5d38543040614a25c2cb9f0a8602141e646e98dd22e9a5c1caab17030834105837096ff00e449342c185560b044364b7d89a204e40d78bed03612dee0dc81d303ae0dd2495c08d0799249e18384d106ad154e493892b109915162a2855317412de601f81d703692dde15a812d0361163e51b858f09822e825bac037030e2a325b9c65b0d652dc651f8a4106e520ae31f882b0b692dbe4fe83f5173d0bde17b830d15212db65cf89f7109d2dae399887b10dd2d9e39f866910cd2d762608ba5081e11e25adc4c1066612c25accf271e752d5e7938f3695bf3c1c78c4ad19dbe3bca4e3cedf1df126fe4e389be959f390c72b4a3d9c863972505c8bd1c59281e70b8e2c93bf385c719451d8a3a38220bec17d1bc9270e6e68de4935b05f46ef45699b9a377a279c499140e3c2224cc49913863bd224cc9ad093213cc2b48ea8935b26b47704499937a12645688e6e937b26245678e589313260451e8e44930322f44ef8e2e917b22f44de8e18917b14744c48e0a8bf72fec29d8b9d0a6a22f228ec4f90a3a37d227cc17d09f23782205c38900261614205417d89e205f46e74031801e00341be80530bf600c23acc39912d225cc1c789808dcb1eac0ef8a0a8c8f1cfc453865f10cd15e639e8a3b073e1c4c37c86e48a8318241c487d30c4e191a201c40315bd10a62018d5908521d646b844f1880613c42bc8d5a89ab13542a046cb8d9615025a5cfb91f912d067db8fc896773ee47e34b2b9f6e3f1a594cf951f4d2c967ca8fa4963f3d8c2b54b199e863d52589cf411ea92c467a18f52961f3d047a94b0d9e3e3cca582cf211e612bf677f8f1295eb3c047894af39dfe3c52578cf011e292bbe2a48eea882b398c20a4aed9cca1052575ce3b1c9d2ba671c8e4e95cf38ec7284ae59c22388a005c00b1c012b860058dfe95bf3564278440395be100c6984adf9a5a3512276d01b09d9159e80c84ec8a23406c80f44f7a032407a05ac0b51bd110e605a8de6801702d40058dea881b10e46e840b595be13dc2b38511016a10346cc4adf88723752569c4391ba513b680e84ec8d53403c35445419ffa1502521cff9148513567ea84d48d973f4c26a456d9f9e15b22b5cf710ad515867b7856087673db41d986cb1ef10ece1d98f84940f3bc44e1c9ad1db9152675785488a0f3ab428345059d5614124dfcea709e526b62b489bf13863a944d68eb49387) (ReplayFast.packedGroup 6 0x2a5c6be815318aa16bc5ce83730c52204a5b6c08d011e2db26f9c0f317ae03d26f8c099134905360c0814c9bab19a46ea4deb943226926f4cb491629379e48788e71535379630588cd06e537865808a72910305d4265830106ea22045394ddf921e33da6eac16302be37526eec8a5102531562d78b66989f313c5d04a9597462a6462a8a9487730ee45cf8b6914d1376643e86150d25373e2658dce9baf2b0c001837494632ef401e8a309bab21ec5e288689ba71f3c5938b14989f29ac6278a709ba31f645a38b149b9f01040d84875866621d2185c30b01cd373609882349b63000c1bb45f38236048434f43b98cae36c425084cb077215f45b485030a2a146c1cf85f31b861f8c6504dcb97420c1c45f4dc791d62a6a6e2cb23162917ce44185f29b8711d450c8dc1922226326d8c4cb16d214546d84635943218d26d8cdb11226195c23a4dbf973a09645e982549b7b04b46ddc2b5046936e632b8a0113cd17ce09682b9152e17cc11a4db787e630b26dac131088136ce1f98d9e9b6305d425845f380e601bc01781b700ee17ca6d3cadd08f522ee50c88ba8c5f1ccc31745f380de0dd408d8125088601bc0a98b230f9e369c58a8a37174616bc0a785f3173a18a45b38b7087730ee42654daf8cc62e621dccb69077228043364dad91462d9a6d3cb49168a369a6d5ca371b532d1458a4881857222025b5c8a316d5369e5d18d7d17392206096802e877315f45b485030a2a142c28d83b916d2195c19d43bd90f622040d943b987720ef41af803302420dd4445c65711161f3c3ec8b9d025609840a0823b152e1d046c482b910d5222e0ba8129152e024c539887d111608ea6d2ceef1e163c344b18edb15a1368e32e8c7e9b432e9c66486b899f72d1c53348a1914233ea0f3cded1bde077c0f3837491bf1afc46f4d9f860e13041ab4d9d836202740d94c3f9732133c61f858c9b37242450089e89b3308d404f82389b2f0c041af4d958bbe133a6c9c105020e2ec26c8c8a7184d1c8e5d3853d0e45363e5d084c109d5363603480630465362e09c803902ee06c2350cba7168e1a825c3cba71b1610c45c3888e9b172e9c2a1852b0a5a08042c24b878b0a2e1a6c4c8ab114609626c3c35518260d726c2c543079933de510866313c918be331862e99970e8c1bb4bb596e22ed261ecb9f187a2642650c65716ca29ca2b9cca10ae633da650cba10ae63ed45a58d5719412c7e325887095a715cc66549bf8ae632824aac955163d0ece4aa83b292b7256c5694989996a26fa282ccb50a0910264ad840913123972283ccb50a0d2bbe65a8aee8873256c21c440d92b610320bec40912b605f205ac95b016912664ad8cb508121262505c95b0812282a4c0c95b08122602279c40912b632d42798f18935b10244ad89ac937b256c20489bc9a7710244ad89891cad14764ad84090a3913e64ad840909f113c64ad840909e10f9e4ad840907cd22f64ad8409117a38ca572c00b15c91b2e2b986ca89ab15cc26a456d8ae615b2594cd3b16512c9669d8b248ac325542b0456b92aa3d942b54d839a763e426c0cd3b1f2535fe327865306e535f60a78a96805f06c401781b69af72e8c0a882589af305e45d24d77831606341b84bf389622fcc25a48f18f7a392a420cb99031e174c478483d908220f41bb4d7597460ddc5d488e30de135ce3ea87d711462e8c38b82f706e62f840ed84009ae30aac0bc81b0919323a44644c69932231a44c94b7d80820ad45be4d6f9e061d647824d1793f6345a6b6c5df15ba25326b3c8ab11462e740fa85909acb38f413f8e3e9ac72e7c0468551079535865d387d91692299a6afcb9d168e1c5c40d4d5d9ad61b1c6b44d5b975228dc3b44799914e1e626acca37175229ba6abcfc31f8a20fc7d58fae9aa33eec5618fbc9a9f132c0bc8d4d895a30842574d4b96de27b26a4c38107062ec26a3ca1913e1351618583c9011e213a6a1cba5099605c42584d41810e098c11e44298aa210a269ec6a914861c6c69c4c5f902a317c4094ae1954e12245d1400b92b62b840058ddb03b1002e21c800a9a772e947c5841d1f19256e6c6813b1b1d15ce4ad8ba4881315cc02284089a7340842764d378cba18943594d3582f234ce26f84b69a6329646e44d2f806a130c696c13903612b1638587ab0f2d2b0e5628ac306ed349e6b581091ad10c6618c85868cc319743308372993332645ce4d2580a6347a691c31d061e26ba690cb4916aa14b268fc035151934765b789ec991b1ad40ff866498771b042e28c8d18761a5268dc6c30d8a2eca68ccb9f0616345e30a884e987b30f43bb4d1586420c6c4c84d1397320ddc2ea88f08c3f2e6435f861f0d6928464768a9c862f0c5c55443f587ea28445cf4d1180722a32687c12507ca0dd2348c22d04421a42686cb990c5619ea685c79d0e1a1e4218cc3191521240e298852e85470a8c4814d09974a05e4683c4c3095934163ce870b0f31340e05283749a031e74385847099ff1e741bb4cfd934a32c44d7828506ed33ee3cf879299f318ac4d24cf79f6a2d2c6508fc31f8a1b347d48fae8853023466f42a3854609b427a44039c7a20c471f43e788060f9c2144cf59dc63bda3ddcded0f7637ba679cfbb158a3ef20eccded03b237ba678c5d706ed331e6638b9c99df16943db85e311ca18841bb4ced8e1a)))) (q (q (ReplayFast.packedGroup 6 0x3ba624a840a8ee31dc45d3465b8cb6197c1b94ee78c161aca770c37508e6022c76fc0631cea01740564edd9b92270c6fb8df903b2376c2b44ed9973e27f44c94dfd8bbe37f25e3c1ef178d3b5e32588729dab08ec72080a30b053b4e02280da9da3023411a4eb591aa30f274cc5a506ee23944d74dfd915e1002686cb99144a3432601ca1d13c92f465cf83d317a20f52575c54f07812b9e5758ae71c7a38fc71a8e291806389a6c0c2a7181f07f41504bcf96d221aa398cadd0e61070e5cc8d5303860f9a594c22d043616323a2cba10f461e7c3a2879d0b520ddc55e8c0e964b2e645e78bcc90a7214c434495592aa2ca22b5c56b165114162b58b24894b12942824439887237ea65ac0b51bf92ca66c08b288a9336047d145078a0e32d42a48eec9b43141c7744b558a0e3b9a2b0cf610ac115965aa8565173935ee0c48e988773319c1dc46db80421b6a5dac1671769356e6ad8ba29ab335645d04ced99da2e8a6a7c60d1b4534965068eb492572e7c2a8892a861723341854ccb8abe368258fc8a7163d2f065a48b9d168a33246bd484183122102483c0b11a49232648388c896eb353c5d24435886a2e72467ca39119d1db63b68ba496e71f343068b7296b705ac5e04b0b974e2c8451b8b0a8b272d6c5d2449786722dd2215c5931741102e006840a82df01440b7431788560c5a242c96911fe25cc66544839f763ef424184848903125c240414d884e0532634cc69173d2fce5f98ba49d9f1f1c302861b0d653b363e686190c0a2dca5aecb5d1749270e4ad89c29d9727ec32689ea9d1f1f1c7474e939d262e7262fcc5f17393b260a9871704b60b4c5ce4ec7968a1aea762cb651b713b0e59386b89d832d2435c4ebf828e2ec2212c425084e0dc275ec7cf0d6d3aee4518be110e53ae65d3888f0a49374e5b28dd29d6b185475a4eb7911e2aa275ac8d716722662759c8ed17453ac611981389d5f195c756c8a30fb2316a755c5a315513aa65d285a31d4f13042564ea59ebe1582751c5df0f1d3a6674c8ba09d43134c1e04e9f8cb23a2a74ec8a306213a6e2ee83109d332ea437f8a6a8df31be43774e9786320dda2ffc60b0bfd3a563d087949d270b4c2c84e9183fa0a9c11c441f883e10841b84e8f8c1a0cc2746c2a504713a2e4fd89ea9d1302ec05e83709d0f25545924e8588e636fa68fcedb1dc505be058816f1a3d3a0e41f8ba29d030e4c1cb8bb09cff13e428e87bf03b2376a4cbc4cb1a9237d227fc51709fe265c5f1812d16d2124c4d38b9d13f62e7c2c2837d143227944878ba50afa39cc53988a30d0e219c1988be09cdf39bc5158b9e9cfb16145cf8a1d179727ec4f540f9973203e45e580fc80bb017403082389cf7243c4888e729b073d2c1d9cd831eb60eca731c8831cc539e6739886697d3008400c8b9d08e602545f44abb95763ef2086c10d0d8e2e6273bcbe9173939d6033806d0471018e0318069047130be0108019173a0b4c36e46998d2e30bc34c4cff8f4233fa739c7d70faa0dca738c021003e006423986da9cdf3d141f28f469cdb35ac6b4810d1aba2e62735c8df0d79355e31386449a732e847cb8f9d1f6a2d2c36586a91a721c6c5218d570ad9399650c8a5a95132ccc5444e6390d6319443443979e060e5c78243939e0a0e4c7814c179e06305c78249978cae13fc28b8b69143227ac731851709fe2da450c8e6513d6265c11a8237054a0ae41318b9d0fae29ca732c26300ca2e7411a82a505722794487891106e61f545394e63932e08da72ccba50996396272ec86b10d222ac6328256900f24344034e598e8212c272bca210bbe2542655ca19195539565cc8a210cc939464fd89f0837306e45e481b69c9f219c623886e9033206462988169c9b1f1c3148c929c8b194430487c7066105ce0b9817706e1390e09083749c8308d4032823a9c772e7471388291c7338c47234e338ada329e6c08ca698933f0c2b6463188ea31243184d1793de31244f24cd19a2e2e7a36dc59919a111ce13086da88d711ac08584729c5f1c3456e879118ba1e52342c68517390cc631486b2862f0e6c17d8331062d382e0c6800d067200dc7054e2d806e0d5a715c6631c3128167268a051c4e38c2711cba90b0d386650e8a5a8ddb1bb45cc4845968a211270bca2714b5385617d83609c170dc405c8a8c8e6b177439a8e098b7a036a703c40319ba0dda242c4851761380609681ba907b38f441e8e3e9bff0aac0d94dc19b8227926fac35b18120d626d4c5b91b5128c6260887483cb130451841e183c207945d84495815e02c41b84481890212545d18375156636c26f0c3ef176128ce50b8a3306e92bfe5b789ea95933d3c7e18f5f1f661584445cd811f4120160ba8dce8a2b21fc5648a88877320144f3890d0d4507ae28c851b0a1614542be83b90a062da40f58657073e1f8c6e1488198120f422d7c61106ed07ae0f58ba1026207ac5d080e7060e2e7c4fd85ae83d7195c0f58df515fe2dbc4fd83d5173e222c44088831bc22c526fac65709262c845cf865716de0f544458881110629ca57fc657092516be32b8492890f2e8c270846a861b121c5538ba283d704b45838aff15f20e7c2d78ba10cae039c1848307173e345c4fd8d4513ce213c11a830d0c160ae41b981eb10d116be0ba8a3f146e16bc5d14c558cd2199c1b945af873e) (ReplayFast.packedGroup 6 0x2692827c36901ed40161fa9004a09b2684773504b97461c345528c70a09307dc1048a72a08f12e42eb896ea08b00e41ab4c9f9046327a821c03900614106022903f87ea0d5a81ec12f152d40ee09c853f088113ce5cc864b144a321c68942df85be0bac37844999c063c5c694849915be402c2794d3da012135469e50398f7a389a0dcc133037240de051823a95873dfc1d08ac297872e740a48b9d04c223ec5e18254a06b3f8462250339c92384c5034f819f0240c6590808d173d40be2ef8887062128f651e84a4a05b054c3c7502b808240aa75ecba716463af2815c12f205313440d84f8382623e0a813cb9914423652053c125014e0dd2812c6250629408e4438fa0a043235c7ed412982522a5a1aac4d106a9407e7618ba6a03b04e47c1500b982e3bba804d01d174640245a9900aa03b40242b2900a940b38dc5024c3197c2229c4394b918a7a2e9c2aa8b9118fa1ae213fc69718621a6a13dc27f04f60dd2702cb9f13f6264a701ce0303ee3812478cba509962e323edcb9d1c5238d447841f78fb607dc5ce501b883a2f7a5f3c03f06b111162248be70889406601f83851be9405e01f88749c673d3c719500f91163eca18ac90f12220dca187c30f062a30f45d2900f174e2e8c7fe88e515293ff60c9818f17522acc5d084c11ff940562d487769c5b0fcc716501397422a8c53840e797420c1c0734bdd82f62f72807cba3201e2e8455188e515293ffe45a8ffea01f403c2608ba4a01f2d948075011959e26223f2c3151746239454a89af14261f92807cba3201e239454a4a3186ea00f4518500f8d762e8c0c9818f17522acc8079007082e2e92807c315061e30f2803cba1060e401a806c9ed038a1a4a803c53d089140160228692a0070c1c1af47358caa244439a500194a235dc2564fff88e60dd4045823c9ffb14f4183841708913fee69481e71cda39fa137ce3d04de38fa7fcce130f7a386c71c4ff38a7e08ea7f8c2d302f20aac059857d05413fbe20b853f19b10c5618a832315293fb65d188e5152a0c8c3db4fd98cae3f6254dca9b06e53fae6948b991aa6357427c4d2b88e6096a278c4f11a5334a432c8d2a863f38747188f6e861f0c3c18f8a949fd32d5477d4fe791522eca391c53d082e1c8c5fe852c9c673a947194cd99742130c66c4fe59dd20dc27f1c8a915b600227f0c7cb0f9a0dca13bc58304ee35227efcba50afa3f52278c4f107ce35746aa4fdd974a105c2be8c8a9fb72e7c4fb87769fb3220c4354fd7974a130420b8bf29fab05e47e9c4cb095d3f460c28bc69f9f16944cd89a1191937965cf8c3d1bca22327e6c7590d9131c63788c710b0d31ae5ce88af18d52fb632a8bec9f9321f45394fc78f9e29ca7e0cf0311fe3c127dfc4a51c8e396a7dccf03090a3c127dbc13b03613ec61b7836b06b526664fd89989f5b04bc2204cb582860f52033c3cd00ce0f524ccc6151331129665a84a4931332d44c444c5996a1312576ccb515d9105665a8414893332d424c44f3996a13ca60ecba10aa204e421f8c1d08813e9e2608ba49f4b0fcc5cf4fa394a2130425b4b4b9f522e8c2a48fb30ae62d2c7ce89bf1f3220fc7e14fa194420c4229cc53907813e7e39e89e09f372e9421184b0901324344044f9597720bac1bb4f93974a103c7c8c4c309613e3e1528bc6994f28342e48692960b3b8c77e898315e23c745828f2d161e3cf47438f4f16563a9465389be8bdb17b45d34f8d82720a94669808504693e2e5d38b6514cd3e260208d709f0f192c43e88729f0b2e8409b847f088d33967258a05105233927c1c55104693e062aa8b2304693dfe1868ae106e9107620e8ba48ca717643294e958bae3a527bec5ab0abe2a4a7bdcb510c5226927bcc70d0f4e1e5a7bbcba5099605e42564ce3973a338c6218ce09d37244474d47c19bda1f046f74f7591c226d43b54f738bbe229c16d4f719e0625cc7824f6f8f7a391a7b6cf971f393dae5d284cb17bd375e5708dd6992b32544578b989ed314ec1e04f67922217744a64c7997462a4463c8a929ecb27dc484883a96d71f0c4518b6b189a31127b1c5d712e6253a7b0cfa908a23eaa240cfbb1f7a2ad42404f5f964236aa7aecba519662fbc3bf43b987721f8462a4f5b87362e7c50c89fb0dc133ae6758c96910b21dc4428bb29eb3175c3d087929eab24cc48c4f5396de27dc6164f4996ca05840af86691b8516be2d78b9e9e8700141bb4f4196ca1f3c6c84dd7861a375a79dc08701b13cde5ce82d304ae024c4c74f338b4a3a6431185e29e632e8407384c101413cae130823a9e4f08ec11b82b9011e1a4a050c0a108913c8631386649e3f2d943518daa8b5f16bc2d34f198fb23bc2738c0871ce13ad65cf89b51d693c565d284cb02f22072617c095185d3c4e5b28dd09c572d94715474f94321d3a784c26504be2ec2783c0170022193473e4f018c3a1802734cb9d04c205246df4e6781323a4a3e8c7d10fa60dca6f0c3fb1bc137ee13180871d2132d673482b91ccd02d665a80b517ee378a05ac0b51bf52fde6f68def17ee376a240cfbb09023ef2329c65317d93bfe51a8c7910993be62aa8b2107a1109e0f884271af93bd604682b5046a3bce5fc82329de3228c3a088669ddb130417e835692df2b5c4b7894e9dd724342dd4c83974e16146414cb3884632ca483c17b120d)) (q (ReplayFast.packedGroup 6 0xd6a897ce4714794416882831e87170e2c239512d9e6a3ce2884c5a5175244241bb512b8d463d7a894c20920963a341bb800522411ac65cc818f0d613a362d2888d20e2023c30885551d1a0ddc0028472918b23144ca44a596723ad2204c4090949449e0268234a24b14f42c28bfca2472ea454c461f973218ac5d18b510c3e1ad46468ba918e22a6438788e511bd448645a85431dc1447e31385fe99bf14fc66f511d961e3cf47438f4f22373a9488ccfa917462e847cb883f194934962d28d24a21f2e9c29e8bfd221e110288bc9b9132944563df89dea22728647b3511193fa0fcc44650978322425a4cccb3913312b3e50587bd159d443e0978584a21b17643c7510b8c4e1bb2884c8e511aa241278dcb9d16a218ac4578c5f8e2e317a76ecedd1c193c367868f1aa20f192c45290eea20b43fc723415782ae2ec27edc5b51cad27466b581111ad1234646889d11fb5410e05e9042942b27cc50a89eea207079c873510185ae0a827b4cd6902263da2773cee706e508a611481ff0f2143fe4148e28a1cf439c4c450fd80720d6a853c1bd031e064c6ba4f6f9ede2e720eac1d5214d3ece2a48fb28d27011434950fb92d20e3c4c4903321cf433c56747c582460dd237cc7c50df12d2e69f8dc921ce1efc0028b4aa1f33c0c7828f7120bd36964748d6c987f175461f421d843a1a4a60bcf1b182e369287bcac90f7a391a87ac51b0a0608d201ac03506e140a60209028a1e707346ed50f187460dd22b9cf4f1e523a9479c856b1b0615ca4eece5f09890a8e4ee82a29eff3eec7bf8fbca1df1f0c43e886c9fe704e47f950ed914639cc7274bc39cd22f0a024c0491c8537de6fb8e0ca1d7339c70350e9889e112a873cd3f1b921efc6948ccd130943961bf8d96a1c71b946f750db89a24102785c60d21b537fe7858f1a8c3701046ff46018c361802870c9f718aa124a232c46517510dbe1b5836f0d3d0e2e1c58f08a1bf08041018370a1bb2d542528b04a1b71f1c69b50d99e462c12129cbf904a526fe7878b0f1e3a3a1c7968b2b1e7a26fa86bc23717c608e286ac7bf1c39434e04c8e76a1a3229c75150cf8f7e281a866cac91c8e1efc6b281e6a05b40b412a50cb940e4042864cf39218f3c2c78d8f28a18b174c3c84e97904e3a5a861cba90de1430683490bf800a381a819cded1bde079c1d0906e9593387481949bf959226fa6c5c2a51b1534f64458ff71a7942f601c81b0a177129470e8e5b2067389c71d8e31206542e679c8d82a16f396c25250b58f7e3874718407d80fa2a3a859c03f070a0d6a858cea51656222c69ecfb31f8615b469e4f69822a2ec25e4c2b71ed10d761af8bc906b9107e5d0853f0272134420f8440937b26f44c44e9799da3a5a857cba109a240ea652cb2b111632944df50ad91463402855c8d716420ac2561cfbb15863ef2854c3230eed429e15981b28df31c5437c449780a202c424b4031806e00c2852c0371519428e15d83fb1ed129e605982a714f13bae2e88eea9b6b2e8429f8db4966f2cdc5988bb2a1430dcc5b9c62716e5427e45389e318c221aa81dd03b174142762ac909b8a6a14aa56fcad115bd42663e287c706e5425e0c185a50c421cb26f9cdf317312ace5d188e5156542564548008a12702541ba47318bbe1cc2848c131152d423e7818c591e0942360018472888b11145d04ceb944a33aa527c46906ee174c5274ab395662a4a845c8e312d2253a3dbc8e50f6d42267f08fc8a0f71f5c83d5087967e2eca842cba30e1a2ad463850838aaa41c2840c5b1174541ce6ed9072a0ff28844f6421d843a1a5a83ec9fb0d2541ee3148ee6a0f30ae41528870a0e726b483950778b4a18444464c818c2a320283ac20120cd41ce3df8d311a5128a651480088283063c6894129828204a2809cba111aa404a3d5c7ab1c5d41c675a85aea0df1eac3d98376a0db04b4213506b9732229c27950699c7a09ec71f46b191be21042e98c410d61419e0968a96a07f07fc11487928ed31c3c3b44e258272389213fc27f207e1a5a481c5591205419632a85bf0d25418e4668cd0a0c32acc1bb505f92d20dda82ec82706ed416e50c89eca0b300e4546836906b53afe41288231042259c1bb4a9190021ffc5484a43818e30b238dca430e3504f61ab835b027a3afa804c9fb1d953fee476894e9edb13946a44531974e14c42ac852a8a6f14c429b8bb09e2f155459c84409d97193450e89ec9cff28747654e258aaa2c842204e0385720a944344b4b9c063fea582cf1720122c12569d009169515ce80485490ae62b4c7b64d299c0634a473f4d39a01234e2708d0090ae526fe80489be95bf3c5c56f44099a52380c2044b0d9e2e2c32394cf170e5105f6694817c941734a47018a0a930334a47018980935b34a44d649bd9a52380c4de4d3b9a52380c69d451d9a52380c28e44f99a5213e21f3cd2907cd1efe70187be917b380c69488bc95cb380c572400b9c06002c7088e248d534024354471ba0121c6a78dcf171e35383e7018e0e9c1b380c7064f1d9e2e3c72802c2af03aa06da2e6c5cd200a0d7a2e6ca0d0b9a1a4a640ca0d1901410609c853f0895297e30a887d14be08743494a5f90fa297c8208aac8f731ee435a50578bb62532348c6910b4a0ddc18d8994a0ab16943b5505391da2a625fecba70a5a2ff4292505196a6) (q (ReplayFast.packedGroup 6 0xc5438484f3031e00148908e8c83bf07d415291671aa60f9c5cc8a251dde3b6c6e4840d016a002c7098e1f15ce38d43de8e4b15de2e8c4768a2b107e244c6ed904b1bc6177c4a785691bf23fe42628b551df6077c5cc88a72096289415281f5099622d43ac906b0c96321c1ae835b031e27f401f912883bf3c8c79a8f5715e23e5c7d48b050e5228f45878a071d0e1efc88c8ded1bde3a940ef8f4f1ade43dc79e4a559db6372420680b50016384c70f8ae7220238a471a8b9d0f7a392c57781f514563fdc5d28199082e3e5c24f8431085e107449e8ba3107e3ea44898fcb0996138c8a884e921660dbc1b58a551bb634fc1ae8f232096378c27889fd0ad237e47fc84c516aa45a472990b71eae3cd45825169854a3a340c7906b22cf3a2453a5101927a2e8c5d284e30e2e4532553c1fd054a3a248804a5583ea132c85984e509b20f0c52a835d06ae2f241578f6d007215645c34a5583ea44841bf83c31b2d066649e8ba30332294e5b28911121e44aa0cccdc9081a45445d2891311e2376c6f180b50016384c70f8ae71db63ddc72986a9099612b40bd88b7127a3f2c2718a2b228e2e7471481f50f7a38d46418f351c963c8c4ee8b5503323bbc77d8ba31e463cd45158ff7107e132c76d8c771222294c7ab916494a72e8c4768771208216ac55389a5152a2edc5298a55048227ec427516595e21ca45878fa91f2e2c1474390b722323fe47528df71e9e37b46f78ccd1e7a077c7068d6f1e1d458e5d18771208216ac5538a9522b72edc5298a5515a7182c42741999db61ef46e4840d016a384c70f8e351c9627745aa8ff71bc6002c57386a9099628bc1b78fb115ea34fc0cc872909e237b458785691bee1efc7fc8a07216e404477189c7130637fc7068f291e7a3ce47a78f4b0ac215ac5698f570765451e5d18717229924f649e8b6514d124f676d915112262e945ba8e5309c63f2c61084e109962f7c26f8eef095a05ec8a38b9d0f7a372420680b51c26387c7148e351c9627745aa800b15ce1aa477d8af103ea157c5158ddb1bc6137426b8ff70ee22e1c2958f351f2e3c8c2aa853b1eae1ca45878e871e4628ac4fd8eb51f1a3cb46fb8ff9216e3b8c4c18ef71c1a3cf47a78ea5111638447ce83b31e963ce47948dff1e063c1487c8277090a3d547b9915b1acd1bce38886f3127a1e3a8adc0951731451e8b190ed9146243c4888e7318ee195c876864f10e22d8c5af8373228e21e4165878f0bae24e43b5915b0b49458e451890f122239cc63b86f30c9e0c526f4cb65164237a2379c7110f1e1bbc2eb86f2a2c32e645d1904b143a31c43588c871751457e2b487bf063d40fe81f837699231c946218c90a2bb2af41bb4e3b9c7642da8adc7a909711e9e3d387a91765118e23184591555308e61185249a7740442018d651a7635ac6b4898502220014834515990fa2c7a8abc2ab02da44028aac3e70ad1415631086bc8de71bcc49c9054a1ef3c3c70650eb9e6a2d5a735cded1bde33340f38d550dca00142ef8a250c42192c4538e6aa19b43dc8668e470f7e0014875515388c241d22b9cefb1e1e2c3458785728473150c0468238a137155c84d504f8f863e1a7afcb990bbe22bc68645739dee38346ff8f3d0ae50d9e1b3904e976b3d7c1dc890b11d62ed28a8cb6914d145162bc9144a29f28647b2514d97462d444768c7885ef2e8c5a88e8f05ee0dca8a5c04f00d545267098e1b13be43da8a3c8a3121e0c545f087110f2d45165c78c54a24b3cfc7a741e39bda078c6f750e38cce43722d0c20d0b410e4662a8e8e8717077417342779e120e441c5427584ee09d46a450d98042025436e45a1973a0b642d0507b9b7e095404c86789f1b06440c185ae8c9f193c83d4d3b9b92404469d8cdd1e5f438c6f64dd79f76375c7de4f2d9bda41bc6f74f1d8dfe1cba774c58521b11d262e987928e8b3a2473f8b98843f1d2410f87449cc300540068f8c9c17004c00a8ee895db00440078e0a8a0f2bb42834415882a141a577caed15dd1aa620a8aee8a231aa428844f78d5213da586cf1d1619383e78e8f2e9c1b3c7479644398872383a05ac0b51c1d131673084c49bf337e4706431f863e2e72887d10f17411a463488b9ea00340045d25105a24a2e9a468c8d1173d42ae8558b9ea13b42745d34ff184123fc2391c723174d3f567ea8ba48ca71cfc3294cb399662e927a0c6631e81410e20e8581096535ee0c88d7a8db7007c36d4bb582c62ed237cca3b0df100c60588030990332045cf4bed921a2fb2638cc7117453fbe7f78ba0959f1f5451d871517752b268828ac8814f01b4053417782ee410a4c4cacf131138ce79e8e32a1bb27dc6a34e5f973a1f5c31488a30d090c7e71487db063e396e72f8e5b098a43727bcc89b1ef117462e984ce8b7717442dd514381022ac22dfca0d1bb216fc7f04ddd973a18ac6ee470997462a943848c70a28314fc292513f9e9e3cd479e513d86e20c4e1898aa8a2770214448416b82d62dda64dc629193501f6048807ca2732e8c6388a9916a6247a7c7c16d1f1d34ee69d8988a26f056c4c7448f8922123c1ba4719911221e438c50d99e6a4362858ce871e9e42c262fcb9d16a2228c62f513591461f0c4395133931e018412c5095969a42521e1c3f10a860f0c1f58f0921ad44c630e8c9aa0bf417c88445cd8b9a) (ReplayFast.packedGroup 6 0x2e845ec8acb17422f64599884ca303189c4d2517f823611ca7c6cf8d0629119654f8aa108c945f60b88fd2a2f708041018a64a2f32e742af8151131d28d65d089790b4a1bf451a50a390f63f844344e399c3638e485b44c7898e428a8bbc9c314b237da8bac8a5080d45be2be80b322dd45c61309170a2e706041b85171826e20ca8b7c18505ae36028b6c4170969118e7d484631f55232652288c8a2d71ae463e86b6a2d321a4625886ea2cf21f462bc65710d12bce7778afd15e63c0c7828f711df625a45aa8e07091f391c262427b90623d0c13d41119ad635a40888e6d091e3da2378ca9918ae1bc28b2c1890dfe159a1dec1c107792eb65d68b9c9133226440d501f974e2d9480f44e389c62e92787cf0f1619187e30f8b98a2c7258c76d515f882e32228abc2b51b9d451e20b8ea8a2632e745d18717104e0b8640982e110351a365ce8ba3168e1c5c3468d5f104e0b8614182e0a253337488fcd651e5d3afe4b28ebe83bf228c5cc86630bbe23f40ef9022a1fb130c09c8d70866b0cd487e43c399ca0f0c6738df6a19b14fc0fe8524a17f2e942d18f768eab2e8c39f8be10b721d52712ce131c4e2e746fc8c9d21990f0e72590bf07852d3e2d287b1097122c650d8b4f11620022661cb9d174a446c6618ba69a5b244c5ba4cc396ca1f645a48d610d7210745908ba11c4a130c5d24319856a34b2170c58706320b841bb4c6d99863952582cb991aaa2c124d5c4c30272154422543c39c9633946b283c28a23381c001906889db144427649a9935631b44d44f138b723c4a88ec87d0cae113a88dc1991742105c261903aa22f27ec32b905aa21b27ec52f51038f661e42880c555164e2ff2385cb9d11461f0c385461f944a187a87fcff717fa14fc88c4f699ed235aa87dcf7311bd43b64768a251ad942ce51e90ff081141fe2ef8886a0db229c39e8be10cb63c82835cbdd09591ac60c486b08ac33d2c2b050598166455a829c8790d2d408e5cc88a71442408a7f5c8a72219333e38685a4847f091411f4cad9b423bea648cf4d0ac12ed616682e6904727dc5b28bb48a73083455842bf857e14e2385cb9d0e16208c64845b58b6a32b42eb8cce9f1b0e244474cbd97c232f2621c4cb09591c9662187248333453c0cc4e8d8c22445a582ce27173a384c6ed8dc91a7e13c42b48b049a7705d48364ca99c1e2c3488e4c219d0e446a582cb4b140e34ea52fc64d20fd055e7a48f1e8287050c0ab440197c210041b94a55841616c2529c20d0b6110062ee88a30801290e6ce83748df319a43338c55176e23346e345678f86327c3f944f78bae253224fc2a522cd066632b89fb0332416a1b3c5551642149218fcba3168a414a16fc4f70acd0b165d18717229906661628ba5063e308424f841d03322ce448984cb09c6185443e865713f61be40208c2d1b6e1a7c52180cf01ae33442c58dcf03663674466813b05be30845d1849f1226132c27184e920b20d9c2c1888f114e0e842bc838920de0dcc5f08a5285bf244463b8fe10fe6336c16f46f993f6195c0cc887d0c2a2e9418f8c21083a244c26584e31bb2297c2e681c5121e3f8432b86f885bf2e8c47682df20be1d644a781ff03da1a72529c1db0f251be65d1857920960c54898905e858b2e9418f8c210332138c5ce8ba30722453416286f892731c5418a431fa2a2244c7bb8199063e1bce3e7887d194112963868a92889f1f0c4518870863f45445d289131eee394c76d89390f7a372420680b50016138c45b84cb095a05ec0fa88f1089e451c7148ae90d5206645d185791e6a320c6ed8de31f9623b4488890f228a0c547f08b73226235541f385691bf238845d1883f1f5228ac7918ff71ca627ec25291631e5a3e5c3df8f57063d113e8a88ba5122622dc26584ad02f624e40fa8f3519061ef47fb8dc9081a23c46ed8f7717be394c0cc8fcb1db602d4005855f0dc614ac7cb82271eae244463b890f1fc2113c48789111fc2138c451839121da1bca227ce2915d21aa45158f23081a378c7298b39016a21f44fd84a520f62c7c7c68f2d089e119c6aa8df71f763eac1f38e2122bd24e68a88ba5122623c45ce88a303321f0c2658bdf09c6338c49c9146927b239463c4939914631dc1c887110bee175c49c8ca90b4a19121c8c90f07220c52279c039111d066649e819914a62e8a25dcedb1bfe3c347818f0521f62b421e1c1e71bed077e5cc90251ca906665d28199093e132c8a884e31f9624f48808b9d1c52295474681d709ce136c6e4841d085e10c420b8ff703be394c7778ba311da28ac41f8913039a070482581cb01f62c1401c80411386223c69f8f57173a07d479a8edb1b92103405a8e131c3e38a471a87bd1c9627745aa800b15ce2bbc77d8af11fee132c27991651fd63c8c04b83c304b60d745e484ba9d1b3b6c6e4840d016a384c70f8e350f7a392c20e842f0862105c7fb81df1ca627745aa800b15ce2bbc7778efb15e22e8c4768a2b1226132c6ed904b1bc62c142b48f5709e52c161f38b05144a3552582c3e709e2355469f85df00821a7c15a8b05129d13ce3de8ff71f2e384c6fc8ff9216e3b8c4c18ef7161a3cd45878e8722323a947a78f3d09e6383a582cd9d0eb113ce6ff8f0d1e063c1487c8ad1071e0e8488141df83ea132c15291671732077c0eb8f8f0e8a27644308857223e))))) (q (q (q (ReplayFast.packedGroup 6 0x150c53e4df183de0a9445a4de78aaa2c8c5fe4dc78c963f226e2c9091fb534de153854303fa3b424e4c1fd0a8636624e0c9c113922eca465c8cb1b8d30ee2718fd697cb1f7c69b46ad940230ea2e0cba70f922d1c2e04639946e2e822fccba315ba31e22cec7e10b3917965d08375060617e22e6c8bd216d146e50c876a8a332864356450b9be203f2281ca190c7112867a683b2872b0c5467b438d973a0b645e0434586020d820f5c7cf1b8907865b7849283731384759410f9af60dda016cba1060e3cc2015c02d005603d203bca1d0bc9019661280651742130c81d8077060e2e7a03bcb6914d101965b4865706762da4534850300ee019432b851916d20f345b7849280ef2da403b8a69173d033634f85cc80ef019432b91e5099603345b48085011607ac1b8803906ae2dbc2494065871a47a48f284cb03c20334281850b0a3615c42bb857d16d20c2403284a1173e0214604808b03d60dc401c835900ee132c01c808b0cae1f6475688a301f62f9481b8a3280ef2e7413b8dbf00ee0df432b888314e62c1c6f386a280ef03ec03b8a3280cb0e342be86570996078428c85030a3615c42bb8b6921ae0e54087834514d22e7c036806504ee2e743ec8e5d003606e272ec277173a195c0248ead01f50e5628d850303c2435c28c8b69072a00fc72e83950afa1f6401f851b0a06078486b86570a322da45348b9f00ca0c040dc83749cbb2e74239811b14d201b2250cb2113f6351213bc26104ed0e568f284cb16d237d45348b9e871b15f432b91e923ca132c0f080cd0a06142c28d85710aee30945b48bdd02ea12a42508e591e322e7404b8e5d23d6012c86b838d0342067487a438d84ee37d45348b9e84ef098c13b838d072a0dd28f5cb9d012e470c5348b9e9cbb04cc130823b057239728f4c57d16d22e647a48ddf0d462e6451086790c4e478a80bc4cb0032006c80b51e7811a36f48c751e592122da46dc51e1856a3b420f0c57d0de501ae0f0806aa31f29948c74d4389d20ccc6a151d98e8212c203dc09100f53eb65d084c31d573eb45d04bd180ce22fa066c57d0de6033236dcb231b5509c636d826b04e22ec2066d1d9173e0bec8ec86570a3230945b480cd17a2124a066c5030afa47645cf91e50116000428c851b184a2da475580cd23c22dbc50084cb06ae00cc07880450cae06e43f187e10d460c542ee8c2aa3c3195c2494eab8cae14646128b691552244c23a4bd1802e00545b78bd101fe3aaa0dcca730572220c89091e1037147968ec85190a062da48f282fb173d47961e68b6f0cae124a8f1cbe113c147867788b9ca3bf226c45484b8a3bb3d8c2d25015897240528edc2af047547665b48a68a3af13846a14cbd8e2632f28eac2b508e6092c099883288fb2e8409c847ca36746cc5d351d396d22d945fe4881974a15f47bb406d973e22041e74065973e01b444080649c6f386c3ed8e3719c947460a98717131d0b165d18add0589473e30a89fb0d2d01960368065079d2b2618383d6917b13c44ad8de31bee387445e8ac9081147365d38b650d6d17262e48acd0ec132a67cb8ca8a3971f3435950b38a862da45b2852a897b12f42574981930242ca8e4ca250c4226c28e3c0811b75349e5cc8d551a4e26b2870cb6521c120b6416882aa38b187435951c3801a16140428a8ea3832e741b888d9029e0962758c87d0aa2022c15c8eb099f72e9c3ec8cfaa37f0ae409c81b0a37b07dc3e790d6a3772e9c5a28f8a9a5f0ad4697505191da41428dcc8ed144a25328a3d147174946de50086570e9d45265d3857d190940e624989ef121e315281bc133206e06ea544c9f915111026278895b1bc637dc2b487bf2292384c4c08409207228f269ac4cb1a6946d66bb8a78896f2f7426584b69e272c9c78951b38abe149a23fc13708fe110a8d5cba7164246aa86ec90921b946c68b8824aa35f229c62d4dbb827236ea8d6cf45216146ae5b886b698972e9c2dc8c4aa35304c441940a18142110203ec37121be125403e4c579106315a8d3c0b1151917d650e85f497b32f644fd8657092546965d386b70d7607dc5e051a3914a1f6476b49f18e522c3a426ca19062a27c2263c571098d1bde5d086f71476213213ac37f070a09d28d0d0df190532365a68a288beb32342fa519f8afa2f3a8c7c90706e12f6619984e916d245f22b3cba117b22cb48c742798c261fca13ac27904e9104e309856687ff15741ff84128f3733fc3cd519d99e641dc6a8519ba1be45023dbc5a50f6e0dda6eecb9d1ce637722f6cba70f9e2d942f65199974e1f3c8cbcb2722d53b7e267888708c9092e2398edf06e90916122824b0475312e5a288f889eb163462584f49daf220c76b4ec1974e1f6476040ef823a03ba2cfc2d90b3d46561308263146103be077846c9d872e9c3e78ec2a1930ecc8648f4aa1633b8c4c18efd1c1a2bc479e8b0d163242c28c9c1711f2521164228ba6a323098c11b4e5b95de396a8c7cba1189e2a845ec426984d235228c6ca21062a2792747c6671d1d3e460b88f90a3170c5423a5173943a198c52d427d830e45ca13cc27d04f20dd284dc423213546265ce82d922f12d6e1008b5a98cb3f2c2b64bdb97b61b543088698902f205440b8c6517392aee55d8fbaa30f2ce468c51858c5616944728b511361460e0fb81fd10e13b7e0438ede97b3) (ReplayFast.packedGroup 6 0x198c636524782be0584699c315143225325c1c565168a2e0c5d342e385c60b943f9433f867e34ca922c4cb06664062921c887099e08b41bb5241a3762e8a5cdcb9b174542f64898cf683a7132c0e980fa8bfb13042fe503996de40e2323c1f716ca07d40f881f32482278439987410cc629cc15c90bd2486132c2d18a1d13d6191c5b2866314e600048f186871b45191e46c8039233a06c410b8f351db6394c3de8b650c8e3b0471489e10e66372420680b51c26387c71a8e4b13ba2d54737800b15d21aa43318a73143a27ac1a88f971eae3f2c7fa868f1a7e21e473f868713ea13c47928da31dba2dc47fc8b0914ce42dc7d5863b157642c2921c9e10e66132c3318a7305721d0409c81b100720dc400091e3143a368c34389eaa17b2d945d090bd09d639fc5cf524196ca198c5b78a1d13d5200e20e8a37100519ce50e8da30c4e19ca23ecba105fa11f28cec039233a28cc0d950bd8996294409c90bca47f15f45b48663180d480e1fb9202a47b19644f2523b921e140a91cc131002e437c29f8e40a42718540664e79914639e2688c17b06723442141c81b0506204a840cadd21022e928b6cba502f228b28b5cba5098245b255ac5550a7e45aa4bac5d30f42166a252cab509491ec64ba87b1242548de5d3856516a214ac1048b9c9363188c4dc89b08eb72e94532875aa46b2e8c5a888ed15253ba60fa883280ef18ac5a880768d6b2e643158a1d114a198c35a46f18de22e8a1e0cf571dd10ab615683c0a4670dcc4738a9aa46323844d2522f8ffa000c651522d82e2455a915c4cd09c612ca8fcc5a511c2146a048c091174d3af65b88ebca263132c89851c98aca2d243934685973a1a143118b510e2e338c41383771752239454e5131866634ca875c5b923752a3e5ce8b512261272604689c881232dc459186b680ff01fc0488a8e89b7136c2738bb0a07b0dc4528903c9cbb244c4848c218996010450b4255813218ac12a4b199f2e3cfc58c8e5d18413b1e5b2866902c2057c6e1425384a6263a06dc94d12b2036c1c391f88a4307dc2904c63968a3b1c6318a6681e70dec1bc80f29e9b0ecc8758f4c8b1b107451b8c8b17410af65cc91c90c420af42c645218a42299a914c1f70f9e10a2408c41d146e16e45d08fa71021308e5d38c230a51031e0638d3e981f0a94607522791461e2a912c56516a21dc45ce5223974a138421184b2a443177c56e85e69303157c4c0521f808a1a6a8fdc33916fd10a615a8428a3cb15dc5d846198c0a18643595141841608345324b5383de0a9c6a0447f97423e14605847e902b45045d345658aca2d4c5d142c385860a1440a4fe78e6611a47bc8fe69db33b641848356a33b00e46ce50ff8f7a33745ce50159732193450e86ec918714fc4618ba69047105c2118ba110462e8a6f8c7130bf1146604c851899933a248b34a5d82c229725facdf123f510e621c8ded016a10346e48bf51bdd32f680a8b9e954f43fc5d3498199922e9a204c981081128d60b08cbc92ef25dc51a48bd82da2a9a24fc1ef093d147628e88bc8b9b14742e6519ba33a2e7a8b2d19b174d41b60de91649bd31f646f44f55a0da2e62416c9311ea90db61b6882ca3af475c5d251c38406470a8dfc883237d232e51c88caa32713848c94f919f222e9223fc47f174146be32591aea137426c5d35175a2ea2e628bed17d17490afe1fb82be94a7294c5d34a5594aa2e9a746ce8d173d425656d9094a09f22948275021a0422e7a6bec42d041635f2393cba70e4e2aaa40cc819173918b63168ba69a870e748f2459d8e7a167203dc0af00f520d66a18ba48e4b2e74392881a89eb13d45cc427b906a09ea8a1c1f32285241e19f89069947328c7a25177a2ee3b72763cec7174d2c265d38b451611487600e801903cd486e011801f03cd414e0208b769b5f1b0c8294b9585b236bc5ca52198aaa2c8c8188dbc945b2b745168ba29a07111c68181b680af012c02b90d6a38b2ea41bb88e5152913ae5d0813909d5180e30191c4a0eb091483a44eb89a213aa90bcba50eb62fbc25a46a18d422e9a90ac4c100651a8633a86a0a4272b541da51f7a3ee2e7a908ca371d8d2c06441821c8b5707dc2d58b011555348e691837699f32d4467c520f87461ff2906cb2d16662eca903d207173d332e67f8470999333246658c7b14cd33ee86f88d919f5482e6bb875aa2d745ac5d347f1973e0c1c3f84fa792263e9c5c65209922623c2851cbc52145481e2a181f5173e02341e683d11b32046c1255205974215445d082ff08f929765d18713197a29742c3520389922baa900c08503e608d28ffc8ed186505a613081d302d10c162078375064e0c144d54ca39e8e39bc65151fd9732237c1bb86210b1947ee15290191dc1340e0178d02a3f301141ac492b973e0c1c49551f785f60f328fac4cb1be947ce0fa8f09047531863318a2113c921ae4358c6110cd3b067608ba6a3e307dc3ec87cf11662e72084c66502121af230dc4cb0c3534ae6958b9ca3df2e9c8f6cb651d833b0463d8d6095031f3c5918a80a39b2c848e651eb974a060421884aaa3d32e94260841717193ade75b8370a3cb020c29c50f5883a12aa81bcb6514d133ee67d8b9ca00728645a288ed19893f6e26090029faf2da425a4ed19226297a759c58304ea3ab604590d69cbb44b47a84a7d8aaa)) (q (ReplayFast.packedGroup 6 0x7f40fa844f1739085e70981fd03ea386c7298b9d1c4e38c485b90c11c8d085610a821703612dee71e8d6504262dea878ce6d13a243c44c2525d9bc637da51eca3d174142ee0fe81f51ca642ea554c3371551496e51b91ba983f228c60f4e2d867238b292ccdf51b2e00fc890502d9cee40b292bcb4516291c0e27184e10e661e4a16ac8df0e050b1e16382d517613bfe77f8ba0a4a3138c7ea4ea389c63a8a915c8a70f15215642a885713c9432e69f8d28a123286447389a4a0eb38a44c448dd91ba231c54d505d93f6416a826ce351c952afe55c8abf17653d964e890c09dbf41cc8654e9f974e08248144407973222bc2034e9d9bda37bc3d787b517651e6e399879a9d1319f461841418306050205bc0b70172168c6f2c2fb18591a7630a869c9ab718245f24d5992260ccc6b64cf196de27aa601cc031749335e5d48a9c828306240a04aeb95d62e92663c55520620f32601c3331fbd2bae274833322f9187e1f88aea88b310742718459153117465d486f089ef3b7c5cc446597322ea423285d085371c9c7b28b9e852f243c35142879732063c2ea9243129d06de5b28c0281472e6450e88a721da31b42ef8911121e189c7aa922106e500960518025173a0a1c30f829f05360a5c27b9029173e06da27bccc70e4e159425584e317463c547bb8913143223b427b8cfc998f2e7c0dbcf771226445a051cba50c3e0a7c32c8b6506763dda04fc09f014606da642cc63174d30be3518602903f22d4265901721ca0dd23a7c5dd01b50916833812d04890b3e6178b9c804b28640128b9f13f6187c14f883b12263dda012cba50cb20b3c0128297053e187c8e4828705361d3c40f80248e9f2e9c39385f5017a3a242c2833709561c1e22f8b888cd728043a742cf804a0a7c696829f0c3e0b3c4318a191a2e244c7b542cf85360a7c30f8025190a2864383829723920b3c14384ab0cd6138c4518cc7196233c474e4c85974a009426f829f0c3e0a6c25549579746138c2748a9311ca2f8482e4025804a0b145d0421b8436255a383c707004a0b145d04707903e1c1a2facb99114a18ac2fa481f853e19645b284751a591c1e14b829f0c3e40a48e4802517420a6c38384e309551c1e5d188ed143231e440789a48dd70ddc64f8623103d0b3e3ea87d710c219648c542878cb20b3c5ce8a19050e218473d89e4850f0a7c30f86591ab60a5c1678b9d053e187c3838b9f23920a6c143886310ae2d9466b8ba70c562e6405e86eb190a1614255866b1ab11bae5d186ea9ab728644f289131eed30a65ce88a50c56335a383ca19174a0b3c5ce861f004a2e8414f829b0cb212ac2718c291d3e218c42b864f13f6338c82d84e1062a1c1c8a64c2990c239ec4f246eb973a47246148cbf0dd535662718ce28dd72e9c6418543025a08ea167c0251742187c14f82cf0aaa1bac6ac86591bca356c5d24de5853e2dd2375cba311da2a943868add209a1bac91b4d5b96ca0cea167c29f0cb20b3c6ac8b65174a0cec5ba42cf8c3e009414f829b059e379238fca190e3d356614b829f0c3e40a45cf91171a590b3e5d08ba3154a06440c48b45146e356c18f82cf174a48ac6ac4de59bca2e8c476802517422a9430f829f052e2e9c56e870d20963df451d8727062a445c5cf4de5974623b40128ba102ce055c50c8de5209b2e8c38685f89bcb057c0b2861f004a2e8414f82970cb215943938b9f13f63a2c6f28861209940a65d3855f0e4d31462a78ea0977f052c5df431385f20c4a5cdc12d20e9187e1478297004a2e945cd8c510cb22e8420e84231732229c30f8ba297db2fb4795c373100e232a647c37d170d31465d38b6518a11e363c6878718e131465d38ba50cb20cec14f8c51168a2e8c5ba4c51974e2e6c5cc841d1f161f843f1839497372e9420e8659017a02ec4478425174e2e8c5b28a0b23761f8c6e14a71a0960dda536cb9f011a150c8fb4a0b974e1f848dd461f8d622e6450e8c8717522b7430f8a0b173928f65388c5114d91d86380876094172e8c56e8c6d11da44e23f8c41d174e46ec5b28b9a8e8b229c358441b94161ef451e4029991e2e62012c029004a2e9c20b8ba480b327047a3404b86fe0e1477040258cb2009402c804b01762e645b28a1d1cfe27ac5b787f0804b00a420d8b650052196450e8c0322e627ac4898b6f004a2e9220dcb99017a29445d240258832106c5288745004a367c5cf402f827200ba09bc1371e5504be09c902880530a7c14d82970cb24944489802924ae2e6405d925916ca2e9419b8c1324b612ac2718ea9174e0c1c393853d0aca42442558ea9174a04ba848cba311da36d463c81532121496e5cf89fb20b543a65d184a50e1a17e4224412fa07a04bc8745259a4a2244c32c8a1913c9495e92b9251122619645b28c02a4af494414f829b052e196492b50238bbe408a92bd25706662e9292bc913144212ac4f2886110ae496c2718a210e4e15946589257173a331c3158cd724b1496e8048b9ea4b30ddc46f85d50d79495e5d3855f21da2e8a92ac4e30965487e1f98041124d0f865cf854707c20f2a34ac35f07ea1a5213fd21f04fd1a561ad80450d3e1a52929c5b918c5494614f829b1d4d368e3048da298532e744188c28a49f39046814ea79d4e2e92926c4e3242d492e1998f6aa263108c898503f9ee640fa924cb99114e) (q (ReplayFast.packedGroup 6 0x2e7450e81d51f522e8c7ab82b910fa074c7298ba703ea38a40b78ff91106050c69f84f112b602d471087db00162b9c7fb8fcb074a2e7450e81d51746222443c8c47174e27ec337856520a21aac35786271cfe416c4768b631092244c18a88bb2442132c25c9209106a45f461c894f06821162337cb9d143a07545d18ba7110619bc2188689174e1ba41ce83b10b46446c7e946898d1227ec6238ba714be2f2c4a188471086212441a92210ce60c52344ceef188e41740a18d3f09e2256c05a800b02de388457387db1c522e7443e8ff9098a141c15c81d31ca642dc6d084031e461ca450e81d50ee23e5c4fd8fcb1eae2e9c0fa88831fee244c4848edb09963b8c73f8a2b095e260c77b88431092446c706830916223a3474391191d4a3d3c79f8f291bfe3c0c7828fb912d22fa441643a5973e3c942a188b51b2a3cd41d281d510fa0ae4623856517462e9c0fa88ed1e6a131428390b71b42100c3948543116a36547e58fa91eae3fdc662866b1db63ee477189831c1a1a245d3854303ea1c8c20b839d048a451a344cba11f2e2c6441f8f291cb637fc6518ef7248a3bba1d2c7710e4e1ba45c38ba11f2e10c48db839d107e3b6c2d184cb1cb646741d28f448cdf27ec52f8913099612b20eacba703ea108c8148b9f13f620ec4898c4283a72e9c0fa82d302f20094150416b973a157c44a4143974a132c5ce92771ca638a40b7887d1ff242dc4418dc9081a02d471087db13ba36843de8e1315ca2ba42838403174a19bc5d382b924fa3b6c02084c71dc61a240b881d303ae07540b58b9d03ea3c0c7828397071e23fc1258e7117d215740a1416b930601047ab8ba5173a2e9c5be883502e2074c24b81d702d63bbc6518ef71bfe32a45b48e7f1cfa2e7c1f9920699533f2c5d38ff724463cd46544689974a220c5d381f50cde19fc3478689114e3e7c313927f0926212476592211746157c21190b30a56155493c4ecb862a3b2a93fca2120dd49f6337866aa4f7450c4475279974a2e9c4868ed1242d24365cf890d22353ba60998ee8a4ef2e745d38ff1174949d61f98a6c82df05bc4418dc8a4c7040c01dc03b01b149862ef88af24e148b666980789f3f177c7cf490d8612213a329c90d0ca53cee0808f3a869722bc1a5520f892a03628bbcbdd095d30164578c0493832b745d1434b8bbe2884602416f974a28748bb84f11a7e19bc347868907ce354c20689ed13d6244c5b4834b02de13c469f868f0cde28744f5834b0cfe1a241f38d53057221f445386e116c62e9c9168ded1bde1ed43d78ce7199a486c90e86210c560ddc7978b9d000a39c40fa824b22422704907522d8bbe1af20b7cdf71bc6376c0b8920902de107443c86e1108e2d8c5d3876f082e223c5d18ba1040631ac16c8d43012e450c5cf888d0a1a26cc25c91d10e322b54638520f8aaa264a865cddb14b2497285dce3713b93e563ed8ce51c6a29e471349179f2a245a839c65720f917462e88ba2a0df2da44f54aeb8a5230942934835974a2bac61288349df70264322443b970210ea723c4d709ba2ec26f5cb21025e2e8204fc133013e08ea6cac01900423b825ffc1530aca31e25bdd073140d2d6e43c888917652bd60de819120dd1d3e18a8add11da28643a7923295e323ac54d49e9a41e328a4afc8ed15ba3d9a02cc0591e891fbe4768dea83d728dc0f547bf973e0e745c2442d885a2d6a2b4c53f082214aa201caf115ea402c77d42939b2a2e6210bd261042e2e643318c94842f498493a8d5507ce3b746e490bb05262e940b882170526228c5d281710cae498c2b442179c2607f40fa8e1b1ca6389c71890b71c8e38f42018213042e372400e89d116f6432a10bc217031e2614694922d1a7d15a65d287ef12bd0a4e93a8d5507ce3b7485d8ddb13d237242b48ba50cae1efc673921d042e2ffc43e926305262e843f79276927b2e8c5a8893d0dd50a4e14982c513d149de5d28d0909862f7c227527585262e8c0fb81f518d540962b2898a9c4b177c56e873d1bfa2f825bdc2b520d200ec5bd4dfd944223a418a894c96972b746fe49e983ea2e72149c29303ea2e72149c9e91b92409469f84f11dba42ec5a590251a7e13c40fb89e905261d0472990b71b92270c8ac81f51c4a15a46ed817117492d2e6aa8b4b0ad2376c0b88ba4a04b27a45d2817902e21d048128d550bbe228c0fb8663144221c4315867f0d7940966ed8dc907ce3b742b490bb0f7e4874673911d042d3c5e2788568905720ac4ca48fd8bbe23f451090251e2d49ce17d8db69e2f177c4578c05062127a64f482030402168c5d249e983fa3c5c0fa926303ee0f9c6aa8b9d09e22e9469f89e916d2132c25652718c563e7e51286bc93d328842ef88a50c9621b47cf868f0cfe27a4812d0250d7949be1848994a4db2e942659222a1df21f430a8b3920d93c5e9318dc91dba42ec9368ddb0ad21efc90e8ce7042e498478b87ef17493c5e451865712bd2ffe4518b6917fe49aa4afcba5099622042568b6921dd20ae1848f168fdf0cdc19c90de86db257c4ae836d0fde20aa936d263174a13849338ba506722e9419b90dea4d7195c87752698cae3f22933cba5099612c2932c6571432366a4dfcb5515fa3bec39489be91a72e844698aa31479498e9318ba1082e2e92931cba508460b14930c1f517393dbe7b790b6a4bf) (ReplayFast.packedGroup 6 0x307c5d3438d9c4e33944078ba483872e7476b8aef1f4a38840e18b650719070e5d381c317491fd670f8ae70d522bbc71b8fa517363e947298ba50afa070c7138e351c9638fc3ff8d551aa62294331916f0e6605e45a590151746316c21187f51d4612aa5cdcba716ca3aba400ca210cc62d948d187370e7226345f2868b0dc11ffe5d281c31c4e38d47258fa51c7e15f41f3895b1ee2432c4518b992492061493684cb0bbe1fdc3ff88011746009456e8b9b1b020b840e69043235d070e2fb81c289470f9c4ad438d871a0f9c6aa87cf235d0e363e7887b173a07bc4ad90cb008205b46c88b9914f22e942fb865714d22e7c2498a010d160e345d084eb094636ca1c6c7011646165c1c686b89b231f3c32b8d90a07b0f9c8278d54901f40f4833916f174e2d944075067901e219464a503da1961ccc4ad83e71aaa413c80a8f41174d40565b487331aaa2d2c5d1864b0bbe05e4451913108462dd42558913143a138c1a58310901f21ec3998657226917de0c282a70afa00945e341d38e66074c5b28eae83a72e9c81e8b4b17462e9c2be84230bbe228c2fb8ba70afa0a9c0e945f7a492203c2fb9014a07b2e647f841c3a1963fc40e1895aa02b05e426584b29ff33c2c7098e9510520a9c60f8ba7174a15f47f88d5307ce00944ad8fd12195307e3e1887b16ca195c60f4f0b9ca61aa476b8b6b1c25297e78589fb062a297a7e9c0b5087210344ad8ddb1b920f9c6aa8683106a2e9a7d2cb9d1c521ef48264f878202022406c4f71a2de376c6f183c31fe2389c71a4f0d86061a7a76bce29173a002c3de8ae89d97026436390149d2b002c7108ae699cb388471a8ce49cfb166406c48299c4e2e740058ae915ce20a47098e1e9cc7425c3db4e238e7a388a72dc73d13c5388e45392209c23132c8bb4db595ba3a526d8c0132385369e3898da6868f160c1a380a095ef2bec57b8e4e9b331d046444d3983ea45c2681d075173933f610d8cfc99db2b747ac846906ed32a653683708a1702342a18ca2886f10dc513850a994708046de4421884236d2646cdb108e531f65cf921e98df005400690df238d00ee8f082b502660dd42cc803a941339b44e88a09130903de07b8d0298a72b742004c4797ba40f2621c5430a7e2e7c4668ba081ef0474220404797320dd42cc804701ed305e184911a97df01945b4919897db2f848ac4be982f21d0458f4a97922627b209fcb8d096a2f7c2718826825704ac09f8431152d2ebe50e883a9737063c0c188a30e2e1e6a521c3010996290a5c2c663245519be3378ba690df21bc626887096332e642ec88a70051086e10d894c8b6b24242da4adb973a1f0c4528bae95b337b46f7921d0f662b0a568cc171bfd2a9e7118ba295032e9c29f841103ea46ca514cba50afa482a4c1c54315d60194211852e92d315f48da49519bfe3c348058ad0925702346cc4923a4ea2e7a48dcb9f07e624aa456cb9f24ea437a44ccfa523ed225e39e8f868cbb2e646768c6f06ed18965cc865d0c4a31b2423c2a511e5107e5d08015083d210e5d0820321be107e17e841e90632d14540463f974a05c4911436d973a0db444c863e8d5f3e5c7ce8d3916d23842339c91b1246254230fc43120cd160632b8e628ae70ad4459452794a23222253d10b17310fd632b8dd887b72e9c2f68c7d203d0f063f088a71dad0ea6046889684cf2d2433a8a6683ab3d646298e94833b350c4474143817644ea075c565168a1c9a035c2df0b0213b202bcd6b1ad239b436c8fb8809320c41338b9c807f38a45ce816f028634fc278895b016a002c7108ae70fb621f47fc84c50a0e3d5c0ce8b69144a2e9c43e81f5188e220c15c8ba5184a15f473f8d9b1ca62e7c76d90b70a8622d46ca84cb16aa00fc69d91b31cfa123485e806a807f2e9c5d28c2510fa2da473f8b9f188e28946cd84eb099607d415c8543116a365479285770ae23f2c79a8ff717463ea4476883f007e132c76d8883057205ec19c8039237e37d40d98f97009246b201fc03f025a05d45cd823b046a149c13b8d590752496201fcba7174a30945b48e7f173e28946cd84eb174620fc7d484cb03ea150c45a8d951db615dc2b88fcb1e6a3fdc73e8aeb0ab207547928b9f22764804042805701ba03ac09c806d04ee3e5c8588f4719460f6c01f41d586e2168c17d80f107ea49fa035c17b233900fe01f806a833b28945ce8ba703ea311c0ce83c1174623b45d28e7f173e366c0ea817102ea05ec5f784931cfa320c44788a70bbe42043a08d5916de10741c48b850bce0c243a743c1833a2e745d381f5188e2e942d88d3b1cfa05ec0ea419d974a132c0b781431a7e13c44ad80b51c421f6c7148b9d10fa3fe4262884b1ca642dc6d088491086211c79a8f5700162b9c2838ba703ea311c15c81d502e205d40bd85df0ce60f042a18689170e187c64185851746157420b888f094e48845d0913b24022fb402b819d0d5d0f067e58ba508062e9c0fa8ff7173e3c8c515900913f6453c18a8edb24423b8c5d18fab0abe15a435585b117423e5c77783c10ae63dc48cd48959f962e945d381f51fee16c488c8417154d1abe13b8df48d572e941998f5c8d132e9c5b481f52052108c5d2445d88ba263a337c423205112f60658bdc88b32b644568b6319190d064538b63169a0d021d2c4d909790d0656d8a2883ab)))) (q (q (ReplayFast.packedGroup 6 0x14ac5418eab064a22ec1428ba514fe2a142238a191d3226dc4d983370672126c04c8ba7150e444c5db83891ef60dc45ce816b16c6053c45587a71b7e1e5c3a082231af91e565d284e123d507261278bb70392491a192c325174a137c20e921706662e923c5c8830f150c961928a39147631545b4918a86a3499c18b8bdc864b3aac7ca8a37174e07d451b8ba7174a3aac04c857d04ba28e451d8c5516d23b7443388ab10163d9c20e8f11064a05ec50c858517962e7a192ca37174e2e94755849b0afa2da451c8a3b18aa097476e809910ce202c53f8a83150e2a142af88a910d20bb44008a1923122da44f2906f135e0d4419289430f2a2d3c2a18b9e9f2b18a45ce4b4f936e1e9c5a74f11974a2e9c04c83890afa097462a8b6910ce3c4426f84b109953d9e105816a9e2322ac53288a3173a45040b54edd947228ec62a8b691dba244c50c89e49dbb2e9426f841d1cb1126e5428a831732126c3e38bb689372e645428a3b14fe3b7453f8a8717322e9451b8f95150a3c4451c8a3b1d56107424d4edd94423d9a620c73f1fd5126e5d3866118822e941998fd309363a5c0ed8edc9fa72e9419992669f2b2e647558c4114fe2a145d28b991e2228ec20e8f670666485a7b8cb8120513d9e0af831520ad3c4626f8a211ecd3c2e01282a09dfb16147574edd974a3e6c0b888a723b21e3a525ca4b19fd356e6ad87da9daf0b34135809504ad3a7e5d3857d1d3d3afe39f909e9d5f157c0fa89829d572a0c3f74ea3944a269274bcb6913c93a5675f8c9e9c9728644f245b5943216d2397c0490e5d392671390ce9c6b38d45d24813973a228c4094e35899641aa605cb9d0c521fba223c9130666286410d4443888e302c2214e218cae1f644334e1f973a38a43de8e1d9c62123a1e1cb990cc60f0a708cba1174a2e9c20b84d10a7a0c1c3918eab221e0e740bd91469c1f2e9c0fa8ba51a86223c45b8c8287cf0f9c6fb8df917ee4552706c4a31bc637e48658dc922a937f64e190d514b237220e9cae503a508166948d5b15ce1f6c102495789be255a52ec17f14b923f632688fc82fb128c0be4db39e2238326d0cf111c1d2c367888b0c880736842014da79b423bf25aacb550805366e5aa8efc898b39242624d959c9242da21cc4391c3d364621c8e20801710e400540b5816a387a6adc0b51c4134a605a800a93bf34a44ef4a079a52281a4e1cd291c3913c627889c292b713c44ad43e787ce270a46ece971745147646e83728837147420d4a8f951e2e8a6a3ce1117490d1e1a18346912f1f2c44b426784ce2e9a21dc43b174d33969298ba68a4f149c5d24cd582fe37f2143c189050d1f5e8758ba688031f5c3ea8400998f2da481c4c9b862a48ca204c51d081128d60bf8a3498c724248714c1f96ca3aba43bc733113621dc4394181948e369a095c18102550e961d28ba498032da4534461f82ea187a5f4d15f17492f969088ba6977f007c6ca4b9b89c23a8a5a5d25b174d15a62b48ba695d747345d34a5f9642331a28acb350a2926360de91f891972d1491b44a5894a2e8a414c16723550aee15d9202901f318c5d347b98f722e62400caeb174d107e008841e8fff07c45df47c7943a4602321c00f247117de8c98ba48b831f1c64d438d871a070c76d8c4d1432242450089ec8a4302643f74415910e40fa1e1d02317310f066d18f2a871b195c0e18edb1432366a1a5c73319fe1d82117c90b119508564848d46842728dc2e041d395ce074a103c33719a908164ee841483a742ec20a41c38386372420680b50782070c6e4840d016a01040e986a915de394c15582050386074c3548e5305562bbc6e4840d00820e345d281790996455c10a822f040e3b741f38d551aa602cc82c864b06960a846ed80e51bc603646fb83f319ce333479691f9173d081e0bc88a31b92103405a8e211f2a2e642ef8d0c840b384c70f8e371dba0f9c6aa8d53174a05e426588f322ae367410382051c4e38d472583c31c7a378c10990591bb50f065ce8ed70d522bbc3ed8e53174a372420680b51c423b741f38d53055601040bc84cb11e629e46ce820789960f9c6aa8d5301660aac0208b690c8629a45cf83f31e7642f451942059fe22e9c0bc80b30bbe228c1558a75040a081c85f85a3083a3f545ba81c1174630045a388630a410e365d28e5305560a740978ba10afa47b45d341d38386372420680b500163a544148ae71dba387c70981d31b92103405a8e951dba0f9c6aa816f115e002c5738e1f056a384c4148041220e192c3e18b69174a113c5f484cb0e7a04bc10a8ba10e42297c5cf866f0589074e1f38d55115e354c32587c303a62da481e88970e7e2e942be8ba714420e344c641d394f205e45d241c3838602d421c895b1bb60f9c6aa87ff03860f0405a895b07ce354c05984391bb605b415581d316d217da3ffce531fa61aa44418733114e192c4388bcf0d062e9c2ef8735174a05c49368ba315ba1ffc3ea87d71bfa39ca3ffcadd114e177c5ce8e290f7a2ba48dc8ae5121e40d470947f5973a38a43de8ae88bef2f1c5ce43c1816a256c1f38d531aaa10e46ed83c1174e45bc5d243c1a35e1ccc1e087e307290e361f38d5b1aa9074e05a895b07ce354c6aa84391bb620045d3916f1749070e00587f51c263c2c0e18f0b1c263fe4577838d1c263c2c5d281d30bee) (q (ReplayFast.packedGroup 6 0x4b409341db9ab608144ee89be83a32e8459c88cd189d04364a58ba481fb2e8c0ed887d0f122e9c3e7865716ca21cc0e880fd174e1f3c32b8e4d0fad03f65d181db174e1f3c1ea8b9d17461e240ed8ba70bc22e943e7887d0e42195c5b2887303a207b4148829f174e1f3c1ed8b9f060e13045b2865710fa23b43eb8b4b0fe22d1419d8da3091a2e443048dcb086e03f4086827e87ab2d2c5d041ed90fa1e240ed8ba70f9e195c5b2887303a22e8c5d38b651432204440741db8bba076c5b48a6883b72e942ee865717462864476905d03b624fc4878fe10f021e2443e81710cae27ec54b91e9174207b45d1886f150e107470e8b51173a0b441ea45dd974a1e242ee8b9d0de22da42be926a8de3175c3c485dd173a1f0c5d18b51197e32645d28171173e0ddc7fe86f110b20b145d0485991da105c2608fa724aa0e4a0cec497033920e61688775804a0a822eec6570f1221f450c88b90bba2da45e7886d0f9621622eec8b914322e7c32b8ba30f1221f43c387750bba1e043798add0bae21ac4388b6316be1f2c3e68e11062a2edc82589ed18e235d436a8839186d21663e6831510b141663e78b650db522e65d2857d004a3e3a41cc83911710d961b2908680cf2e7c29e80669bb324bc6ec50579e4a43da6d0cdff1b41085632b8b650429413e5cf83f30106336a71dccad1c750f8e7a283e31e8d390e771894490872e84421881487ab00946074067973e0c1c1ea8fdb242a019c7214fc7a1aa3f1a821d0d52229271e4e389509c3b2e8c66291229a0f386c70e47c583fe1f12543c65720ba48224a5c4e922f925166d38a868de32e944a5894509d243d437845b7974a108c2db469d974a105c68341ed83fe07b434e503f89c23e6a81ec041008a41ca541cba1060e47ec541503b883a23c23e2c1ed0d350f565cf83070a7a0f5204dc09b0f892eee51d8bba99b72e7c183853d079903f65cc8095020203f213ccb9f19b609e281cc5a31c692f065ce84731781091e5ce801921b1090e123824301e940961b88bdd1a5d13c64538292864f2e8419384f0a047372423347b99bb62a4c4d687b8a02b105c21190c317413fe62d28efa9fd72e7471487bd21cd093e1278f9c9fa714fc8d84e3b945e43da71cc7bd1c71156e52c90d514b2394c2ad8b6b1c7638a47e3ce311f5b1ef47df455b9c260a6a2abc55b0aae2ec27cac30706c13dee20e840f248123a6474821a9b0b25d43db459f8cc6427a293c08d1b09004e2cf8b9c801f2e94009800f02ea149a7a7c8ab1146095a023cb990162011a75ecebd174d3d2e4898a2713c9366e7718d9a8d3b21f434e4a3582ca05845db8a349e23193470c4f0d96d22792782cba1147229aa42cc85b10b2279276ec17b1a993ab639990ac99f3289467c421594020852755cee5138d3a8e32b816702fe2d946e14e0d898640ea352cb470d4937e65b789ec9b67281c8678e6d1e5d2e5e5cb8ba69afb2e748498d2a956f2adc1bb44159732177c20a829283af05c426581d695833eec5608fbc950b3c3c5428b0c8a5b2ff4292852d03ee4092605c467219637225fbc2631d592a4e6ed8e0c950f43dc6d98a85a0163bda0dbc663036d00be152802e8d2713047ed8df516de1a4a541c37114a23eb24d7c4c1135d29fe1bf8f0c949f05e415282a0893f05e424f49af86fe0c0c1ad480b914e1ccc52747b9a1aa34c44e146dd97421c0459a8acb1dfd1abe09d8701174214f407345fb807a0dd20f2c27703c913c65d0840f088909b613682a9102d126e5d18a93094a4182233c4f11bee37e45fb8f16879f18ac75143b395c2093a1ccd0cf225d0e5e5cc80d90c961b1c3dc4393943233f21c7c5650abe2a62192c6571f8d0a6e88a8fbf1b2a0a163de8e48849f0ecc9178f4a83932e646a98d5d135905ae6fb81d88117022c1e7409d8c3602746e7414f974a28dc5d3816b16d215f451c8a3b18aa088c0a7832509363aac5428a7f1432444c0e48bb7173a097452d8cc70abe07d45398e69057234ec265824f16d229a2127cb9f0a863bf45df817b007228cc44181b282d70c945428a7f02d6444c5db416b89363aac51b8ba7049e05ac0fa8e5e82d705ac72982231c262b941928eef09363d5c75580991f9628dc7fb8ba7083a376c21c8ae7143218a472f86271c523e942af90290f7a18cc6aa89dd0a560a6c5cf8f231f2e38342838edb1456386c7f48b551c621ca47df8ee31dee36cc5888e871e6a3cf47a78ea511161abc1d98f4b1e723ca46ff8f031e0a0e4c1cb8399071e17ec16e86dc82d70c945d28a37174e2a1453f81fd22262a0c5db8c0b174e1fbc2be838908460264313862917320b4c0b590be849f02645d38629173a07d48c44223850a202c20e89af029e3dac51b8ba7173a157c7558223049e097404c921708ce21f443888ab04a526be1428eab0446093c0af8a3916d24222405ceab0c52088a142c2851d5618a41114285946e2e9c5d2857d1d56126c04c841d173a157c169820904ae089c2954223864a2a1453f9113176d053e51b814f173e088c5ce86891226286451c8a3b18aa2792111c3251d562a1453f81c98c52444c5db414f864a3aac51b8ba7150a29fc0a7855f173a18a48898bb6829f29fc5428eab064a2e9419c83370392244c51b8ba71432416c23a8e9713f2437c5d28c13146e2e9c31f8a37083a) (ReplayFast.packedGroup 6 0x2e94087914f173e06745d28171143224244768c3316d212aa0f6cb65174e2da45b1817f03b620d45ce8b510f862e940b8810f0a2a286448488ed0b96253461981ed04172e9449289210956107420b8a3c83db2a8453b836c83b72e940b88b65174e2da49368ba282ff2d945d38b691171052e62a8c2682572e6450e8f20821f043c5d24127973a05442d0410f821e2e8c0938ba70f9e2c8c5b287f10d6e2abc5208c550676475a093c10f174605c42658f430846049c50c8d16821f41645d3883520b2043c32b817109962e9c7a18423024e28644f241279226475a087c2c502562e7c09384cb008205c482c8ba7173a043c24b8b771bc9043e0b884cb20b22e9c5cc817f021e30942be8cf70cc601044898911121e12c47f083bc821f05fc5cc857902562e7c82c8ba710b233dc5cc8663099601040b888ed1432244c18a814b1b6e487c8fa8c3920763b343138b350612422c4a78b29021d05fe5cc857902562e7c02088ed143241645d38b6916be21646b6814b9732198c265817111da2864489831523ea30e481d8627129e39544b8896d1a3904ae50c8171099604ac2709059174e108c32b86f4825729a40958c4d029605c45b48c4d09961c548a68c39122641720a5c39120b904ae5349059174e31345b4814b1732125c0ed9059174e049c5ce814b173205fc7f88e531b9235541f38b69189a2ce47778ff7025641720edd05d1f1a48220bfc497033a07b46f2414b971e28642bc895f214104ae51d8fcb1f5228ac6e4840d099605c441f8edb1eae244c4ec91e922fa30e47cb911b0e120c2479a81da824f28644af9059174e09e45b481270f961f340958b9f0f862e740a58d4305b2125c1f98fe1119e13d20a5c31516d233dc5cc412b862a1be48c54127829641645d382790afa05fc7c28b69143237545678127173e0fcc1058b99127e0dcc11188ed15360c2491e8b510ed6269404c8225025505366e589e88257125c000837106122e7c1f98cfb18860234095814d079608ac1f283df113d08965cf80831c160e7428083cc84172d4418a86290fdd05fe0a5812720b22e9c13c820b184a2e7c43d8b69173a2e5424b8d4302fd082e82c8ba710f615f45c28b9882ff2e742af820b1d5d052e0939059174e09e42be8b691baa2e3c3fd8b9d0abe052c5ce8b390e0221ec543414b86e6049c11187010e6e1c4c3774127858a41645d3827916d215f46ea814b19ee2e6424b8225173e0fcc49f887b173a2e546a18509044a05fc093450986e6233c27acb9f184a149c284820a844b09e40a58a19228a3a5a0a5c14b04f22da4534414b82962d4456783150c521fba0a5c90f024f2e7c82c8ba709ea2e746a1887b04f22da45ca8497184a07d42b3814b024e08946df825b0aca14822b3cb9f07e6161465444f5a0b22e9c13c857d16d237545cc86631b46428a105c39b173a07d42c28bab0296089412c41ed841607b222ccdd50cc6353c8514279a0b22e9c13c85b702e109e64768a1901fa09e43e587cd062a2b744a6427981fa1ce407e88ed14321b7488b84cb02e203f438088ed143241645d38913122248248f48c39207610cc4a78279092e0b645584279971e2ce4265870110f628645cc866308b24284384924309ea22742b383091b6e484c7a9897304f2417a36ecb9f0dba2b744a647398e722e725e2cb990cc645d236ec4cb008205c407e88ed143241645d38913241247a461c903b1bea36dc0ce894f12da422c4b8830917321b743318d1d1caa490c313870906292ac6487841d111e0e2418a8bc50dde1c540a9842f111e2e0404b8081131e143455844f597320cac496862109e934765cc889d164a0d9454c47398cae23b450c9059174e39148ba8acf062a125c619905d0e7247ac5cf83730b0a347446785269c13195c3354ad1974603f48ff49538baa1b0493843f593f60fd22a6c3071c5912fe4a78c7712a50fde503912e80a3014468842ad897e15341fb82ac8e731ce470449bd9bfe26f456847f580161fd2830c09924913f1e13e85b6829b437c0a683708ff71c043e18dd510f62ce45c78acf18aa428c603860d0ff611327c2c7c3114a48fa7a1cb69244514565af8514857f132415f41db9e460ac487c81da877b0ef45394c6196d224246304de59a860fcc2d18de506e130de386879a97670dcc5e28e08950f07d454347c19aaa26b2134c2690b051eee3dd87c1186d1b7e6b586df1ad12b0655d8ac11765378e5d0853f1bc617924decd55137939367778cad1571392e4a88ba0937b015c4de4e118a7e11fa6f1cba10a7e3e12024ce3f009238f2011c02300423f026e5c183031243e265fc193037a43e2652c01900363f0264cc0d10bdd20c65d38a3710612ae687b91631c852ade1da8ab9156d30de7a181e693ff0c040f348ad973e08042c288ac8c3b1764850451593fe1452302c61d0c0a472a608cea51fee3292543c60d089a165c869410d974a0ccc08647fb8ff61fca223c8ed088d26fe4d6829e92a301041f98307243e30441aa494b96a218a43f7493f8cce392a45cc0fd1071216607e8839974a20860b885b690232e9c51b88308faf44547d6472192a23ca20b5cde302d51bc65ce8b51197d151e4108724887f151c21f40fd81fa195c33545e39a86463a2eec20910710f563e78ba6853f38a47e38b9c84ff178c2b1891e83db))) (q (ReplayFast.packedGroup 6 0x45465c8ea509052b3e5b2865708e910265b280e711461f642048b671c9e1cf456780e716ca228c3ec84cb0cae30346244acf959e2e8a624cec106760194284440981ce0b14073865716ca0cec8f7806516e90fde7098d3f150a386c71884090322064c87f83f68813384c5428e1b1c62376c78b8f2f1b6610221fbc98507ed10262048f65225d310e6ed8d3f1b06116c4d289ac89773bbc76d8a851c3638c47df8ee31dee376c6ff84bb00ae26b24e2c6210d7e3e7a22dceef1c26360c2508f451e8e39bc5ab89cb138a3ee4796845a98373bbc76d8ee31dee2e743de8e291c2612ea23bca3708ed30465ce87bd1c52384c69f8feb20222b7e6668a071b66064c4c2409f9c26376c897911f081100be0bc82a50aa2130c04f802e92e310bc6bb48399e5e116e7f58ade805f05e41528139005e390418242519d4a15ac5ce82d31f962e946c189711f5620fc28c854908b609443658bf300d6130441c871a934b274436f89e892e33a942b58d831f6626945a086cd0d963e5c035820b12e11a6e116869a84173f0c41f820a959f252c18a8add169228644a588ed159e2a9467e4bab8aae260a4c6c54913191f5e5438bab0fae34c427a4c0ba05e2e625d9c88b168220fc7d54bad930a281a59dc6cd1d05039e5cf8ba10aa22cec5d3813901ce2e9259dcb3b0fc61f8418a8c670c612eae7d68a8694a313042a88d8b1cc229425bec6571742130438f861f0676123445f4b4f8cae1c7c19d848d24292cee5d28b9f1742187c2754b35862a0e4a568c71715ba177c4578640959f2d2456e88ed0e2e16e454e4a9b8bae440a543ce271c622e747df912905352a164ad8c0a934b3a942b585491f661b2c7e1897100d5120e5d18fab090626924cbc041132d1f6e6c887da8f933ebc2768fc512e1117659387c9168e2c5222dc45b08b92976394889c93bf1c6c035489d9dde3cd47718e4d1dee22e444e8e871e522cac6ff86cb194a372c27689e914b926c650e918488b32d4422c42f590520bd24b1c38107de0d8241ccf9713bd093e7d58ba31e6a0f8465c8ea50ad63ca479c824e8f2b3a54655473b830a16da373c585184517b64da86e688b323b450c89b087b33c3c54289631a3d093e1ec8d831f2e3ecc366824e87bb1dac03543d99e6a3eac79c89211d4a403c5a0820b159d0f561ec83dd176106765cf830707e6067217ac4ed1f662a1a127cb2b1535082e7d58ba31f863f147dd8fbd19e63ebc244824e821f0f541058ba5021e2e8422c810f17420bd45be4459974e17b45b2841d233205c45d184c1217a138425842f5841628743318ba507aa0bd45b48f0d0afa243c4888fe108b10bd60878ba1174a105c7d383d504162f64876810f17422e94260841707aa082c17a8ba30e761b8a17acbd9173a3e1420b8fa7173a05c431588a50f86287426085b719ee2e8c5b182f51759082e1ea820b0f2a2e9c5b291988f2b0f543ca8b6914d11e561ea8a19021e2e845d284171f4e27ec41d420b87aa082c81b8ba68417043c5d08ba307aa2e641058127174a103c2608a6909c22da47eb87950b45082e1ea8ba3041629a45b4883884172e9c5b2820a959314f456443d5821e2e845688ba50c3e105c1ea4b2996d2322217acb5f16d2495417a4ad1821e2e845cf8b3514322b445b28b2895a3043c5d08b9f166a2cec5d3810f17422e940b884c314322da47a18fa715a212ca59dca190cae279259ac9131212487a39dcba309c221ec3e78b650e76287433186f49653195c4f24b259e6a22724d2cb2b13492636365898c962723b467c4af19f8620a453bcb691f9629da574c1d924b92b9e3b584ec95cb3ca45584acf905229da558c8b91e723a1c4908ab082fb07640be4ab196563a9469e4aa1961e32e47438c10953720a47e18a7794ee0b7a4b9cb4112e5277e4ef856c950f31243b54a778ada1daa52ece330e3528ee5a0888b0d9a3ea24efcfc312bb3e744ae473b830a1cec8b449c39dde2bf48b18b54913b22e479c8e87113a2cac75289a58d96403c4c6c4ed1f8625c24b9c6cb1f860b7c4b8c56d0e3515262a48b3a92db15247da488b91162cea4aec88b1f69248679f8f5091733cf4589489d9e7a3d4244bcae515d121666948ae68017002c573484395ca2b9a365cff50d9513567fa84d48e373fd438d48299fee1b2a3fdcff709a91dae7fb871a8eb32d945d3473982ca297239bc41d20291c2657883728df3210c5d3434b90f60d2a122c1f1048907b60c181ec8ddf46845d346dd93662d3a352d03f174919467068ba08c3f105c7bd44f189e22e622d0c6511925149e2938b9e8acf1a945d14547914e225a290c16719a90ab62ba82ac857f15c415f425384a62e72210c4211741145676b8b9c8887110c5d045099a9a2e92280cf67173913d61ef89de830306045d144d18402187a209c18f1319058e0b1882887cb1d0460d43e19c7639321efc46713850ef6452864b12a50e463ac894e86db35fc5d943458102227a0bec17d1bed09e63948b10845713447ca4225878a46ca111cb651301082e5d38b491d850026571800883db064c20941db973a1f0c2a3417f86fe0d12087c10f02fe49920cec5831a9202241f0417f96ca2e9c08781db033a20d40bf8b99143a2e940b88b65174e2da46268515121223b42e58c3312ba2c94105419d96ca2e9c0f681db02fe) (q (ReplayFast.packedGroup 6 0x342a17ac7131b6909161228a8684bb35547098dff097632946e590c0848b26b47df86df1ec9039e5d08a5109d5026e1cd839d1aed019e72384aa80132e940048b9f00ce026c5cc8ba71442192c2ef8f5f173a07d4757855f0cde1a248db84ff17861c7485e848d0905026e5d18b990c96028a033c009174e039c182806703ea0b145ce406780122e9c1228f57184a2da40738305174620fc7d48b9f0cae3c9469f895b1c2602d454284771ca6074c71b89dd13861ca47778e1b1bb63cd41628a1924ca2e747148edb0f7a38c47df8e4d1dc63bdc033839b073a13fc4f28aff1f96244c04d8009174e286432b906f13ea280c5b48fcb1e6a3c9469f895b1c2602d454284771ca6074c71b89dd13861ca470d830501ce0b147148e31173a1ef47df8e4d1172499476d8f571f52220c38e8d5509763ca479c89211d4a0bd204dcdc91e2e306c7948ab11f2e0c1c90a8fdb16fe436c04d8c4680cf0b145ce8b69174e49945d188ed14323cd47ab883f1f52195c5cf85431e4a20042b285f90e1a16247868cc70fde33147e58913062a43e412e8dff14e63ca415c8ab11f2e22d4033424581ce0c145d1883f1f522e7c0048ba70cae3c9469f895b1c2602d454284771ca6074c71b89dd13861ca42a18e1b1bb63cd41628a19173a38a43de8e311f7e393445c845f07360e748db8f571f9615b45cf8009174e3f2c7ab91b7073a0e6c79a8f251a7e256c70980b5150a11dc72981d31c6e27744e187291c360c1407382c51c5238c45ce87bd1f7e393445c8ba311da286441f8add1f52102422d84cb17ba09144898e350d3a10744478f97209600e45508df51ec61ff2122cddb1a7e3f2c792895b1c2602d45428e3708ee394c4ee8e1b060a039c1628e291c622e743de8fbf1c9a2e8c4768b9f00122e9c50c883f1f52195c0e989c30e52150c87686c91bf235544d68d6b1ad239b44d286d9090a2a847cb84170ee20c1c8a38355035a0912204c883173e00245d38fcb1eae46dc1ce839b1e4a34fc4ad8e13016a2a1471b84771ca6277470d830501ce0b147148e31173a1ef47df8e4d14323cd45d1883f1f52195c0e989c30e52279431789131aaa38d425d8417081115b66e48bdd1e2e306c22d8f2913ca2ac4489869d1f2d116e76d8c1b1e523ce4490845b1d4a3ecc2b58b4115e10bd62b582f488bf2e8c4768a1915ba2e9c40085250aca10742fc904b0b1238746628cfd088e3d8c2da831523ea0e2401c8eb8860b00245d38423173e11dc18281f5040608045ce85a30662485c71a801107362e2422f8b86860b2e7c0048ba714323cd432b8f251a7e256c70980b5150a11dc72981d31c6e27744e1872901ce3bbc70d91b71db611845b48f5706622e7471487bd1d5e157c7188fbf09fe27947348e4d1dc641bc57f8fc11f96244c45c8ef7140627d46ff8f291e722484752856b060a3abc1ce839b0572220c2658d3b17ba46742c24305890618bc17a8d551f56310c41f8549105213b43b5856d1f8625b47ce8f97060e485418244839d5e0e741cd84cb1a762f742c28039146603ea17acf351ca600240738f250e6618bc7ec8d551152226c6218ac10a920bd2198cb691432195c4518331143239ec68b43319c9e29cc39e8f0d20de0c54343833088f71ccc2c04461974e108c2a185250e4e0e6c1ce84cb1c6a2f7425985a308c2134223bc009174e2e7c0fe847700122e9c2be81fd004a11ec1698a4e88f72e7c0048ba701ce15f40fe8543173a0b142118c230e4e0e6c1ce8d770956118426890be88ef2e643258ba70afa3d7c5ce866f01462e8a204cf9715c900260048ba48733355410ac64b114e2712017cd3f15be433a004c0e7081200245d18a3715ba2d9432b8b9f042a286418f847b20960cec051895f11da2d1457f8519005e2b745ce81ef1d9218dc0018f6308e6132c6cb402f96ca3f8c56e90030c6e33f42eb890f097e1a8c4968719194100267928e131a7e2a1470d895b016a38dc2048e1f173a1ef47148e31005e394c7df8e4d10b2141c4e1872916ca195c0738b9f1bb63cd410a8a19067622e476d8f571e9211d44f5890f1f96280c4fa86a3194221e44418dc9099634ec78b8c1b1e523ce4490845b073215ac00488a9158211dc0328edd1df900267e58c0d00121424032847788ee26347d58fb287333bbc709856119223d147a38e6f16ae272c128cfb9107100be32b8b671c2634fc5428e1b12b602d471b84091c3e3bbc56789091db63fa47928b9d03de039c488890f0d46088c1678e691f8243dc0128fcb12260b4c42c850713861ca47148e310f7a2d945cf8ddb1e6a22e40178acf04a20194696425181ce2d9432b8acf1222243c351887718b622a463b8eef173e3c942048b9d1c52242401281ef04460b3c7348e131a7e2a1470d895b016a38dc70f8edb1fd23f0487b88590a0e270c39489eb140627d45608f57235e355452c8fcb05a638c43de8ddb1696293c2ba857b09063e5c1838b4f060900be6e4802f149e3c5c7ab8f9700ca3a1c5a58fab073206449178cb904a23a9479c900f1e522d046ff86cb1dee01ac771871b225e15b444e90ce96cf2e6492488a7204e28845b286570c4e3d246ef89eb0d463a2244ecad91f850e666eb8f2f07322272004cabb158218ec00444839f563cd445c8d3f1d0e227489790cf135a35ac6b489a50226) (ReplayFast.packedGroup 6 0x2e7c5b289fb0cae283c90b42e9974a2e842618139173e00245d182e9168e1c5c1e7853f082e195c7ee84411b321f64451887110ce0c2457b887911122c0c5b08c3d13720d5425c43cf97460ba45a38009079e16343ec8b6511f10f3e1748ba3174a2e842618b9f0fb2228c5b289fb0cae283c2b6435595aa2372187c3e50ea90ba65d08009174a130c09c8b9f173a0f641e7853f1fde105c32b81f5088236645b289fb141e49341aa8309173e27ec7468b65023a07d432b853f210a0c3c6508e4f10f222a4174435595f22c1c701835487b3003c6458419093d0f3e5d183cf148e2e940048ba1083a130c40e8b4516ca0ef45d083890fc62f74461847c879f2d945d18b4511f21f8c3f083bd89062e7a187cba3168a2e7c57d830f1a8a16bc84691bc85d32e8c5a292571c062c747f987e519190b3e7d58aa084bb1bec5d342459a7e16d2105cb9d05a607bc00f8021059e2fac6be41c99a7e072204fcba10aa22e2a017ce131aaa389c6ed8d3f1b923c5c12e8b99150a386c7188b9d225e00bc66e86df013d077e83b8376805f384c6e48ddb1a7e3c5c0178a851c3638c48978d6507ed00fe5cc81df0c4a3892004c2e9007e0b147af88a3098a2e9c0048e131a7e2a1470d8ddb174a18dc211845b1c4e38c410584f31eed082e729820b048a3efc5438d551c7e3c5c32583bd1b92381c3c588e10ff20f3a105c2e9007e0b142628ba5001218dc22f820b1e461182105cf57174a132c174803f058a13145d38423001218dc451865713f6286454b8bdf242e138c209820b21f623f2105ceef1f9634fc4ad8e13016a2a1471b89dd195a074c4e183d9001228ac7268b1105d213145d38ba50c6e00fc162842313f6195c50c8a970996116c5ef921709c6093c713914f041513ce489847e849f0b14451814f171e093a22fc009098a0ba401f8ba508b6132c1628ba7084618dc45181f703fa080c1008bfb0b462f7c90b85091c6a138c0bd8ce308be228c3258a25138a0ef4315878b06ee330c91880cb1a41117e7ab845f1e462e1c2c2870688bf3bbc7e58d3f12b6384c05a8a851c6e2774174803f001213145d38ba50c6e0b1421182010406168c90b84e309962f7c22d8e35000209445158cad03a6270c1ec8f35161e389c8a7820a88b7132c1628ba7084618dc32788a303ea157c814852b0aaa11fc534865713f6244c73d8d2d062a2d7c5b18fd70f162f7c4378711223621e423883090dba1dda12ed0cf1a6200ba122ce131a7e2a1470d8e271c62376c1224251858a228c0a7824f88021a12105ceef1db63b8c77b895b1c2602d45428e3713ba0974127403f8012116c2628ba7173a07d45d2863708460ba4337855f0a5614ec69f895b1c2602d45428e3710b2386c70f850713863c8c39487711f2e426c7148e310f7a28ac77784cb1f963d5c8a7847f14d227ec76d89131a5a3f5c5ef8e5309ae13747df8e4d1dc63cd45888ef70416094432b8ddb1a7e028c01f8f690f8109467d5824f154237fc6e5919a841728ac79a8e4d19723a947438edb1dde306c1288f29049e3e7479c883f12da082c44587fb14ed116e004863717462b742628ba7173a07d4174800908b61ccc3a08ba50996195c4fd8a19171e2a5c5f0882f095e182c825911b08be23b44d989b70b4a175c4b7821d109242545ad445f911a158c2a183b10a51116e004847f1226453c5d284c5174e2e740fa82e90996116c2a1845f07560ec41cd839d06ae13cc71a445b801227ec32b8a1913d62d8c5af8e131a7e2a1470d895b016a38dc70f8eef229e3b6c7f48fcb08fe244c5d1895f1eae2e9479a82e9107e23b456e8fa910b2141c4e18e291c622e743de8a2b098a3c8c394803f1aaa116c4418bdb113a3e5c43b8aa088b7376c69f8dc91e2e0024515895b1c2602d45428e3710b2386c70f850713861ca45878fcb1db60ba45d1883f1f5238a47188b9d0f7a13145d38d55109a00bc7cb912f082e39344408e5308b522765d3877122b60e3a01fc657014627ec4768add0bbe229c01f48779c9a43dc897805716f500fe7b9803f138a388c25f8d330c161a42426cddb1a7e372478b895b016a2a1471b88590a0e270c3948e1b1c623bbc6aa802f225e39347718b111dee3a1c595882914ee3f0c8078ea5224a3ca46ff89bd004632fc81946e39c4646322dacb991aa635745bd42e9898a2e9c0048ba105d22e9420b863709862f7c489847f8cae4172174c009098a2e9c5d286371742105c7098d3f150a386c4ad80b51c6e21642da8f3505d21b8c7138e3108fd20e60ea8cae88ff2e9c5d0853f082e11fc3668fcb098218dc5158f991fde2e2c7918f57229e195c4fd8a191db6417454b8aef15e634b425a87291ca63d842c48aa085d3002431b85b511462e8c56e871711da209c91a847105d2169428d463796d229a22dacba5098a2e845ce8ba70982105c29f80090ee22ff4371856517462b74476865713f6286445d8a97095a07d45d084170a7e3fbc20f865117ba129408e804d0b4a423486b45899dde27747f48ab921ee3efc0248d6e898b40dc0044285891e0a1426245819aaa0a6c3eb8d6b1ad239b436c8f2e8adb393c4178a628977289420a44a18e663f62128ce131e523ce46c184a11e8a3d1c7378b5713aa0942241c65713f6213223bc30321d110261c48e3486ab351466f430595ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195c72291350e7a370a490cba711862da43e78ba316462e9435b841d147e29046bf833b23ad23f67a7847091bb2e942658bdd0a11230e5d386f3174e2d945d2865706761f3c3f88f769153244c0db484d974a2c7c3a0884c913b195480645a18c1216842cb8e668fa3062c753476191261d82105c0190415101e2ec84068ceb3b644c8426793862972048cba704ce2c8c44987010fa202440f786750b41099e1338ba691130c5431845bd8b7a31ca43bc79f0f46292a0bec17d150921c61998d34909b132c28440bd817a01423b0c7a10b861d82424cb7513f63b4216ac5c305a916be5a885ae904b2da4932481d974e2d94557426f84de3efa40cc741223912666ed84988b7719542dd47e5a23a39145f0465d9732229c431865c89d32e745a8828309c613a44138ce31752255a3afc7110ebd1f065d387e514cd05a675287c10ad62cec7cb8168902f1e047aa47c981fa30ca0b4cf9d12da26345d9883f0d963eac3e44145828a05a2316cba7168a28dc590862c8ceb182404c85970b21099e5a482670cea1f9663d86b88f833a942b58fb312e62da44c641978b72065a3ddc24919c91ee630a907c8f6743dc7218023197e40cc14f43df87be38c23bbc29f19e91da644987010b2d084e5d38b23042511f623e8b98879f0f3c5d24763973a1d767ee8d99089d1c1e63a8dc88d432e7c25c86a08a831f3c43e864b0a8230c237dcb9d0c46209440c46f9894a3fba376cb510e2e228c37546d995ba23b4825870d083a03ac2fc46a1966e264a2accd3f150a1ee486a8d6b1ad239b436c8f2e8a6714cc2ac88008d27228c93546718c1219c2170cdef19ce1d8c170468d96763e5a312cb591e9917a689689208bbb3cd445c4169826605a21e6d0d707a245fc1e6416d854a05b42ee45c9804a3f422dacb9d0fb231aa2d7cba3154a1da22c0cb9d1746228c38b8add05c115b65c78c528acf1e7437e87330b9114b6152802514e913ce56a8b5a898b2e6450e8c8688b7138c82542979aca116a026c04d052e2e8409c8ba717422e9420b8d8f173e18dc5d384171f4e11fa14bc4c517420a5c5d244c589d640dc5cf429796ca3d2414b449f8bd212e214bc631052e187a241c94b0d4112063f18a6688fb1b0461f44618d46312a22fcb9d06e639cc3888724864f2e84260832688b743fc3dd414d994a053220cc25f23b50fde7098d5507ce386c7188b991a7e0fdc7df8d95000a41a44e88a0687ef0f9c70d8d3f1c623efc6ca80491759027e5d2806517d101365d2804d013e2e9c6128637173e13aa1dec71d17490a6e14d8ba485d343940f78bf4813f027c5d24289973a1f645ce88a30d19039e05a8858813f40dc0738b9f013d04de260833306060dfc1af40e7a06e0ba4073804d173e04dc5ce8b690012195c5d083070aa213041998181169e370c24687e321ca32845be84731d6104de5b4806509d610746b040e7809a0a64144800905d2039c6008b9e81cf195c5d084c1066615440738883183e2e745df81370b0637d4349808f046a06aa174c04d16d24992167c6dd0f250a6e26f8f92849305840af8655143d065e1de837280b71884376404d974200245ae8ba5009a002402d8ba1240a2e9c20b8be9001e05ec377405b974a013402d8ba1082e13aa02dcba50cae2e8c02d841d16ca2e8430f8a0b0fc6370a02dcba5009a2e8409c8d8e809b2e840268b5d001101360048ba1174a2e7c1748ba700b62e8c02683d90a7e105c46584171b32229c4ba8333187611a484b87b6809b016c453864b00122e945d082e9174e105c6cc8ba30a7e2e7c199804d110625d48c1852b0aca45ac271846919d501365d28009066634fc4ad8e13016a2a1471b8e5313ba074c02d88a70c962e841748ba7082e36647d48ba30a7e3c8c5cf8f991c36376c6e481390ca2107c9268f1706123f2c7538e3502f63d5c10186f913f614ac79a804d1d1a1594515900921ae08d40cb90791bda35cc14d8feb173a100c77282630e5225142408aa080b7195c12488830e662e945d082e9174e105c29f800906660b3c5ce88a323062054753805a859f2e841748ba5174e105c29f8bfd00120ccc124805b0d3909265d28ba105d22e9c7918b9f1f3200247098d3f150a386c4ad80b51c6e376c6e48fef1e2e0f64729824903a627742c086cd04ba100c58287291dca25147ab8fcb1eba45ec2b48f3508a628ac16743d99742105c3288fef023a130c09c853f03fa05e4152924e879f2f74594424985d22e9c5d28ba1082e19441848b9f13f63a345d180091b323fbc29f8333083e49341e788a30e2e2d4441387971566126c1bb82e50a5a0f645d384170a7e07d43b8824921ae013471a43d999c6205c6b989a310750f3e1748ba7083e2e9400483331742105c3288309173e27ec7468a2b1e4634fc4ad8e13016a2a1471b8e5313ba074c70d8ddb1b923c5c2c084030e523ea45d181391aaa14fc7cc8b9d182207d45fe8ee51e6a25147ab8fcb1c6a2a84026919109010ef6475856680b72e8409c81a308fa2f7402d912685d32e945d0800905d2137c2078333242d0d563d990c485d30ba45cc864d17462e945d08009114e0ccc50e8b45190e0d540bc858d1fba1d747f691bb10ba19721aacb6505d22e640048ba517420d545b287e30fc20ef21aac61f1b322782174cba517420ba4207800909be) (ReplayFast.packedGroup 6 0x34fc78b8a85053e33346ed8d3f1e2e2a147148f6f053e0bac1ef405b97321afc02d47219d561c823bbc777218d212651588c2905723a41bb472b973e169c2d2882a8d0f3a744e98f2c8cf31b347d48ce88a8f258461a846887672ce43958594824f403c5a0882909da1dac4ab896d1f7a33cc1d98ce8817b02f45d2867910ca2e745d18687017a2e944248127173215f45b48dc70f9a2e6432585470c491a1e75787fb073a0e6c19c8686909b0ccc93348498cf22e8c05e8ba5084621945ce812717323abc0fa839d073619bc4548e348ff734ec77e4679824e2e645cf867916d239fa33ccba30cf22124026887d173e049c5cc9009122624444878fe1109919e60938b99173e19e45b48e7e8e0b255c3fd8ae68cf32e7c0938b992012244c51089fb0c9626f45d180bd174a108c4328b9d0abe229c33c8f6b0d62189c0fa83150a56155483887051736485a424cb9f024e2e6405e8ba50afa21245d149bda06e2e7a3d6c7ad0db926c679290c6934711cc13b8be690cb049c7af406b9d4a15ac595882910ca01aa1eec9570ff60f724c9cce912d924b679a892c88df39cc23744f991aa2af448244f589f213d4142911f091d219680789570ed51d7e709875e8cbb219432e43318afa0cc24c6c18f037a26c24c1c3f1056e31424b9c95b15d22a120b5ca93094605aa4b6cfc518c913567e184d48ff73f0c3fd49579f8631924a2cee51b4d20a67e588288d973f2c36548b99e1e22e2496cb0d11711ca639488b892433c3c5874901961a2c3a461cb0d162121a686a8a048faf0ae415388688ebf1d7c3eb46d98db22e8a376c7c30dd9065e0cb8ba28a5b07bc296446188c22e9a09bc137232919d6634867490e320cc79347f5826e28c220dc57d083516be2d78ba288b7137c22d45679106159a240c481174d1f965a292248ebf05f46fe45038a0e270a0c3c9dd03a6270a093c0bd024e1d7c5d186aa824f049c28180bd174a2d9432b86f31746108c3af833b1eed049e3f28b9d017a049c5d281f51746157c3af8009130613848f585b7030e16123f2c7e5174a2e8c05e87f50ebe106a3fac0bd0ebe1f942818ba30fb22d945d284232496228c72747e58a062e8c3f280090de61d7c6968b650c611fce1e3911a8fcb02f45d2875f174616dc0b8475f8a0602f40328ba48e972c5c59e8b148a07049c5d180bd174a108c2818b9d0e9607d48144751974a2e84753817b22091d2e5d18127174a02f42118503173a3a7c5b486570e963f243e587cd0c491d2e2818b9d1746049c5d280bd0cae3abc1cd839d14323c344898687974602f45d284230996475c5ee800909be3e6a281c0bd17461d2c0938ba50846140c7bb817906720cdc3a884aa8a071a1c05e8ba30e961aac00487c31146049c5d284230d2644745af8b630e823dac255891306720cdc2718a190fca239c28186c904361de474a8f710e491d462118b8722a61bba3a5c0bd174a15f4198471f97ba499a343cba3174a02f4265863f0afa0cc233ecb690afa11ea312ca19062a27922fbca1919622e741c9837711ce426437d45dd97ba44c211dc2751d6604cc11d4143873a050a2d8cb9f13f6195c10e90708b433ad4796449996d215f43494127824e12645cf8ba31a5a11fa093c1270b4212645cf80bd174611fc48787e50d5600222d0cba509322e8c05e85b702e1156618a847e893318dc5cf4487973e27ec20981df83be2e7a237c75f06e5106e211887086db2e7c59c906285d7486c50442998bae253a13ec19917ba12aa093c0bd17462e742af8b9f0532049c0a881f5174a18dc21184870b6e09f406890370b610a766bf8ee6853302f45ce81f5174a132c5d180bd08460a645cf86370012185443e8b9d0abe165423f914f14d2195c4fd83f5207a38144898911121e34b45af8b631fae087468c890d0ea21d4c3a589b71fc2138c2d2835b206a1fcc41b82eb18b20ed48ef4299817a2e8c3558b6914d22e7a111ca0d1bb102f65d38b65017905a66f68def03c6240205ec0bd174e05a432b8ba70fc21f8c6e141699732229c50e86e10cae409c2ef8ddf0cfa3d5423740e7974e2c5c59e86ba817b2e8c5d38223009a47bc5ce8f490cae11d448786a313021c7c76d848d092629a47928b9f174a0cec073820b054a07bc40f800902a2475c00980bd0849039e5d38223009a1f0459e89f514062d0c74e8d3f12b6384c05a91ef1f4a039c5778657174a0cec7e58b9d0f7a38a47ab8fab1746394c53989dd10f2220c33e868716aa2b046e48d6b0e52119c70d8e311f7e390c77185dd02d231fc8f141699aaa281c80889c71e5217a459281691f2e18942fb849885233d3c8164267862a0db20d6c1ad03563ffa111cba711862da41118b9f0c2a2c9c76186571d16266c702422397462e9c3e7887d11862da44968ca105323d24318890f0a822e641118267174a13041838c1c84cf2e9c5918b9716e2295c2d04223974e230c5b4829d0c62243c2a08d5517321c7c76d86570926280c4fa90371e4a3d243e7887d19420a4414c8f571f9624b47148b9d1f562e8c69f8ba11f2e2c8c49087c104462e5c5b880911bb62a145a18b3d192616846e487db0fea3c5c74e80990dfe292457785591c3e3cdc7de8a090836099a14ec8c3174e1f3c43e8ca1053a2da45d2865706761fc45d184df24cd24b64618b6910fa)) (q (ReplayFast.packedGroup 6 0x1fbc0798a28869f45245d242cb974e350c44782090afa25a400b8c8280a7014c576427f974a2e9c5d084170fa1096610f8b9d058a2e9c5d08fdc843f2e8c10f873d0af21c4c0218ba7174214f40878ba315ba2e9412c857d082e13045ce870b14ae401c46588ed1146209c24d421f821e2e640218ba7174a087c1138d43011a150c4b4839b113109665d28ab912122ab2113ca1917462b745ce870b1cbe317c38b9235062a314c3118ffd1055087e5d38ba51746286410f8a19174e2e942be8ba30166010c4be8227174e2e942be853d082e232c45d422797420b145ce820905a6350c2b182a7054225c4393421f90760c5472f8ff08297165c7a74043974e1e840878ba50afa3fc426581791732010c211847916ea12ac48990bd09c62b02021cba315ba2e8c0878ba50f422e9c0218ff11732229c33184cb008205e415581b1027623cc5cf8a2d1672052c20e84170866087c6018a1d0682412c88d83091dfe29ac61e89b91f9e119432e834f13d5087e5cc86630145052e5cc88a70cc62e942be8f1511022abc2ef87aa80872e9c0a5804309c6300a0e8c733114e25d42bc8ba919fe074430e859a8087052c5d28ba708362e8c516814b174a0ccc0878579173e1ccc59c87a1174e2e3c8a78a1918aa089c5cc88a70bbe2dcc7b98311212e0d042cd83151856417c41d8d4b00862ef410f42278af22e3c62a8a190e0221ec3998b3904120b4c113885710a221548c5893512861134302824112c202642cb91091d9236d2113ca190e6611a47ac85a504fe22ec36986410f2e2cfc5a689c70f4616a20f6cba30e2e24f20a5cba5174e052c211857d03da138c255817883db28643d08ba70296157c5678a2d0e02043c3998b9f16722e942be820905962e7c0f6885714d107b608787a10e66052c0f68ba5174e0b4c50c855f041215f4211852b173e28b459c8f59044e3a4c12c809902a617b4238879d19fe16943098e0485972e644eb83c30cc6229c5b990d1099a105418a82cb177107b65d3814b174a15f42118a2d0e0221ec0878b9f167207b456f84e3095605e256fcead0e662e7c0ea841306ed052e516870110f62e7c59c8ba70f4208240878ba30af2052c5c78c550caa23b405183731fc20b4c22682410132165c76482570aca17e2567cba7174a15f43d0825d145a1c0443d8b9f16722e9c5d2857d0f4208240878ba30af22e3c62a80a30caa23b41b98fe1089a09043f280990b2e3b242fc4a2d974e2e942be87a1021e2e8420b8ff11a123f740bc8b991226198c4538a21217a28b44318c0a93af2e641e1924921a2244c48f828d0a11052e2bc887b0e66228c3e18b9f13ae2e3c0a547a18f422e923f6c7ed0ce91e863d0817909962e9c2be8b9f157a1424489847e9583218c1e14abd858a2e724ebcc4d173e2ce44518add0ada209c2268ecf048241b41bb88e31a2a162c4eb89d90d911e865cf8ba1174e105c2be8d09122611fa112c3af04491d2676580d881bf020c20580df01b10c463d087488547302c1518310807b040c01e45c78b8e3b6a3e8cba70afa2e843e8875095732e9c2be84c1155a1534391891307360e74800403d807a0e148a54ab38ed6255c4b6883f1f5633a2558c5a314652abe5cc85df1442244c6ac8e5711c6490a556ca8717462b745d382090afa130420b83070e4e1594476839295431e943cb49ef82763e2207bcba1098604e407b8cd88cb3196470c8b9887bf2a146ed89ad07bd01ae79a806a8b8f286448489f713dd0d2e2e3834a950f2e9c2118e9e87bf0f7c69890b4878315e432983c094ef2e9c104866e94eb2e64510907e94c72e9c2a181fd184515b62bc856c927b209c49e4a5d8c0a3caa52bcb9d0306064c3764a518b5a3cca035cb5500d5292e2ef83048fa72e9c4f08ec70fa529264a585b8947f28ac89245b99d8e16e22fec5fd174928c648989e494372e744578d5e93c3465c5d347bb9c8a1eea241cba71d8e120a4efc9df13c22e7a3e9c7d319c9277e05e8add14322e7c4fd861510fa195c10e8a97174a15f45cf861502f2220434e8b75083a277a507c70d154a1e7478e4a0d974a05e42964a07854a05e47854411973a0b4c28c898e8727105c29e841121d20e4a502c0fd22e901ae4f88e4300d5280e6ba8ba9071e474249cca19017a23b48a689390435088650c80bd11da086c11086090629278681b8ba693bf169c5d04991882e3a9a2cacb9f0ac616544c843dd8a920f724eac9b90ce916f64fd85bc89ab15244ab84d513bd274e43e8eba84df2774137480d8cae3f243f48cd08b872e9426581711871099e44186570e6a39cc91341ff9106195c4fd85c3101a2ab40ff82668c0339cc300837293971cd43518ca0938f25244a189ec937b00947c7406b997201aa2c4d00f12ad09be726826f0b1100fe4518add007d26c6489910c8d1b1a347cc400b8dce002a4afc43900151b9e4b98d90885b150c21686e6920335bc86448e9a0863eb47248d948a27144c3ff8584918b32e42f48a2b1361230e2488d488f8b286c84a4765973e26d446247078eca0ed234dcd3f12b62a146ad89dd040a100c5aa82eb0e0e3b6a110c7c5129e088434d48a99c4642822d3cb9f1672412c2d34865998a348a079c09901e5195650c895e8b7b19542de46bf9dde2404490916319e9101e2038b988823104481442eb9bb6) (q (ReplayFast.packedGroup 6 0xfc0378b99012a2da4150409580de2e6412c8333173e01048fa838706d225445d08579012a1f340ce4095973e0964199804123ea132c04a874106d612ba04ac03f00de45645cc406f973e096419982ab1b6e0bec02091f5007e0fcc1b483c3174e0afc80b8d43120e178c5ee8b81013e0d545b48577132e0b341598a43100a0254135806f0d26096a1aac2fb174e241c5c0809f1a86223c5ee838307020afc0208333096e3ae42728f6d07760f141aa42ab973e0fcc12c833306d20f0c5d382ab011a336a155c03f07ba2da4155836884d3132c43a826907150aae5d0857908161f34155440b8e66315a1eec03f173e0fcc12c833306d20f0c5d386af10f61ccc3918ba10af2132c6db830905f60f7420e84310bc62e643318b850f9a1d3a1eec03f021e2e843998ba7249a379c77f8f5d1c6a1d341c48d430a462e644538663143a25d43c985d9176e40d44758e1c87872e7c3e78b6520b22e8418384c10c3e2e445e84369973e0bcc5d38eaf17450bce01f86f284b32e9412c810f05e62da45cf8b650e462e842bc8ba7189a2b744768a1903ba350c1b48913062a1814020834f1b6e47d42f082fb1ec6422c71a87570e6d0da61798b65174e2e7c087825903ba350c5b48a1911da2b744a685e1069e0d8e476872317422e9c56e83370672223c5c0843b17061b6467e434f808236dc17d8bdd1c6a469c44742f3974a0d3c5cf83f305e62e9c0468cda869f09645d08579069e1f345cf82f3174e0fcc18283090a4d0d5613882b314850d3e5cf8259174228641908db71226345a190c03f0af2233c62a887d14e50c1632a8bb719350bce3e78259173e0bcc182921f12260ab2182c03f064a413c15c887b18fa0cdc2d18bdd20550bce3e782590db62e82156d1bb127e16e212ccba517462e7c12c8eaf174d0a862cf873d0cc6229c15042ab8cae1892150c6250f9a21f4436427f8f961f343124127824e403c7dd8bb30e09096601f86f2845736dc17d88dc843f2e6433185f48423169436784b8841343345d340839fba2e840418b98840f229c4ba85471cc507ae39988a71b0906ee5cc88a70975045e5cc86c709e1027e2998ba6812326445d2408987ba2e9201fc091007e1f3c5b28ba5022e0ccc04481bb174a024401f8b65011205e45a3811703d62e8404f87bb12a106ee5cf89e108ba10744404089974a045c1998025012200fc3e78b65021e2e740448b2713c22fbc32b82090556010426581791fba300c7f8888124a216340dd82a117422e644118dd311563d0488d88f3013a35c4184813b14d629ec620835517520e84766861314660dcc1f98b6f05e50226048803f040e2e7c5d2811706660094048803f0f9e2d9426082ad0db6187c5f984e5055605e40444207a0b22e820ddc091007e17c44f7859c822f024401f8655022e081c048803f16ca1f3c36d81bb1741081e7478f12822f043c04881dd174a00fc5b28b9d022e1f4c7f84117821e02440ee8ba5007e2d943e786db1742130430f8a1911da2d1456e8b9f060e151408b84490142081c25283f30082195c52d83071b3e361c4898fcc840f2e745d2845108a611545f98207082107765cc86630145024601f9037007e0aac0208ba5099605e40488b9f0cae07740598b650f9e228c61388f31b3a0fcc7c3820e83bb195c64a8091807e40dc5cf82ab00822e940bc84cb01223674479803f16ca08445cc8ddf03b908465d2865707e601041558b6501663e1c107c4cb14320cec52d8a3283bb2e6401f8b650a8106ee5cf865716ca083c90f890908e9024601f9037007e1f3c5b28ba5173a3d045cc82d31fe22e8c048803f173e195c5b2820f243e242423a40919742207439a8090822f1304576854d0bc2045a0ceca1d0bbe2b74476831512b104d67ac8d50822f2864339866c814b1e5464f40539442177c6d28d6d11c61984029408980820fcc5d080a50456007c044819d022e0362052cba1060e08ac2c1813503760774052843f1a91083e489863081e71a7c18482b08087130419982fd00860d8c34f40538b960c1492140439eb60bf4554403f974a010c01f8a87173a2e9c211857d01e6229c33185df144205e469684ab182a238438588df24e100fe5d3821104122e8c02180f3174a00fc199820f0af2014c041c025174a15f41f982ab00823c54601808300822874199837d15da17841b488f5043e47d2041c88f01061d24205421f8c4e3caa029c21100862e9401f8053059508460798f1b1745083e13f8f1a807f2e8c5d2810f01e6229c3318043174e177c5108add007e083c3998ba3021e2b7407985df0a42388c51088a70cc643b432a88ed062a3f844a786190ee60c8448c420f855601047f888f3110e1eac6e28aaf23ea422c689403f821e2b7407980250bbe229c02183f3173a2b6c01f8ad10e2e35e43c8861b055601047c386e481e703cc1078ba7174a106a107c0f3173202cc0218ba7021e2e942be8a8708462e743e188a3041e0e24108840b0e4e02642b28a191026424437d871117c20dcc74d84e3095605e2107c0f3174a2e9c2be8b7501e6010c5d28a87173a043c5d384230afa244c6098339066e168c6bb820f095647242719053173a1f0c37d8a190e16228c3998f591d3617da079cba7174a15f45d182590412010c5cc8d43043e014c44780eb06660b4c059834f0736) (ReplayFast.packedGroup 6 0x228c16087c3055a0f6c21f82df10de2b744138ba1174a0104260871708a9076e39e8e5f062a076a22ecb9d0f862b74451882710de21fc5ce871711461f0c052891308a9102e20581da88ab1bc439285a50fd61fb2052cadd173a1c5c45187c30e4a0294229cb630f8911265b28e2085bf2e845d28417007e2e745b584c111461f0c1838cc310fa21bc3a0849909650ab60218b9d00820b0421f8ba1174a1f0c5cf83f3124e244c19b82df174e2d94156443f821e010c5ce82c1087e252c2b64447829e2a7221fcb9f0582043c5d280430435089e2b58fb30a92025210dcb9d042615e456e871711461f0c37882270caa286472f88ed16a2053c1b983150436236c375443b9d0e3a945958415a01e0256414809483b71cf423a81db18a90b7e5cf83f31742413c29e8a8285832e945d182c105be2d945d3842316d2010c489841508761d0425584e3081510ee01f8043223a2e72205cb6316be31345ce88a30f8628642e08be111ce48ec10d87790815105601f8043173e2e945d182c105be2d945d3842316d22e745b5804118260ce419b84150e8210ce5bb86ee882b00fc021911d1739104650c883a83b728545ce88a31432104441d8ae315ae1dec4fc81da88232e7445187c3143248ec458883b0bae1de44fc840b814a1c9216fc043173a00fc34942c197462e9401f8043173a132c1608b690a121d0488e42c1973a00fc34942bf974a00fc1348b6916ca0afc2118ba6857f3dac88e4269807e1a4a021c0431749074601b817b234d02564ab876b00df0b7c5b484ec808709a4037810f00862e643318b73012a2da43714095807e043c0378269057e0ccc0e884c100862e641608ba7082e102c04a916b2202446c1848cd08817198c453873310f648ac4ba886b179e16ac7eb909708221eda021c06f04d2043c021866316e6102c5b486e2881700fc037826900860b045d381d1082e14fc5fe42c196e6198c3e78b65164e3afc6d4404384d201bc0218b692332074420a82c100de09a40218b690815010e20a81d100de0afc19980950866074415f800f120e1304037833304d200fc3e78b65164e0c9432b89e124ae187c15c916b012220bc26c84e500862f746068cc91702025c29c88ab01f2240c08381050192364c29b8ea088672e9c20b916b2202446c1848cd0882b01bc31b803f10f60a845d381d1082e14fc5fe441189c606f440541d184d201bc5d081d116d2102e8a289fb09250746134806f057e102c15f826900de2e84316890703a2450c44741d1857e09a40378ba10c5a07441998b39012a485c0cc830919a1102e1998ba109960f145cc43dd8c2a169470243c596e62e3c5f08b73143a198c087857915ba23b45c783150bbe22a41e1cd4b01b50e2e5aa89dd058a1f6a0e8c26900de00fc5d0862d16720afc1998095021e1ccc43d870107162e644538663143a48ac5e7804109960f0c20e843303a2184c4ea43c38e66229c4ba924d0b5611a4677438b87162da415f826900de2e843168095120e0f0c44780810a710f0e5d08333242e0eee265836f13f6461a1c5ca6900dd0da64ae8a3b10520b7c3b5895712da3eec7b08ce88583010420b82b5215e450c5f842bf80de0afc1608637174e105c29f8bfc86c72e3c2bc865504ae446c1b984b509660e2419b8bdc85e701045c791450af219540d8837307120bcc20b8eed22a238d21aac73f1d350b061aa8b6900de09a45d08b8f007e45142bc8b39057e2e9c56e80950caa23b450c825706e60e24306844d0c0a096c48983370672111c3648b81111e2ea468a8aab0eae3df212dc4cb17422ce416089fd121a12d42178d4684af1c045b5887b171e45142bc8b3915ba195447683731fc240d4306844d0b2e22ac0fa80991ace095c5ff825a86ab01bc134809506832e845c791450af2195450c81b106e6183422682c105e7244c49f42c191da132c0208ba116722b7461683590cea0c247b189a10b4a1c346bd814f0bf10afe134806f16ca195c0d88041056609a482c8ba085672d943e789e1082e2c9c32b8bef0caa495c19d8da90b1e22dc776838902f60dc2134c26917490aae331859f1d7e377c39e90a084d724444878fe0824f32e4752900f024e2d0479c8829218e13b46528dcb0ed62b0c4ab4269974609a45d3855f084609ac5b4840484d729a40374269807e1bca0d8c9fd0925027e01f86f2812b2e9404a833304d6254402091f517420e1c2bc809f173206c43e6819c8363027c5cc803f22b202541998db700de09ac4a883f3202e01048fa809f03622da4265874106d612ba0d8c03f1732198c4538c45174215e459c83090996010475f886d0582303443f81b1148604ec1d08341143a42842328f04813f0254199804123ea0e0c1c0806f1b6e0f241df83c705f60fcc01f890710fa0a845d38d43057e2e0475c809f0aee265c6c98271059a0acc13442a196ca0c92135c2f3174e3abc5d14095974a043c04a81dd00de025413582a116d21c8c5d08b39174e132c0208d4305561074218888f0b4638b48fa8309078e35ec0fa8add1002159445d8a1911da4772155c2a116d209ac04a806f23a60f1c6db891314320d8a150c03f0cae21f453987cb0f9a462a135c03f0de502565d28ba300de02541358b6914d201ba135ca53174e108c5fe8a55078e09662d18db6812b00fc379406f974a)))) (q (q (ReplayFast.packedGroup 6 0x1540218499174901565d080cf00861aac162404380aa00fc067804312a22e7c1388b69055509c60678055008625445cf8b73021e1aac5d182279c460c544fd8410808701545d284cb0082033c199803f00862da46128663143a167c83791d916de0dac1ac4043974201545d284cb019e0ccc3558ba3078a010c0678ba5066601045cf839d073647d41b58d468297376c2d0925c80ab010c5d280cf173a2e6402a85710aee309428b814b0c6e2e7a0a5c90709960104199839d07e60e6c6db858523ea2f741d783a707020e0c138812910e9015602180cf174a2e74199805517422fa48b58227007e1bca02acba5019e010c19986ab17462e7482c80551f2e2fa4113916a80ab2e940678b99120e010c19982690d562e8c01f9059107e16145cf8b3914563b6c1c68e53021e376c6aa8a930fb627745aa8f231e6a27c47ab8fa91d0e2cac414806f0ed6255c8078ea51972390c14f803f019e2e645d2890700860ccc1348585173e1aac5d1914509962e741dd84b5111e143402a814a853f37248aa829f199a339c1ee413f9c8604fa113c4e509b2105c5cc890709960104199836f06d6089c0658bbd059a2e042988de0844f132c1bd837906de37cc065805517b904fe67a8cb9218e3a9479c8226812b3bbc76d8cf51c9a32e47528fab055a403c7dd8094819f033c5d28499027d09f677789c315fa2774011903310d104fe09f8a19007e033c747810f174a09f42b68ba1082e076a13ec13f143200fc0678ba51746108c0edc65703b5095e5d283b1073a0e6c13e41db93f6447454b8f6a812b2ecc04a40cf827e043c0678add03b6177c71185210581076e0ed813f16d229a20edcf350566095c7cc804317423d5c0ed8f231db600fc1c68e53021e376c6aa8a930fb627745aa813f14563bbc7f482a11b9245543d982791d0e033c229865514322e9420b84cb173a32e475282df189a2d7c30a887d13f6417454b890f242e12b47b58fe1223624341b4817b10de0c240658b311b062e0444d8595211e3ce44da89b30d0e1dda16fc65505bd0ace50c82571742033c020813f174a2d9432b8cf105650a8601f80cf027e21ec15088ed08a6195450c804304ae2e845d2841715ba132c0ed8b9d0cae27ec534905d152e2d7c4879217095a40d40bd889b05ee3fbc3b887e50ac6331425290471d310b0632a90a084b72e9425584af0672223a12bc0cf03b604fc5d2825716d20bcc1a04257827e033c5c7803f0af219541b9860d008611341c48b9d04ae28645d284cb0082076c12d813f019e2e3c01f85790caa0dcc1c48b9d04ae2e942658043082e0d8c065843d17ba455a12dc25b01aa168c5ee8b76819f04fc31b8ba3019e2e8409f8b9d206e097206bc4391c522e7476d87db193a061c13782c0819f076c09f803f019e2dcc804836d12223f845f640cf827e2ce450c8ba51746108c0ed834f16d23134067861513f624341c940cf807e0d3c6268b6917320c8409f8b3914322e745d1855f174a108c265804103b618544fd836d0e6a052c0fa9187152e3f845e9852b06ae485c25687690a6a0fec1f780cf01ae391c0cd82e687272a5c90b434f94d204fa113cd83044d0c8601f86f285ef157c2288445019634645c083b285bf286432b9089121e3942160c279197210ea15fcb2b0ac210520a5c701167221ec30a836d0e6a07d481a8fe102950ab67d58ba319723a948078b41105201bc3b5895712da3ef46798ce9091224020edc13f00862e941d8839d0736076c5d084c11c5a10841b841db808628641cd839d027e0ec45ce8ba5007e076c8a282570332132c5ee8e2d111e1bd20edcba3173a076c5b2868883b729a409fcba5027e00fc0218b9f073a30641f9839b16d62a0c162842317ba132c02081db16d22d9425683390865076e09f803f0d2504fe0218b9f07360e745d282ad173a010c5cf8a1907360e745d2813f20b22b7447681db16d2313413582bf12260ce45c0888f0db203ac67e42bf8082010c476810f0caa077456e857914320e6c1f9839d174a30b48fa8e35069e0c247b1841d0bc2326c825908b0c0a0dda156cba109820c1c2a6842106e109ae5d2866f11ba0ce45c04213970203ac1c941db827e15e40ed87cd0cae18920edc043173e0e745d2839b17ba132c09f81db0e660c846db90530b45076e01f9166827f2e745cf8ba3027e2d94344413f943200fc32b8fc904d6345a021c043173a076c3e182ad04260ab4021813f1e362e62109c3db0426392c5cf4269974a10c445b413f80862e74156871703b62e9419984cb0082228c3e182c104d22da4626813f03b600fc0218b9d16d609a45b486ab189a2e9419982ad0582241c38b84cb0af20afc3a0873f1ed620bc1f284af111e330c1c4830905ee1c2209fcba105be105c3ae813f08a909a6021826917390b060ed8043173a2e7c4a88ba105822da435582c4858300fc02182ad173a397c0ed8ba506662e7c4a88ba10af236dc3e18dad119e0dca15fc03f00862e7445187c310fa21ba156cba303b62e941998043057e2e720edcba5087e2e8426082c1007e010c5ce87c3021e010415683db05be102c5b481db08b9102e021843f173a0b0415687c307b62e845d2841715ba11a47b58913081511a6021803f021e2e7416087c315ba228c413886f10fe11a448980a488d300fc0218b9d021e) (q (ReplayFast.packedGroup 6 0x1c3406687a7070e3c7441b86a115aa169c52683b4801700a4190883516d21aac5d283330016218443188571eee4944506841d151d002e62680590016185443e89fb043a0c845b486ab174a132c19980bd03da313402c800b16ca2da41908ba5022a063c1908c4d00b2002c5d28b690c2a21f44fd821d207a02f4355833323ea0e1c88482230642016400580bd189a185443e89fb043a40f45d2833323ea0e1c88486ff16d22d9408a8b390f72132c50787530056245a111c257083a2b7482541ed973a1c2c5a8911d20360d020c7c61510fa27ec10e8b39017a088c6608d2480b331345b2887d06422da45d28333174201c420b8762801700a4190883516d21aac5d283330016218443188571eee4944506841d209607b45ce400b9e4a2d9443e832116d202f4729800b017a0c8441a8579189a21f45b48ba50666132c50e88a700b2174c35686c10d7a189c0c7874117c212bc1b588cf0d29063e2e980bd0b3608c40ce4059974a0c845b480bd0af21aac19984cb00b2216c39f901b07ca368c8258377062a147202cc32116d202f478d8579189a1aac0fa91590f9a0d8c02c8ba5017a0ccc20e8bb7242e17641b583151da647d202cc6d9017a0ddc1908f1b174a2ea45b48b65022a01643e680bd0af20c6c0ce40598fd21f9c535400b9aaa0da467386df065a34fc19088351bb61b9c6738a850dbe26b4434800b1ca62774283818f017a20fc5b18b5f16ca2da43558fa9174a1ccc5b5876105e6156c5ce8ac71db6100c08a8e431eae3e5c676889b00b209e47438b2b105201bc3b58957201e3a9479a8cb8865b372419687410e7e2fa47cb835114020cba196cd3f064220d46ed86e719ce2a1436f89ad10d2002c72989dd0a0e173420180bd107e31345b2887d16d22e9488e8b9d1c5204544c48f97065a2804775832e86d302f443e802906422da43558ba509960ccc5d483690e821cfc80d83e517d2412c63883770682054c38b80050aca0dbc50088d3055a24bc338436f86422e745d284cb066640640fa8e8486d30c845b48ba5066609a4265911d173a0da41b7841d095a05ec2c2854323a50dbe1908b69017a1aac56e904a86d32e941908b69223a2e74199826909960da420e84ad02f616142a191d286d302f41bb88e5174a0c845b48b65223a2e7408a86ab068215941b48a0111a624744928457133620ea1b4c321000a2e945b48b9d017a313443e86ab09960ccc80c8add1432429c92f847302a641ea1a8cd3f106a376c3738a85135a21a400589dd0a0e173420180bd107e1aac19682c51a050cbe2e2867105590cb63558fa9145e3b6c7ab82c080530c8405e8b991e362da45d2833316ca01c408a832f1732193405e8321143a2d7c5b188a708ca1ac45b486ab174a132c199874110c6216c80d83e5095e368c5f6845b22c223ac1bb83410ef2231c59f88f5005228f44d0832d1a350cbe1908b990c9a229c3588ba506662da405e8f1b16ca01c450e86ab099607d4197802510c23ddc92883c1083a4584825901902a60ddc1a080050aca11cc5c382551a22178447a432f864202f45cc8f1b03ea2e945b48b65066601c435586d9173219341908835174a0ccc5b480bd1e362d9403891590f9a0d441b481150af2229c3588b6316be1aac1a0836f167e29841978c9a86df02f45cc864d143a2d7c5b188a708ca1ac41bb8341167e0cbc7f088c70fd229aa1b4cba506422da405e8b991e362d9408a833300e215e43268a1d16be2d8c45384650d621aac1b488611eee49446d1841d209628f41bb8341118e1594647837286d30c8405e8b991e362e945b48b65022a0ccc03885790c9a28745af8b63114e119435891590f9a0d4451e83690dfe0ddc18d819c86d30c845d28b69017a3c6c08a87e914dd0cb6196890486c702f432982ac865f2e6445380bd1632176468d832f0b350d461908b9922b21f3405e8f1b03ea2e945b48b65066601c4134841d176e0df46414115882e003a089cba51742105c5cf8d3f173235544c48d691cda27448788113022a0dd44da853724de3cc214fc321174a0ccc6598fa91db62e7c5158f230e4228fc14f8f351e710d3e4498b9f239e16f44fd8615017a2e146d786c51fc21a843b28ad510150d2e0c9819111be415216acb99143a2e9450281710b6d08260c782d480572e94199841d096a02f41908b6b173a01c451c8cb303ea03ac39a88ed14320de41b586d90fde17e45db9035198a37d41bb809902a61f1c455802b000a34aa038cba51742105c2608091060e14f422080710ea1026e5d284170122026c1044341a38a02f2190c321174e02f45b28831190a10742754321974e1f3c05e8b45203e2e7a17bc7db13ba2e941998d3f194e069476d89af1c8643c44df42f3831e2b341a542e79f2e2e847778e4d19723a9467a90c71e72360c4ae8bb310522acc03742df856a01045f842cd92ae19e44b642c1928a43dc7558721057f24b42f4843a801f32240bd800e85671fcc88d83b117f908fe39382b5011a150c11f42ad8af23caa155ce0900850a861f0900b21ed0a7e28282be84af2da4265833304ae12d43f991d284e328bc490423f990604b411f84d0801f003c88240cf8aee13941ff409f89be0ccc1a84055974a38d40658c2c8087010c04f8ba68087010c5d28499019e01545d28417007e010c6cc911c80ab) (ReplayFast.packedGroup 6 0x38a4153848f193a00945e38a92830f38dc0c342bf8c4e31b2029c31500a50aee2659052812702f4199858e80eb024c03a8232821f043c00542ad8aa218e453e429f99a637341b84173854e05cc097429d81663cea14bcef124cd09fe1f38d0683ff2e6400a88a503fd09ae05c80d8820f041c1f680d884b715d415d425783f23e0a118cad7158e2ada111ce13091e0a5c1424221a0a6168a10dc7330e82455a0d7c4cb008206ba109c9cd139e3cb2106c2b50082132c8298d9d156203ea0ffc2a7001a48b40408099072d0276153861b013a373c020812d09962ac20f6cba1240a40920edc53f18dd0136005804c831f489c5ce4113973e27ec005804d01fb06440c981de819b063c1a040a5882e2052038c0bd001601345c7873305ea07fa014c0bd11da002c026903b0b8624e42e8400b8cae00a45cf80bd00e22e940058ba1082e28640148b9f13f641bc4ef86f303b62e7412e800b174202f40148b9f13f628645d28a9720de105c048916b0c2a21f410e8add11da07b43f286f880e32e9c5b287d2801700a45cf861513f622344dc8b3906da002c05e8add0caa28645d2906f152e23b443e85b11fc215e410e86ff21de1c343858aa505c6165c14e87371efa07d404c8f6b1cee23f2014c657017a00a45b4807100522da45d2857d022501c65d3880f083a28dc27540598ffe2e948eb83391df900a6038802900b207f40058ba5017a00941098a4f03ba0b4c10d4071974e02f45d288110f9e1fc42754059974a2e8420b84ea8053002c05e8add10fa0294379800b00e2002c014805910fa02f456e857904421bcc5d288ed019a18143e68ba904461cdc7be81f50e4d0336005887d017a2b742bc82210caa1bcc5d284cb143223b418a82ad060a0dcc6fc8309119a000410680cd03ea1efc6628bdd04b61594075849d208a2e1a038cba101fa01c2052cb9d1cbe113c349873d16be088418a80a484471de43c1886e841b2e94337820d04d5016643e800b017a2b742bc82210caa114c50c88ed174a18d44a684bf247634cc48990891fc218243028b5f13b219c434b8045065647d484583771c5e1e9c59782e2805321f400580bd15ba23b4111887d0de6002c05e8add0caa28644768ba500522e842bc822100b2253491d8d3324123f8430287370efa1e144374223973a397c227873d0f0234ca109c1fd174a00940b68a4f173a0b5c16a41c5871e247a089c27f24d103f65d2872307360c1c2608417017a2b7447689130672084a014cba5082e28647d38028819b02f456e8a3911b629c202ccba5104203f2014cba523d20cdc19c8b81082e02f447691050cde1f248f5400b819a002c0c18191017a064c3768b9d0cae063c506802880932e6450e91fc801701645cf86570016277c93480490b7e242c6dc404980b22e7c31b8d3f064220d4542895b001601644ef86931ca608146ed87db13ba3b6c5aa887d173e185481e8ba5066607145d089af082e3e647148b9d017a0c9432b89fb043a1d0c8e78a2b1e46132c90b84ad17be136427281ed213e06f40248ccd1732355479a90f113e20f7c7df8e43053e044c6e485bd033e203429f830b21110716005805913be195c5cf83f513f60db484481c513cd01660668058822b43dc86382be819b002c1908ba50afa195c93487cd0f96002c3124059974a132c32b887d00160c8419980bd0d56033419086ab174a132c32b887d00160ccc05e9049022a1d0462e901b07ca1a742578ba108b6088c506885d173200ac8b08da3186228741e08ba906ee054c3bc88eb248a0e3c00280590cf5088e39e8657001649a43e68624822b0c8432b887d001641243558ba5066602f4014802502f20a947ee8f77141a49445038853174210745cc802b209622ac3e687e70fd22ea41bb834122c20d8c53580050aca054c922831d08e6095439640cd973a317c72f871716a244d43e188a313a6206c80d83e511d62a4202cc47304a900a600592690f961f3400586570c49002e43e800b0c1e0e845d284cb06420ccc6268115137227ec1fa903d0052002c05e8c4d10fa04544fd86050c1e26e402c8579133223341b98a19113900a60148e05132a2e842aa83091252105c1ab83470199045669f8321106a2a146ed800b0306064c05e81910dda1f6c5ce8b69189a063c5068e5313ba256c1028b651c521aac7d48ba5130a20f43fe8b9f1e4a045402c8f97107e15e47ab82231db60e2c79a89f11d0e2cac414806f0ed6255c8078ea51972390c7df839907bd088e43e860f017a28048328a5c831f2e6445384c48017002c5cf861510fa063c62689fb0439063e05e874300160c8441a89df1ca634fc5428ddb16d22e94199818f17421a7440c87db13ba38a45ce916b09ca136420b924d1b323e6443e86ab1f522e7c30a8a2b1e4628bc5b28c4d13f6473c11181ed037a33347ab8f350462229c35382da8463355434d89f11d0e2cac414806f0ed6255c8078ea5197243dc17b8dc922360bac18181131289088e0058321106a277c5b18b5f189a2e7c4fd861516d22e94199818f1742105c6cc916b173245641a787e9121907b65cf89fb0c2a2e9426585a50e5626540cf8c16831f002c014402b9732192c3a24029973e2ce4640832110fa2da43558615174a132c19980bd189a27ec8e78e0516be2d8c2d89187043a334436a8329136e))) (q (ReplayFast.packedGroup 6 0x2f40c78ba5174634ec0bc81e7011a02746f78ded03d22e7c05e815b0136063c01f82a507522e945d18d3b04b605e40f3808d03c6066c2bd816907aa0f4c17c80b922e62e648a18035020d027604e8c21016e23044898a231a2d07565d38a630afa2e920ddcb9f0a8602340d5c52707a2046c0d2ce7503cd068e04682a502320fb406c8f11016d04661528def1bda07a40b482c70af61dd202fc0bd1746046402f82c70b21066e53c8b990cc638620c7c15b1d822e7204dc1f703de026c3e0415b973e02f4046803f14b20a945d0901d04ae07ec0f68ba4828f046c29340d7974e07dc0f788f901372d245ce406b974e026c53b8f971f5201aa05dc9131432345a03fc1fd173e02ec1ce87bf00fe27fa064cba122d901560fb81fd03ea063a003ca1d0ba618ac35e4001802e0044000801516d22d945d3888f16be2d8c626921709c603245b48011002a2d945d3888f0242485c2718c4d16c62d7c72980010996010420f8bdf000e137c5d1805503ea08fc5cf8a1911da27ec06b8309019610141b385650ac641440d5884f18f226d4120870d0e260ddc1b983150bae3bac1e140d7a29e3ec2064c0bd009a132c4788bdf0656137c27280c911e20cac5ef84ad0016013405e921709c62e9c00b801103ea42746418b9f13f6051c0088017174e07d46418b9f13f6013405e8309019610141b38565109e182c06b4147833206940cf888303462f6c0a38b9f033207d4047860b19be08d411e85550a76097c09e88d720422b342b38c4f0dee16945db88070b75051e6538b01111a41f41ad85a5136626dc4da88770ea60e1c1da8fe681932e7472f88a30e2e2d442748c7903ee239464181130191035e476905d18f21c4c18a40c9973e138c0088015111e1e3c3cb8219175233fc1bb911b1ef20b943d4830901961b741b383b7197901560088015174e223c90b841f000e137c1628b9c800f004400a8ba7111e23c42658bdf095a0aac20f8041056a485c271801700022864003858501963d5c79a8b9f03323d4c8a7819b033e104402a891103aa1a7c0a383ef173e28ac7918ddb17be2e9c2638e1309c607d484e80c909fa056c8f940c98c6614ac7cb8555019213745d18fa9058a23b441f8f6301ae2a4c6aa8f7320e103260fa869f09c604f413b823d011e03242c58bb5037507565ce88a31eea07547568e7b06ee1694780888d0552117a003ca19002200545d3888f11e2132c5ef841f0082485c2718001080a1594491914f03560af479a8a2b174e0aac20285651432376c2638e1309c60fcc1f78d4b1eae3c8c0038cf31ee6355454981df080a2e9c0fa855f102a118c1628f9701ad077e5ce88a31cf63382003c9110aca28642718007192e175c0ef8b9d0ac6267c14c896f23bd001e2b28a1909c632ec2eb89a90fde2e8c26b855f0aae2e7400388a3059d0af61ac82bd0abe158c5d188ed18f23d8c66742bd94322e7445183551ce6338464b85d703be1e4c3d689a883bf228c31486490f1d06ae2b28ba7137218f44d441859cbe2f82090c011002a2d945d3888f002e00545b490be820b041405e812116a22e94195818511da15f40d58105174a15f419581df085e10c445e41ab83560af439d914c857b252c3878715166906ae27184aa82432e740ef8ba50afa2832082cba503be04145d281df22de04ec0338b9f0afa228c20982c508463ab40908ba503be45bc09d80671d5a060c243412186ee33fc2eb8703095605e2082cb9d1fe1019e01f813b1a6e06ac01f808d03be02cc153810713922e941f980d90b320c0415e81df07e600fc2a1808d054e27242cc8301020a2e94263813b03fa15f409083d7073625a46bb8b9d183e0b1484d842300cd0af68db8d86827700fc15381fd03be02cc5d2813b0a86023428582bd0cae19aa15ec04109960fcc2d18a171e7600ea09dcba503be45bc7f88b9d114605e42be8b9f0c36455c15d813b057a2e940bc82bb0b4615f45ba42bd97462e3c56e8717080228d46298c551536057c534860110c642fc562841d1ae9077e15e8b9d174a077c211857d1a7642fa15ecb990cc632520efc2bd03bd0cbe15385c8857b3a8c15e8b990baa2e8c4768a2115ba35b40c0894f0cc20c5411684a6857b2e8c5a288ed146e2e6451085df152a06045d4866105790cb65d2857d0656077c5cc864d14420cb423e8b9d13790cb62be873b017a2d144768a371732288470e8add0179077e5d2857d065a0cbc1a3834f083a108c1a88b9f13f62e643268a2108fa26342d781de86a32e744de434f974a2e641968b9f065e15f48049208868f0cbc5d28ba30afa1cea197cba50afa0cbc1a384231a7642fa1a3c1dd17450cbe5ce8b990bbe28845e2432d973228845d2832d174a15f41978b990bbe28845e2432f973a26f2196c5df065a15f453b81dd17450cb65e28b9c8657002c004432996a2116465d4325973a2d442f58ddc86432e743ec8434863b107421189c120950c6e27192168617404c21584cd07d10c165d48cff06ee1c3439742f79732176c6864223a086088a17ace1117410bce5ce855f1cd10bae12e8569173a15944518d0110710a664da85a5133a267c41682988227060c089420983120822174cba724322f92171c33309960ba213fcb9d0f7a38a470984a3016a3e9413f42d5807e384c5ce8a791aa6128c05a8fa50f7a) (q (ReplayFast.packedGroup 6 0x7640058049001100160ec8035000a02f45d2800b009a002442283330afa035473f8b99141a2e746f48b51009100160028ba480bf2e8420f8172800b00fc0ec8a59000a017c1ec804b0209017e6738ccd006a37bc6f687af0f6a2e9c020863100be286490d8ded13fa27cc4fc89db041e18ec1d08c9680bf195c249404b82f20e2401f83d9099601041f4804b0afa244c696890f062a3f7c5d184e31c4628d42008b991fe22e72025c65708e9001652c8179007e0a94673921d000a012c0fb81fd03de07e40fd80d7173a299420e809b0d722e842aa813901ee021c6c6823304f6018402f81fd174e07bc0fb8a1b0b1a0a5414580f880bf0a6c5d1404b800a00fc01a8a5919ce486c6f6804b0afa0f6450388ab00be018c025857d02f20ccc3bf8ba3006a012c52c82a502f20ccc02f8ccd19ce010409780d50616425c1bb406397323fc45ce841b17461c5c0318a591fe22e745d18717007e0f6401a82a5199a339c90e89f711ae2db432b89e71012262c141881304f63cbc1bb80990472040446880ac80c7132c020833301aa494455383a1058609b48888a3280bf012c52c803f07b215f40028179006a37bc6f687af0f6a333467391311746017c7318b9880bf2cb45998ff114a22e72025c04b006a00145d3817916421aec20e897b1746137c426404b94b205e4152812f1741001652c8179007e00d4152921b243a132c0208333025e0fa45d0806314b205e4152812f0666010401f80352436487402f800514b2132c0bc82bb06660a940978ba1009600d40f18def1bda07a4010837f0dca019c2aa8deb174e01a41a6911b180501a634f85f3023a01a42728fde80d30fec1f785651bc215bc7848b511739019e1bf89fd02f20a940978ba109960ccc03388d70561019e34f83090561017e819805f174e07f406a830b0aaa092c5a88b9c80c72e8c20d8ba710062c845a480d7173a01a40318553185a30841849033049629ac1e383231879018e01a833314b205e4152812f17422c84265880300820fa401f921b243a019c0348a5902f20a940978ba1006a2c841998041099637bc6f6802106fe05fc03186e480cf40cc1258067078e153c2a58963023101a601a833314b205e4152812f17422c84265880300820fa46668ce713fa0fcc033837720660dfc0314067974223548548a6a80c742ac079400594b205e415d85650666018c2658035054a04bc5d08c2111ae37bc6f680210dca001402589fb056229640bc8035054a04bc5d088d71666195c3088a5b132a0d4c109868680c729640bc82a5025e0aec020803f006a079c8198087053a2e6402f8ba70afa035418581fd0aaa14a403180d91e0e02e202fcba1146e2c84185404b808200d41528ccd19ce0fcc0bf81e70742417c1f9808d007e0d8470a83c7017203640348e91108900d65cf81d91bde37b4152803500be2e940058009020e017c01a8b9f013a046c02f804d006a28dc5a2800b03b200245d28ccd19ce012c20d80670681012e5cf803500be02740fb804d146e2d140ec8ba50016002419984cb054a37bc6f687af0f6a486c90e885f0d76039c2aa8b1b1dc2012c2d6830115fe296c1af411b8fb22e72083cba703fa150c2be8a07115601242b28b51170e2e740bb8bbf0cae13143724049809a2e941998ba701aa15f4928841b1bde333467383410326041c5d38ba50afa1c5c3b38b9d141a195c024410791da31e206ac41d110102760268b45001607640048ba5054a37bc6f682ad013a07bc5df86e500ce1f0204eca37168a0ccc0ec8b9d0e2e1f042be841b24a20b84144406783de2e942be8a0d0cae281c45584c480bf019c52c809b173e017c5d24067813a2e9c0338b9f011a00fc01a82a508522e845f2855507e63be40d28ef90236297a04ec067173e00fc15281fd07e606ea033c03f173e29646f68ba502f2017c04e850b1a6e0e6c1ce857d00ce161405c81a703522994546837b095d02765cf80351bda37bc3da87af14b20a940468ba500be026c04e8ba7146e00fc90d8be505d2039c2aa8b1b1f0202e40d381a901aa16b468b83f3122603640318a3281ab2e9c5f28b1b146e039c2d6865714b502765d38a37174a032c06a8db717ca2d140738b1b14ce16b442f8a5a813707f404d8ba680bf023401f82a5174248142a882571cc2409201acb9f017a0fcc5cf80bd011a00fc52c82a5032a2e7c01a809d00be02f452c921b1bda026c5d2817902b62e7c01a809d00be026c5d2818f017a096c0bc803f054a0ea408c808d02d2041c05e8040820f041c7888b9882b7132c02082bb016e066c05e80410996023401f82a502b63cec1ab8b990c9a0cea0cdca33122618c20cacba1203a095c0fd81ed1749063e5cf8035013a017c5ce8b490f821f7c3ee88071432345a0b4c0b30cb1056e1d680cb1b7a018c135405f817a00fc5d18ded03fa142c69b839d085216140d481951742019c02f8ba4813b00d405e803f173e2e8c6f68ba703fa142c69b839d085216140d481951742019c5d2805f8afa108c19f403597462e7c0ea8b9f017a023401f8ba3054a078c6f78ded03d200d40fe8543174a096c5d583ed035500d60ad8b9f017a00fc5d182a51bde37b40f4809b031e0ea401a8ec102b500d601a8bf70416098c5a9854f173204b40d3819500be068c5d24035817a2e7c1f98a59173e) (ReplayFast.packedGroup 6 0x502039c0930655018e0018c1f173901760ba84d10ffe2ddc0a9873321a1006609d81f503ae397405640038252000c751805d00e6195c00c404f980e303410640359732229c813401997462b745b28a370caa055c229831f09261a8c58b8a9f14e627d45ad4003806a0ccc09d81f500ba2d940948ba300e628dc32b80650a862fdc26582690032000c027838902be059c3f18f1f0e9629cc58d82b9116a44842c1830100c621e42298b6514b63b1448e8a130b5a1c643d84063866a1614447913c809f04a45d1805d08a62d145b28073146e195c027822f14b628041248f2b07723c7c509874b14e613cc39c404f8cae2d9402780190056000c2658065130604a45d18b45066607d45b286570e821cf439f8f6b07ca1d5425783a5143e143c0cb815309ca0332027c04f0fc2380c0314035a06e2e7a00cc0190666019413484cb130604a45d18b4503ea01cc51b865701ea1d0439e873f1ed60f9425783a50a1e10bc82584e5006a0d0404d822f1e560e240ad409ba48a026c3aa819702a6033207ac12900ba2e8c32b807308a62d145b28a3701ea1f8c3f0804e81eb1d2c6d58a731c9e380c58d82ed00c6296c762891d122a284c2d6871915aa1c1c2c340cd9b7e11cc78483eb21c9026e3f1860280c704ec32b81f50a862fdc1998b65091a207a027c65716ca189200cc0650032013c5cc890706663dac28f927a809f013c48981b6809f04ec0fa804f0a8638ac023c3f3008d013e5b28657173e27ec50e89ea803301745b28657003203344f187e30c49006609d865716ca07d403185430032289c70b8f4b13d62dbc02340199732018c6a1813b0a8607d400c850b056a479c890890714ca16142178312808f0ad404d401980ca04a45d1865702762d940318b991a86150c0fa8019003600740278103008e223c0bb8019003a006c0238b990206013c02e81291746018c2c2839f02e6146407a41778a5e090c11c83fd0fae16743f1862482e7195c5b288ab10ce1f8c312406382522e8c0398063173d05a60fa838506fe02b207bc04d056a03da039c65716ca01cc50c8a5a80e72e8426081291746017432b8b6506760134263813b0a7e07d420b80651d46146450c8ec7092633c4351809122d62f7c0bd8f190fae219c0c089a71156189445f838905fa0dc406b8073226e07920adc37106fa30bc1b9405d83fa0194012805d149d0506032802500ba3602094d037173e3abc7ad8065073a04a42ee413b8556002a099c65b1e420dca03cc0811122418403c412982520194090891312120cac81b8b9f1d5e0e74115412996ca18c2090c0650b6e05c208ecf6b21a1046e2118ba10982378a029cb990e62014a08cc4e30955028e2688e0102a62a8202ec1fd051e0a0481b8b9f00ba0b5c051832b007e0fcc08c805d05a6307c5ce411987b204ec02080de814701741699037173e150c140828f03fa024c01f83f301a20fcc02080df23cd024e026841b157901765cc8663051a2d94455805d0666024c051405d973240dc140828f1156046c1688b9d0232046c0878b991442198c5cf854316ca01940fe89c907e6017420b8fa713c901765d081050f7e36c41ce830100ba17ec0ff4119817a013419682f71d460e2419240a3a06e2d9445580a305a20b5c5ce83211692087a051c663143a27ac8b990bd00ca04643318b9f07e60a342a1803f00ca16d453c80a305c504665d184231ed60464347887281272e645108065017a01340498631098a05045a288ed12822ea43bf8a9882372e645108663173e150c195924909e200fc1f9808d013203440338db1006e041414f8ba082331f843f18dc081a33d6c53640a983ee07d45fc81f3174e2d2c5b28ba3017a1f04270811905b202a4333866916e246ac8d28b9f0aaa40c41f9849711b2109464c91f6815304640fa8ba703ee2d945a58ba3130205448f782d904a6026427087c1017a07cc2498f4916de125c46c84250bde02a40688a5f0d6e2dc434586b2823307d45d38b6503de2e643318a1d14b6191a083c3bf13763adc477851a81e72e745cc8c290be9039e5cf89b512d5035e0f891a881ab0ad409991f117263bd2066c7e11cb502e62719216815b11cc15a8ee9049502765b28c631d8e2324230409b97ee207a03fc883139501a62648bc880cf1b1c06c4063971e2d94763912a80c3006400f8021049501260948370806b195c026802b019900c63238ba6800b00145d24009973e16144914005801200fc0028b6914b2076426581790082414c18c83e9174201244308035001a004419c90a50bc22d7c5b18b65189a212c4318857217e351c46e8ba7230610742718ba302762a3c2f3803101062e645cf8a1d0332221c27b83091e5e29ac2aa8dfa809305e400484cb20a6001409080b8806b296401a8a19001205e426582210102244c0028b65174e313402082a7152e352c06c89fb00fe045a01ac00514b2212c42b8c4d16ca2e9c4319183001221840bc804109960c645d083e903b22da44408fd516ea107444784e317462a3c1c48a351fe22e640ee8083044e2e7a004c00b174a00145b481d900120ccc01a841d1eed00d60028b6903b22e940058009066649446738def1bda2bd401a81ef141a281c4558657098a3cbc1318b75098a2e6450e804d068245842b281530ece095433d4035973a00145b280bd16a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2944b481ff019643a2038c70d11da2a942fc814f142100a605e804d001618b2007c0bd0e1a2b740268aa511da1b640758446801727ec02680bd0822195c007832b15ba271c49a80290226002c03887330115002e0148113009a2e94007832b14d2002c19e800080173c8c8a78edb043e002c70982191a7e2a1471b8aef017a18dc4fd8411122624d435582c5173a1ef47148c9d091e2d547d48add1bb624445158dc91e2e029c00587bd1eae384c109802b19ce28348678e531b2a40446cd82a10e4209e451f8ea512aa2cac037895701263eca053d10920960c742048bb6811725848844029809a003c05e8ba50c6e27ec2088913065624d435582c5173a07d456e86d90052195c4fd80bd11da013403885a52212191430882730d3100a626580a7083a07e425a400f93f610444898ba50c6e003c211876c801f453c76d821f001634fc4fd8ba50c6e043401480ab15de042c5ce81f51c523ea4208891323d23e5c5348b6316be195c70980bd11da28ac478917d2076170c0b68e5313ba2d54053808b193a119c4b98dc921e6220c0e7800f1a2231c41c7878d2272223c3c291d1012e3952053ca6916c627ec20889130cae453c50c8637017a23b402680a70aca158c1c78e1d1366261c38c821c8217002c4fd8ba50c6e04340148b9d03ea34fc0558e291f52104448991e91f2e453c76d8e13043e28ac0128e530d5227745aa84cb22fa139c08589fb0822244c5d286370b86013405e903b11e2453c012810d00522e745348b6316be244432b8b8f143223b4441800f18e20e3c053831d0f1a1e14389894f0f160dcc12681130d21042e6e4911b08ce3274045854313060f241808c091346435a053cba5099605dc0b9803907560ec41ab402993f610444898637017a1164327802881172e7469f80ab1eae084c791826f04f23a1c595806f12ae403c7528f35197101ee0878637173e150c5b492650cae132c50c85710aee07d486b827706b2244c4f2406982e2130c09c90050a8625fc17f888f066e2e240eb80010216499403d806909220564045837480d3223c03483f109b63e42034c4c302e201a41af84db02aa47947d1407b87d632d41af406d82e2043c2a18203010a435c03d8417098604e45bc8307014e01b203dc10f0a86080c0d1808507122e8432b81d703b2132c2b2817116de20d44768add00f6244c18a86a51be107661e68b9d058a0cc40ec40a7814e410203dca1913ce253411587870bf10196101807b015e02142a1806500750456792811483ab2cac2c4806e81ab255c0374089811a03545d3400f817a2f6c0264003974a105c001800e802f2e9426a8003011100260088017001101be03781d50d9509061788864847f12cc5b48a31096101f624a807c814705d4051402980520caa11ec1f5000608fa06fc0af01bd00fe01f804c8473286419442358e6611ba003c8af000d06de38f8ba4830707ec0db40fd830603f2119c2a7053908be13886be83db07b4026422b9e861d62018c1ef006101a62b8806880bf017c02640cf85ba033a113c00314c5089600583f682b70ef40ad402f801600ba111c42300063a7a07ac0f5141505860a08b0882bf07d4001909c81b72e940af822315ba176c32f88a70e7e310454584cb01b60ccc7d040db81b627f482d40db8bb6289406d415f82c2057c18a42238bb62b7439f88a705b6057c0b0819d196e33aa110ce130445083e6ed89ad0ebd01be107806e8087010c005421f843234fc4ad88588433002c7098d3f12b602d2109c0bd107e0132107c71b00061daa052c0030149082e81b8ba6813b02745d3406b800601aa0ffc00305d507ee5a48ba683f3000c15941278006049a0f8c00305cd04fe001813e812b000c04a4115800604520f4c0030581078e00182ca83bf000c11241d9800610b20eac003105106ee001825c836f2f045d341b3a4522e9a0d5c0030cdd06a60018e0e834f000c44a41a580062a020d1c0031001066e00186888333000c81441978a322e9a0cad0e1174d064e0019164831f000c8824181a0622e9a0bfc0031d7105de0018b8682e7000c374415b8d062e9a0abc6e1174d051e001852a828329145d3412f8fc62e9a094ca37174d04865208ba681ef000c29240f5948e2e9a079c7e1174d034621887fe814b02945d340cd9d0214547e040ada18e024a055c95b1ab63e9454280b5021e384a04dc191037a30da001c003174901f61b8807d0689024e79a8a2b2171018e24a8e7c807f040408185e48007000c01f8b9d0fb22d2404d403f807e20d40314065828e0f42031c03f16ca195c0318ba300ca28644f2891302e21dba031c06316ca000c5ce8b490cae3a8c5248ec7129637443f788bb06e602641cf803f16ca124c5b7897901a22e7c24b90df1fc9018e01f8003173a019405e812116ca252c80180bb005100fe031804d00062e74049803f183e0f6204dcb990cc603ca049cb6500062e7445187d91c9e018c5d08417009a01943a0873305561a740ed853f056a194469780f70156190c1b840738e821ccc097406380e6018c2658b6500062e7403286571e320cec284406380e6000c5ce8ba316ca195c78c88a30fb22d2451b871701260ad40318041099606cc2c08add1535024e0018b9d00e6228c5a48065017a0cac19984cb0e2e397c355830f089101ce001807302f2) (ReplayFast.packedGroup 6 0x105c6c781310b0a2b2408783070a7e00b426083710b462aa44778ba1174a105c121813b0a7e01344dd914f0a3603c40d68b9c801b2e845d284171b1e04c402683f3011a041c5d08ba5001a05ec8a341078b0a064c0c78ac9002a0cdc0838b9c821f195c5d0804d123604ec026808d04862e841248b690a2e3e0c732810e84930e741cd8ba1174a105c124820121be05ec75442499742013409d808d04863e0c335810f974a01345d084c1021e246a121c04d056901de03b8e72846b2e9426084170a7e2f6419987330c5e229c5b48fd712ea051c27190970aca151c3db41eb94d227ec5d284c1082e14fc5b48147212e15947688fd723d22f7c27181ea83b3103425181d91b9107ae2a381ea846337242068ddb24ba39ac549421f8eb229a210ecf230276384c7778f351f3228ac6ed8add0e6610e44058ced1aaa228c5498b9d1c523e940b98c9d19ea09bc8638cb91e721584282820b1eae024a10dc21b0271082e7cc8ba112ba28ec166806e83f327ec20841ed971e2edc11a41d583ea2e740fe88a3173e080c10085a3001207dc3c5833103da237416241b58a8624aa0d6c1f500c1068e515913e82bf390c13c414b9e6a068a08fc139056a3bcc6dd410b945609e2081c103023e1ad2056cf230159036604683f301b1025e0fa8dbf001639dc0a880970066028e24b888f02b5012e09d8e131b92103405a81f503323c8c0dd8f97174228ac79a800b174a3d5c8a78edb0386132c31f8ddb02be2e94265863f143237240fa855f028e15540dd8f971742066400585df114e052c0858ff1020a34b4051804b10c60a8a085c13b1c26372420680b51c6e198c8a78f571e4628ac79a8e53030e27744f88e87012a05cc9308ba50016042c4fd86771219057e5cc8d5502be3fc41f391550826394c71b827d13ba27c4743809511d2339c666848682bf2e947ab813b1c26372420680b5173235547f883e704fe394c0c381730199052e2068215029503364f88e870129029e09d8e131b92103405a8fa5143221640fa855f028e14ec0cc8f2303763e5c5d08a2b1e6a057c0058b8f174a3d5c8a78edb099618fc0ee86551fe239a472980a713ba0dcc2818e2313e2355474383e702e607c40668fc105ba091a0add209222d049e65c8ea503a102ae5b48a6880db24445cc86631432492445385df0e661884603813317aa0b24868879919962b8c49b89310da2127c27c40699d4a14140e8403386623ea45d1813b0f7a15f47298f5716d2384c71488970c6e3cd40938d3f009a084c41280ab1db6277428180330afa04ec31b8b9f024e209432b832b009a34fc5d188ed1432150c0fa8b6908ce37242658bf7094215fc56e815b0f0a1e245cc8d5518f2253425f817d0aca244c4e886d706ea078447f8d96806705cc08a8f9702762da45cf8a190cae0cac0d684c1104a07d4612813902e23e4403481f5060e26ac2608aff006501a60e581c1036a00e4289806d00d2311a0d6c91313c900ce7ed8d9f0066048c0d641278c6e2da493281d4822b3bbc7f48f251c9a33d40c481151d0e32946e589e9024d07660ad8d5483ab04ec5cf808d1432150c0fa85710aee010432b90d704ee47d44898f0c83a33ea45d18ba11f2e20fc0ea41cf8bbe229c2cd41bd99ea431c79c8d8312aa3ecc09f8b410d1a264c037413382662e620d2cda11189068e49088b91456415a0c8cf9917422e8c7d586cd03a906267928f350e5105de484847482e72e747148e3882db32740b34065973e142c2c2806506e1059e7df912f1ca6001486741658082099412f8f091bc2134c1ac415583ea14fc0dd81a522e205520acc1f51fa5055627f8374825b018c5cc4119856a04b4402411397ba0832087c54d0b0904364528e7b10dd042e5cf86371362485a06bcb9f0c6e27ec768921681472e942be811902f102765d1809d174a108c05e84cb056a010446e8bdd0b460464051409d9f8e2e92045c13b0bfe017a03fc88f0115017e02082b5173e002404683f30a16483a014c18915ba00a201fcb6909dd00a60de819111da1c3409d8e5f08a62e94085805f0cce2e941c4802900fe199c72f8ba50276059401481f5098e14fc01f80710fca331c74b8577229e244c0f28833027100fe09d853f0052199c72f8ba5098e07d4260870d0b9e0e240b281bd032201cc67f8ead0e6633b401f8e2f115615943f285e1048e331c74b8577229e244c0e881e5117e035c47b403f805223b43338e5f174a1c342e784c1027614fc01f84c7071205940de819119fe3ab4405873319da38bc45585e1229e10dc058809d034a06ec2af84ff198e3a5c2bb811b122648540f282fd2381027625290e908860bf4098849480ff02743ac81b1067604340b3807f174d043616f8c2c82172e8455280710c5a3df40fa8737014e1bf467f86d30e6633b44b083051e9e3bec4d9810b158e08c44bb89330821042e59f8365110a2b2c5af8a88814f199c1c481650052453c0538543021627f40d88cc7152e022a085c555021627ec54b410b8082132c1ab830913f62b4a053c2b503ea199c1c481650346051c0308cc71d2e41bc1068913097a3d4a045c0011c6901ce16f8650807f0e8c2cc803f08ed017e014805f0b662d445ce8ba51fe1017e014870d071223b40388ba112962e745d285cf04162e841538073098207bc2be805f0a7e)) (q (ReplayFast.packedGroup 6 0x2e9421180c9014e012a04bcba315ba23b479a89f11d0e2cac0378957201e3a9465c8097106a01fc49a8e230712067204bc1e51db63bbc7f48ba3174a003487b8023194a372c08d90f908e62ea46ed870d1efa025a04dcb9f00120fcc06c811701c6344403240798e6639fc5b189fb1da218dc06382150bbe07d44538a1d001a2e8c56e88ed03d6026c03c903b22fa004c0e688f510820264501407991da33b45ea81cf11422a8c4da88d5120a2594906874d0e8e3bfa009cba5099607d45c6917d0146072c03c850d002503465ce80c7018503265d283330846137c3558e59179e1a3c83740c7914e28745d2800d0bbe49c416283310cfe1a04211810c818702fc028cd5d017a34fc50e8ba50276384c00588ed173e356406087bd043a38a40618051018e32748978f8f02b20912028cba50276384c7298173150a05f40688d5300a223c42c2913b111d031e5428f8e818734fc5d2813b1c2615f406140c58182087409d81f500162e7c69f8ba51c26088c0d580c39ca61c748118172818302f45898b9c817f287400685df00ba2e7416288af011602f41a5895315ba23b45a88717029e335a045c05d173a32545d2800d058a108c930862b016602bc058808b174a0cc45ce408b84862e9400682c508462e7c00488ad23920324848826680bb287402e862b192a498406e821d016602fc5b48f0d1bbe244473d8137011502fe10e8ba503ea003416284230332090c5cf405d841204ec709820b02e628745d280d70412229c09d8e13041605cc2ef8a1d174a2b744768d5901d2031c06080bf018603140768d53015e02c4447813b03ea2e940f284cb184215cc02f805d00c6000473f40ed91da2b7409d81f5174a07941f38a931b92132c41a857301360e441ac40e983ea2e940068a85040e05c406884cb129e1a9401984ad207645f421781cd092a23d45e6913881af2e8c21182490abe2e9421188a703ea03a407680b12312091c280898f04623bf40a987331736035a124cd53152605c427084cb047d043654b810d13d9090e33f868120123b44086cf6b021908765d2800d058a108c0fa800b066206645cf4209804a229c09d8e13041605cc0fa85df143a2e940068d3f017a0d2c6ae816f150a119c56e88ed040e05f40b884cb1b9235648dc8d530d4a1c7404d84a101d203b481d89d90412280a105c0251ca5001e3608006840f2a1441a41ff974a0794199813b0a86011a02dcb99143a016a0f2c6570cd5078e3898a3517763eda0e9c00d03ea0b145ce419396d2000446e41918e6607dc0fe81f5173a228c441886e831f195c091418782b2394a085c10b1eae3e5c74381d103463a920b3cddb1ca604ec709817311d2455423d8dc882b307d42be82d3140d03c65d2813b082e076c078414d8846074209bcbe11cf104c609d8e131f4a02d420684a31b92355445384a081ab3eac4ae883f17660352096c8c5029a32e2008c9690022078a091cba5066641bc7ae40f1974a03c41e7411b801a04ec7098023197e0b140b9903324b9043e0bc852d24a21a12083c1790a5903e67098c9d02ce23a471e8e3f243a339c13d40f1867a000203fc33316d2241c03f40cb82761ef470989dd091e394c64e8a931aa63fc2064cba5023240e2052cb99099e221c42086c30d8a346c55f915c807f00fc3c780739282251c4f2403f928625244f2402d8aee04ec29f8201026220cc0f281370952109c019400d827600345d08ba5082e01340ed8072801b00345cf8637001a2e7c5d2802d1742105c7d3847e805b2e9405288ed143200345cf8a2b1e6a3c8c121804d174204ec7098ddb0872032c729914f0e663b6c01684530e662b7450c8663039e00543d1879f0fca2cfc01f402d9aaa03c40068b9f174a02945d0802d0c6e1f92016c00d1e462e7c065914f1db601345cc8ba51aaa00b47ab8f9914563cd40e18e530276384c6ed8439152638dc4ee80c913e23a1c72181a31d4a082c0498721174213041998a7f0e66296405288ed1432090c29f87ef1176331404c89b519da22ac4518b9d1fd634e40d68d270b321fd406380f881e32a4c0c389f101e222ec66289b5043a33b40118ca5114605645ce40f18fca2da453440cb814a2e845d288ed143200345cf857d0fca22ec66289b50e6633b442b8a68814b00345cf80a5174618dc5d08ba5084600345cf8fa708fd02967cc8f57001a2e7c5158f351e462e94052857d0276384c6ed843903b2432c72981d31c6e277406489f11d0e2da40c88ea51972032c5d2867d0149032e0b985c71c8503265aa914f1db5029609d8e131bb610e45d08ba3174a108c17a800d173e28ac79a8f23009a3e647ab81bb173a389c0528edb038603247298b5d1dde104c7568d6f15fa27c474381911d4a32e487b8fe913ba41346b28511003a046a064cba3174207f4399800d173e28640ff80c8814b00348a78b9e80fb1a740008bdc805b00345cf8bd90e662a4c5d08417009a04ec7098e5302e619440ed88a31106195c33e847b2306029406583ce802b1ccc103400d97422e9420b8d8f02620c1c26084450a7e00b402683f3021e0234121800d002a004419c80370a9a0d846308123025900565d2810f001a2da45d084171b1e04c418384c1088a14fc016804d07e60234121858515920494078801500fa39fc5cc40f1809a0fcc0468ba1174a) (q (ReplayFast.packedGroup 6 0x1f416240558276040402f8657110600bc32792270faa1562012c00f03ca3b6c0128f231c8604ec080805f010e195c15a81c316aa015409d81010c6e017a02ac1e100aa04ec5d2819303b62e94211800f1cde079476d81c316aa0094791815f1eae3e5c743813b0202017c7ae921722363cd41a18f0303e101560e98cdf0215014609d8ba5010e010415a82331e7602c4057888f00a22e9409d810100be00045344051892a437c71a811919462da42bf847b09f6091a017c13b174a195c4418055004a0794080805f00820ad426584c7173a06b46a08e710aaa14d40cf89bb187a286431b8563061212bc28a824702ba04f2012c13b010e008400f81e500820ad45d283f30a16018c19b9272801f003409d8e1300a22e646aa800f1b92085c1f38025173e00bc02e8e5300ae00945cf800b174a003c0b88025173e132c02080fb038207e4055891322f9015e6ed915511d2486c6738ccd00ae0ad44fd80fd20e23cbc2aa806080af34fc504820e805f00945cf80511aaa003c6e483e702762e94265800d173a389c0178b9d004a2e7c0068e5300fa0b12017c0f922aa376c31b863f058900960288d55001e37241f381e5174a132c10b8b990276384c0128ddb22aa015c01780511aaa003c6e480251bb645545cc813b03ca150c1f38217174a384c5fb805d1ca623a490d8ccd03ce2824180820f1a7e142c6a18258805f389c01780f902da0ad402083f30a1606d4729820b1aca211c519857d149e037c2d1405d974a01445cc857d020d015e7098b9d1c521ef40b6402580a235540078dc907ce04ec709805702e6015c5d28171099601740128079045629a203cc05117322e9409d83f3092e0024032405d801e01446e48225043a389a02bc00f042e01445cc8ba51ca6082c2be82d7149d0096162800c801f2e9402e8171099601445cc800d0cae02045d2805d02e2132c012800d001e11ec11582c4801f01e4777805d0276384c0288d55094602d442c81e51db6009472986a917322e945ce8fa502e627745aa8fe9001e01046a1808d07e6125c03d888f0479003e09d8b9d1e6a2e6416c8657110601546aa8f571a7e002c0be8f25134a015c87b89f119723a942b5808b174a003418e800f00b200ca045ca0905e622d436b814503a20adc2ae848b022102065cf89fb0926104431b800b0456244c162826900022e7424a801280f320d402ec13b1c2601446aa80251ca60034549817300ba11ec03c819b058901e6012813b1c26394c0288d55152605cc45186570f161f545cf864f0ab1017609d8e1300a235540128e53152605cc4518a591c4e32747df81671c7e31343c587f70ff24244133402580a22e645d2800d0afa017403c8179141a009460782d706561aac55e407980a22e645cf83f3016604ec0048ba50afa07f4527805f00ca0384688405d810201e402e4081974601f65d2857d1a5a11fa03cc00d0e6a193c0f6405d973a2e940288b9900163fc2028c08100fa01e40f28edb00a22d5402e8fab143a2e944768d590cc63ea4062808b15ba177c04b8423001a04ec709808f1ca6229c0b9862b24c232545a88717021201c402f823923ae08a204bcba5010201f403c81e51db601445aa805d1f52108c7d58663012e43b4062891323ae388c45383150712189c0c98f9f0d02124a04bcba509be0ccc21184cb0836229c72c816f179e32ca028c1e51db6070c0284081974a198c50e813b1e463c942a180811e4a198c005808b011d020600583f3011a0ad4020808b01b2031c804811702022e7472e81f5007501f602888a70cc601f45158b9f0276142c02082b507e602340048f471e8a06fc3318a1d03ea22cc031808b00ce0a4a03ecb9d0116010415a8a2b173e0364003810313d101e65d286630276384c028807d173a01e409d807d173a1ef47148051174a198c709857d065e376c21c904d13ba082c04740799ca627747d28131016a10e45b4840d0946376c6e48d5302e220d424b85b71746022c8768079122606a45cf407d80a201f40288663004a023a03ec663018d0176028866300fa3e5c040809680a3198c060805d00a102065d286630116177c006883f17463eec7de8ae1061a2aec50e82b50082023c45380c7173a027469d8913066e168c5d78d4b13ca02041a48b6300c6029204ec8a71ca62e94265800d107e2e8c2118ad90cc604ec709817323ae376c92e840d03b227146e48bdf017204d203ecba50cc6287405f88a7043601f45e7868f20dd01f604e80c3174a105c33181e50082487c5cf8e3500fa06c4776409d81862e9410d88a712260ccc19b85a321da046404e40c38276076a05fc0250cc6023a053cc951739026e6828c0506ed025e05f80c3012e023a008c1430021023e5d2857d114e0a9c0fe8041149e020c5cf808d07e6036403380e5204d020e5d281790afa07f4527813b03ca132c02088a7054e287400689fb1cfe3b44430886311023f7c284841d09c607340ae8ba3021e412c34281e300b621040ee83770b4a417c04183a501ce22341ac8555011e0fbc0b290d6812f030c05f8a1d174a04ec15a80410136030c5d284cb01a207d445380bf001a27ec31b8ed1012e1ccc03c84230abe18fc0d580b9028e3dcc1889082812f2e9431b8e7f201204ec7098e530186031c0b9821501a2229c50e8f571b9210341f38d53012e) (ReplayFast.packedGroup 6 0x125c004400b80022e940b8813b1c2608644218f35001e2e940f28edb1eae00445ce8fa515de005c777800b19ea3c940228c25082e108c7cb8a0d1ca627745aa8d9b1c9a00940968068808b005c0058b9f017a23b456e8a19000200445ce81f5001a011400b800b173e00440008b9d174a00cc02c40458b6e1b640758cfd241100fe20b814c802f000441a401180022e9400682c5066216da000c00d00ae00041628b9c8003000403081e51db6003c000832b145e04ec7098ddb12be10e469f8a851c6e2bbc5d2805f00ba3cd43de80571eae004400b8ba500020cac1998091019e195c5d28c250ae204ec2a181f503ca0ccc183859309b204e44d58419007e47d47ed804516de0fac784887080233e5c74381d11d4a0044729857d141900460f28edb001e04ec70980011a7e015c0088d55001a002c1628f251c520122030c00b173d017e4ee818680bb2d546cd814a80af005c0008ba506560ccc21184df24cd01465cf8f231c86068a00bc001002e1d0402b800100a2002c5cf4057817a2e745a8800d029e228c50c8add04a201c441382410c0d01460008017174a0cac26f842306660c5c757839d036d005e5d280111aaa04ec7098ddb12be079476d8439000234fc5428e3715de0cac517800f001a3d5c00b8e530cae27741c58d9b02f605d450c800b058a2e7c7928b9d1c5216143de81f5019e3cd40a580491d4a15ac0e881a7082e2da42b8804a8093376c21c8a851c6e277472185e919721c844d28ede807b02b45cf401780022e9400681fd0afa062c0c680170a8616140bf8143058a2e7200bc00b173d004600080bd06562e940088e531a7e00f4067801700070cac024800300162e7a024c00b1f2e0cac0f286ab1f523b6c007813b1c26376c21c8d3f150a38dc4ee8d9b12be2bbc5aa88a7017a00a43268a2f042600347ab8b9f1e4a150c72181e917ee3cd40a58e87043a271436c81d11e5e3a947f58cb91e2e1ff46e4873312e9005e0f28edb001e04ec7098ddb08722a1471b89dd1b36257c5778b550052193450e8ba5066628bc7ab8b690ae2309473f8b9f1e4a132c2a192451c862fdc79a814b00963e5c74380490276150c7ab8383070208ec13a82af21ae2ec404283e3002e049a024d1f500a200e418082fb1812268c1ba912121ae0684042804880a32e940f28a1d06662bfc1ae404b83ca2e9409d854309960ccc09c83070832112c01f8aff06b900fe4618eb2807b00040604017813e2e92008c00101822e942be8a0c800f07945178a2b000e3d5c0078edb19ea431c72185e91d4a15ac79a80930021001e7ab800f03ca3b6c67a90c71c8617a47528fa91e6a06f2000c1e5000e2e7c1f9813b011a150c0008663174a005c01e803f0096001c00086630bbe04ec4538a1d0c56042402f404b973a350c2d182b51842498c8ea403f800e2e7c09d808d0a86328a01ec0070162002200bc1d51749001e01f8001007a012c0288017145604ec7098ddb08723cd402b85df0e66198c4538a1d0826001c04d40579f4a01560f28edb0386003c5d2800d1eae2e7471481f5035606ec0658f231f2e2d54066403f8002012c38e8ba4807b012c3998ba50002198c4538a1d007a2da491f8e970cc600fc039893b05923d647b983950b4a355a01ec001002e2e9426f833300961ccc0288423114e27ec5d785df1276250402a82db1eb204743c98b9d1ff2054c3d281f50abe0a44235803d08e501563158663143a27ac5b18b5f175e1ccc45385df17aa4984756893b04221912025cba5002e108c000804b0666137c90b8663143a27ec837404b80aa18dc0008ba500a2005c21186631eee012c0638b9c80ab244c0fc4051802e00045d2805116d21aac8768e23062a244c1c4819280a300043318a1d13f627aa014c1f703ea31aa00bc029002e394c5d180010cc628740f28edb038604ec7098ddb0872003c00682c500a23e940fa81ff13f6277479189eb16aa390c078810a80532e8c0008663114e28742ef8e2315ba23b4699894f0c4e00a47cf822d0b4a1cb200bcba517463fc4028401183ca28bc5d2857d001e3b6c0068f5716ba06f47cb8fab12ba20fc00b4001800200445cf8e53174a15f40068ff1173a0b1469681f88023394c5d2857d001a00445ce82c5044e0e6c1ce81051aee0ccc3bf402d83ca2e9426084c707e61534016858480a300345c78185173a003456e824e8077010409d82b5174a076c5f8402f81aa06f2012c849031100066aa8ddb0276384c21c8a931c6e27740128000801304ec5cf8009005d0006028813b0cae0ad40f28edb03862d54007800d1eae286402a8a2b13f629a40008ba50406064c0e9400180020fcc0698f2301fa337c0af8fb91f2e3a1c00781e51db6390c5158f571e6a068c02b400180a22e9409d865700aa29a400081e50c6e09a424a89fb1456286402084cb1db6070c5aa800f001a3d5c610835900ba04ec5d281e50a86023401d82030322044a02ecf2301fa390c0af8fb9090a01740ed8f971e6a068c743805680bb2e940008269092a28641b88d47032601fc68884e3174617847fd40579d4a07c409181d080ab2e940f2813b173e017c2a1808d07e62f5c61081d50075014609d8ba512260cdc19c847f173e00be1f98064804b04ec32b810100be0094489905c804b0144012813b0202017c006802f00aa)))) (q (q (ReplayFast.packedGroup 6 0x11600087c0807f0004240403d80023af201dc001030500e600081b2806f00045a5403380022baa018c00101e900be0008030805b00048f7402b8002058a014c0011615009e0008ec0804b00040b040238002065a00cc0010329005e0008180802b00047c540138002055a008c0010281003e0008616801b0004097400b800204a2004c0010241001e0008758800b000435b400381e600060028007002200040018eef173228740058ba313f6048a003ceef1069001600880030002001400380051069001e64a9249173a02640fa800722f2071c2db8b6914d1001e0008b99000649243138621114e004464a8b9d143a2e945d1803302b643b456e88ed062a0a1c3898736800b003c0f28edb19ea00440018a2b1e6a04ec70980011aa6128c05a8859173228745d28f57152638dc57780091b92132c003813b1c2600046a984a3016a21640f28edb152638dc577800f19ea00440018a2b1e6a2e6450e80051ca627745aa8d9b045e003400981e50276150c0208ba509963cd40008b99143a3d5c517833312a206946fa8ea50ad605a40e88b9d031e1a0435a401383ba32545d18b9d03362f2a006c00314563cd409d8e130002354c25180b510b2079476d8a931c6e2bbc0028e5313ba2d540078d9b045e002415a8ba50232132c5cc8f23001a3e5c29f803b002604e40ed802903ba06bc2d18ed50d3d00360018a2b1e6a04ec70980011aa6128c05a885903ca3b6c5498e3715de394c4ee8b55001e366c1178f5700a23a942b58f2319ea003400a8a2f007a00ba00ac13b1c2600046a984a3016a2a4c71b8e5313ba000c5158f35001e07940068f5703ba0252003cd3f0426402419589fb1aba39fc02d84f5122628bc8378d9b00ba368435581a31f523a942b5813f007e07447918fd7060e446a002c1e50012010409d8ba50232376c0008d531b92455470984a3016a216476d8a931c6e2bbc0018a2b1e6a003c0068f57000a43f48218f97050a2d546cd822f1d0e001c008800300022e645d281e507e602dc04140079e46001c0ee8094801300045cc88a70276384c0008d53094602d442c81e51db62a4c71b8aef001e33d40018a2b1e6a2e645d28f5700462d546cd8019045e3c8c0048a2f06660694752856b007e005400b80110002325200bc02300323c8c0048b9d03ea07fa00ac0bd0e3a00a4075800300022e6418d8014801304ec70980011aa6128c05a8a931c6e00440018a2b1e6a2e941958017192a2e8c5ce805504460022011ca590276384c0008d53094602d45498e371bb600445d289dd0442394c0bc81c90afa325416a40198276384c0008d53094602d442c81e51db62a4c71b8aef0022000c5158b99001e2d540af80191f2e004c0148017000e220c11a4019801e000c51581e51db604ec70980011aa6128c05a8859152638dc5778b5502be3d5c72181a31d4a15ac67a8f35001a006400780031456079476d813b1c2600046a984a3016a21645498e3715de2d540af8f571c86068c752856b1732003441f9097111601bc4ab895d0126431c52590f880333eac04a8a2f0379005e5cc82bf00a5004e7ab8003001e079476d8e4303463a940088a2b1e6a000409d8ba31f5602f40de8023194a055405340118002198c5cc400380022e643318b9f0a8600045cc8a1d174a003400183f3002600a44538453002e00045cc801300520044001813b173e150c50e8ba503ca011c5ce8c6b080e01da00bd0ed03ba19542ef8c9515ba23b42788a75121e205c0958133173a253c1438ba9176e1c4c00c8a1118e21e6c59f81ab12ce41bc177919e802700445cf800307e602340008b99174a2e8c211801309be005c0fb81fd03ea080c10088ad173a0a5c01b86b5056a2da403380270eb5005e0008017192a2e7200bc01300062e7c0ff401380022e640018b9f02762e945d188a71f56079476d81c31e6a384c6a984a3016a2874007800d1eae3bbc2ef8c9514ea2e747d281f50abe3abc11181ab03362f0c01684ff1ca63f047cb8dd713ba2bf408a401180062e7c0008b99143a2e944898333067243b44568c9517462e74211855f21662792001c00117322e9405e80390002016c09d8b9f0a8600445cc80bd00522fdc7978025002e004c3de8e131aa6128c05a885903ca3b6c69f8d5d02fa38dc57782131e4a003c5d28f57114e00ac001800d175210740008b99005228745d2917d0f1a06e40e684e30cca071439b40039bb60cac00181c9248a394c82189e9091e01aa01cc913066643b2012c017173e00045cc80bd0052150c07b839b073a38d200bcb9f0022004c09d8e130002354c25180b510b2079476d8d3f173235740be8e3715de02f40148f251e6a28740078ba51eae2da42be8571184a15dc0198e53145e00ac4ee805d248a012c72189e91f2e32e47438ea503a1004e0008b99017a00a409d8543143a2e940f284231d5e06ac1cd839d16d215c42bb84ff0e3a02ec57f84cb0ff62f7401c919d1bea0d5c5f1827703be08da008c00101822e62005c0011732198c45381e5001a177c53a8b8f1c46036c0958372801300045cc8663143a00345b48e9720de377c4f989f900d900065d28001001a004400482c50846475a004c011174a0004004842323ad00260008b9d00222e94005800917b200cc05180af00250046004891308fd00260058ba50002) (q (ReplayFast.packedGroup 4 0x187c007803f173e1544046813b023d003e5cf8007173a009c275400583ee07bc603400180022e74002802d174100165d28007000a195c19d4005800a00045ce8049001e00540088007008d00165d28ba309c205c42fe40018002000c00680070cae28646e040018cae00fc003800105720a9c5394001974a00845d080a900422e84016801300422e840038045007e00945cf83f3011a00740008151174a0014129803b226623ec04c81d7000e1ccc00b92488027001c5ca82d91732287401f868f0025009650c80071d1500860008ba5081e13042708a1902e208fa00ecba5000213840038565002a28644c0841d1742130432b8171047d00065d180370001005e01f889f0166315a000cba3000200fc0038ba1156a2e942608b9f060e0fcc01880250c3e02846b18c55088a0cec00b92151432296a00bc0531a1e22ea002c03f174a005c5d284e102a2007401b803f000e26042358005083a0fcc0198b9e802f2e8c00b80371742130418180011ac6187c0928444802f00fc1f98001173d001601f800708d603bc20e8033000a155400b83cb024a03fc236401d804200745d08303064d013601f8007174a279452d8913184100fe00380bd009a002c029803f00622222000c001043d014e00085b2809700040444049800207ea023c0010905) (ReplayFast.packedGroup 3 0x1a3c2494001973e00a4019802b174600240a48c55001a000c0078ba1000e2e7c0158033001231540148fab1e4600046ed8e1308723e945ce8f97114e36246aa81ef094605ac7298f3513ba08140b98a2b21ba100c76d89f100a21414595806f12ae403c7ab8ea4801b004c5cc8e6903de07cc0f08019009d001601f800f1742000c003804500922e742b2801f174a00340058ba300262e6473481ef03e60014433874107f205dc1064013801e2e840018007008a01245ce8565174a28842ef8bc314b600ba006c03f0095000e32b800d00060c540038474802336dc17d8062801f003c0038a68801f00fc5cf8ba50072))) (q (ReplayFast.packedGroup 2 0x402181770002003c5d080070cd2199c01e4001807e003c5d0801f00363dfc0018007174a01142b28049173a0984000803f001e2e840018007008a01242b2808d0cae00144558c5d0fae00240058023172601d41294009807e003c5d08003000e01140248b9d0cae00144538b990aca2e8c73481ef14e6) (q (ReplayFast.packedGroup 1 0x29a2000c657000a00fc15a8ba5011a0004001800f1742001c01b8a1907e605dc23a8ba3009a244c69d80410021001601f8035000e1a042494001800e) (ReplayFast.packedGroup 0 0x1e2e84000802d173900060008b9f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008848000080080002000000000000000044020000020200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008848000080080002000000000000000044020000020200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008848000080080002000000000000000044020000020200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 77, 86, 90, 157, 175, 187, 207, 210, 215, 219, 234] 0x40008848000080080002000000000000000044020000020200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
