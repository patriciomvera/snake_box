import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca19422825) (leaf 0x10960b264))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x720dc1a833)) (.fork (leaf 0x1ba2744a81d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd216424809) (leaf 0x124818)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1b43582d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb7d68236)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16625c49883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xee5d53a8)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21a433829) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x14227c4e89b)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe2dbe24e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21d439855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc7d8830e)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xfcdf23e2)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba35462895)) (.fork (leaf 0xde19c23827) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda1ac32863)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x18622c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdd5b324a)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021c437869) (leaf 0x128649276))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc0d7a2f2)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x6a054)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12d82a)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646a899)) (.fork (leaf 0xf61ac3184b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1be36c678cb)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe75c738c)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ea1d432855) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca15424845) (leaf 0x122814)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x102dfe3fa)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c48851)) (.fork (leaf 0xee1a433863) (leaf 0x133836))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xda19426845)) (.fork (leaf 0x14227c4d897) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1021f43683d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12589a)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1bc35867) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xbcd722e2)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x85)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf25dd256)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21a432849) (leaf 0x115623444))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3cc5a8b3)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e2444788b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x128820)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da39471865)) (.fork (leaf 0x1ea1d439835) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcbd9031e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x420740c815)) (.fork (leaf 0x13e2744d893) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xffdf83ee)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a433865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3345688d)) (.fork (leaf 0x1822844f89d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19226444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xdfdb836e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61cc31833) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc4581300)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12e8ac)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be36c6589b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x11a804)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1a224446889) (leaf 0x1478de))) (.fork (.fork (leaf 0xe615429813) (leaf 0xeadce252)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x123816)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2744d81d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x105e04262)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c234467891)) (.fork (leaf 0x390360680ca18822024) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1722d41c835)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023c4778d1)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd8daa248)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xda1942682d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xb9d6c236)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2644a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf05d9256)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21a432849) (leaf 0x114621440))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da394568a5)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2744888d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe3dc024e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da3a4728e3)) (.fork (leaf 0xea1cc32855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xc9d8c240)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xba1340e80d)) (.fork (leaf 0x1722844c889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfedf63ea)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1348b8))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023e440879)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63cc59873)) (.fork (leaf 0x13224444809) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xdedb624c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc2d7e23c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x79072)) (.fork (leaf 0x16e27c4c897) (leaf 0x160eba296))) (.fork (.fork (leaf 0x109159) (leaf 0xf85e925a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f63746d8cb)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xb1d5c2b6)) (leaf 0x15a29451825))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16224447889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1298a2)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21dc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd1d9c244)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x14227c1081f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x103e003fe)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3646a895)) (.fork (leaf 0xde1a433827) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4781f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63dc798e3)) (.fork (leaf 0x2022043e861) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba13425845) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746a89d)) (.fork (leaf 0xde1ac2782f) (leaf 0x126645274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11d88a)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x4f01e)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf45e1258)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23646b899)) (.fork (leaf 0xf61b435863) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3946a8c5)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe65c5388)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d2394628a5)) (.fork (leaf 0xfa1d432855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xca13422843) (leaf 0xcdd94242)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62744d893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x101dfc260)) (leaf 0x1a233c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21a433849) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3545a895)) (.fork (leaf 0x1c22844f899) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19623445883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe0dba372)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d84a))) (.fork (.fork (leaf 0x10a13f) (leaf 0xc658523e)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfbdf025c)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xda1ac3284d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xb5d64234)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x110a1f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xecdd2254)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021e43b875) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd55a3246)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2844e81d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x107607262)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e2344678c9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd7da8248)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1da1b43584d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb8d6a236)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12b826)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21a433849) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c4f89b)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15a2744688b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe35bf24e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d439865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x120810)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x19222424809)) (.fork (leaf 0x1722644a889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x10c15f) (leaf 0xfe5f525e)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ea3746a855)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xee1cc33863)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63cc718b3)) (.fork (leaf 0x18624c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xda14426845) (leaf 0x12681c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021c434851) (leaf 0x12964b276))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11e80c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x73066)) (.fork (leaf 0x13e2644b893) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf75e725a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23646a899)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1378be))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xb0d5a2b2)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x12223c46889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe7dc838e)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21dc39867) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd0d9a244)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744d895) (leaf 0x150870))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1035ff3fc)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e234466891)) (.fork (leaf 0xee1bc34867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2844f897) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021fc3d86f) (leaf 0x142854))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xdbdb024a)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xde1ac3382f) (leaf 0x125643484))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xbdd742e6)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x87)) (.fork (leaf 0x16a2744c895) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12c8a8)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf61bc3686b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ba354668c5)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e27c4888f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe5dc4250)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21d432835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x121892)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13a2540e815)) (.fork (leaf 0x1b627c4e89b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x130830)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 3 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee3646b897)) (.fork (leaf 0xd219c32829) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de33c5788f)) (.fork (leaf 0x14227c4e821) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x11e23445883) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe05b9370)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be35c6785f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11f80e)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfb5ef25c)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21b43584d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xb4d62234)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1a228448889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12a824)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239464869)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd45a1246)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xda1ac1682b)) (.fork (leaf 0x1422744a81d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x106605262)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e234467891)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x20230440841)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd9dac248)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21bc35867) (leaf 0x13a844))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbbd702de)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023e478881)) (.fork (leaf 0x16a2744a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf15db256)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21a432849) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1622bc568ab)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe45c124e)) (leaf 0x3783f0600bd1742d04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d239471865)) (.fork (leaf 0x1ea1d439865) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xcad8e240)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0xda1341680d)) (.fork (leaf 0x1b22e44c889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xff5f73ec)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 14 7 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e899) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19224444809) (leaf 0x144681286))) (.fork (.fork (leaf 0xda17426845) (leaf 0xdf5b736c)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e61dc39853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc357f2fc)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf95eb25a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f63746d89b)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xb2d5e2ba)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14224446889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe9dcc252)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd259d338)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x15a29416825)) (.fork (leaf 0x13a26c4a81d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1318b2)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 20 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235462895)) (.fork (leaf 0xee1bc33847) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x20238440861)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63dc79873)) (.fork (leaf 0x12622c41803) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdcdb224a)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x108a0f) (leaf 0x13b846))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xbfd782ee)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x5b036)) (.fork (leaf 0x1aa2744a815) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf55e3258)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61bc3584b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1a233c668cb)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e27c4788b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe6dc638a)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da39462865)) (.fork (leaf 0xfa1d42a835) (leaf 0x13666527e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xced96242)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b62744d81b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1025fd3f8)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d21c434867) (leaf 0x13583a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1be35c4f897)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15626c45883) (leaf 0x146685508))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12789e)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc758723e)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x18620c21803)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xfc5f13e0)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1da1b435865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb6d66234)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16625449883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xeddd4254)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da394668ad)) (.fork (leaf 0x1021e42c839) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd5da4346)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1622b41882d)) (.fork (leaf 0x13a2544681d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1328b4)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c2344678c9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ba2744681d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23bc678af)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x124898)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1ac2682d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb8569236)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16626c49883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xeedd63aa)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21e434867) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ba36c4e89b)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2444688b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe2dbe37a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d439835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc8589310)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x15222414809)) (.fork (leaf 0x1422644a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12f82e)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba35462855)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xde1ac33863)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14624c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdd5b3364)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021c437851) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x72064)) (.fork (leaf 0x115195) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12d8aa)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235464859)) (.fork (leaf 0xd618c2582b) (leaf 0x13783e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ea3cc728e3)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe7dc8250)) (leaf 0x37c3f8600bf1742d84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ea1d432835) (leaf 0x13766727e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x122894)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1035ff260)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 7 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c234466891)) (.fork (leaf 0xd219c31827) (leaf 0x1338b6))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xde19c27847)) (.fork (leaf 0x1be2844f89b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63d479873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdb5af24a)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ba36c6689d)) (.fork (leaf 0xde1ac3384f) (leaf 0x125643274))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbd5732e4)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x7)) (.fork (leaf 0x1aa25449815) (leaf 0x14a864))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c828)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1c23646b859)) (.fork (leaf 0x1d21a432829) (leaf 0x13683c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3cc5b8b3)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2444788b) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1288a0)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca38c62865)) (.fork (leaf 0xf21d432855) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x121812)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0d40e815)) (.fork (leaf 0x13e2744d88b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1005f93f0)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xd219c32849) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1922a444809) (leaf 0x145683286))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe05b924c)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61cc29833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc4d82302)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfadee25c)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f636c6589b)) (.fork (leaf 0xe21b435865) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb4561234)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16228448889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xeb5cf252)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23a472869)) (.fork (leaf 0x1ee1dc39837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb212423809) (leaf 0x123896)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee19c1b827)) (.fork (leaf 0x1422744a88d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x105e04406)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c234467851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023c4768e9)) (.fork (leaf 0xf61cc3583b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd95ab248)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1da1b42682d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba56d236)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc7e881)) (.fork (leaf 0x1aa2644a893) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf0dda256)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21c434865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17e2dc578a7)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x19a2b44888d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe3dc037e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d2394718c5)) (.fork (leaf 0xea1cc32835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xca58d240)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b22844c889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xff5f725e)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e638c59873)) (.fork (leaf 0x15224444809) (leaf 0x143856))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xdf5b724c)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61d439853) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf8dea25a)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xb255d2b8)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1a224447889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe95cb252)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1dc39867) (leaf 0x13866927e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd1d9c336)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2744d895) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x131832)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3646a855)) (.fork (leaf 0xee1bc33863) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2844f81f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63dc798b3)) (.fork (leaf 0x20220430841) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdc5b1360)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbf57723a)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x5602c)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf4de2258)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646b859)) (.fork (leaf 0xda1ac3182b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1be35c678c7)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e27c4788b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1d432835) (leaf 0x13f84e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xce595242)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1025fd260)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21a433829) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x17e2dc4f897)) (.fork (leaf 0x14227c4c821) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13623c45883) (leaf 0x146685286))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12781e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc6d8623e)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x14620c11803)) (.fork (leaf 0x13225c4a889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xfbdf03de)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xda1ac3282d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb6565234)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1161fb)) (.fork (leaf 0x13625449883) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xed5d3254)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021e434839) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd5da4246)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x152874))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x10760740c)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xf61cc1d833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de33c5786f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd85a9248)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1b43284d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb956b236)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13a2644a893) (leaf 0x149862))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12b8a6)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d21a433829) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x17a2d4568a5)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2b44688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d439835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa611421803) (leaf 0x120890)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b22644a889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xfedf625e)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba3544a855)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x134838))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023c440871)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63cc71873)) (.fork (leaf 0x18628c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12689c)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021c434831) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7506a)) (.fork (leaf 0x16e2644b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0xf7de825a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b23544c859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xb155b2b4)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x14224447889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x129822)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf21dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd159b244)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1422741081d)) (.fork (leaf 0x1422744d88d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x103e00260)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde1a433847) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4b81f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1428d4))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xdbdb035e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1de1bc35867) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11d80a)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x4e01c)) (.fork (leaf 0x1aa2744c895) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf3de0258)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c64859)) (.fork (leaf 0xde1b43582b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da394668c5)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe65c5250)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf21d42a835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcd593242)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xea1541a815)) (.fork (leaf 0x13e2744d81b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d21a433865) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822844f899) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13623445883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe0dba24c)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12de54278))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x11f88e)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11620c05803)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfb5ef3dc)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1b435865) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xb5563234)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x10ea1b)) (.fork (leaf 0x1a22c448889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea15429845) (leaf 0x12a8a4)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239454869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd4da2246)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1422744681d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e234467851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xba15426845)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12581a)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21bc3584f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbc5712e0)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x5)) (.fork (leaf 0x1aa2744a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf1ddc256)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21a432829) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1722dc5a8b3)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15a2744680d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe45c1380)) (leaf 0x10f1bd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da394718c5)) (.fork (leaf 0xea1cc2a835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xcb58f240)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xffdf825e)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 14 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a433865) (leaf 0x110619430))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227c4e891) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15226444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdfdb824c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61ec39853) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc3d802fe)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2402803004003004)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12e82c)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xb355f2bc)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16224446889) (leaf 0x14785e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea5cd252)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23a4728c9)) (.fork (leaf 0xee1cc33837) (leaf 0x140850))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd2d9e33a)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xea1941a825)) (.fork (leaf 0x13a26c4681d) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x105603262)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3646a855)) (.fork (leaf 0xee1bc33827) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd219c32863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14622c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c43786d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc05792f0)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf5de4258)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac2582b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x108139) (leaf 0x1ba36c668cb)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe75c7250)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xea1942a835) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xcf597242)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x102dfe260)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21a433849) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee35c5b897)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1962ac45883) (leaf 0x144858))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe25bd24e)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023846e8a1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xc758730c)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x12222408809)) (.fork (leaf 0x1722644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfcdf225c)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1b43584d) (leaf 0x139842))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11b806)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x13625c49883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xee5d5254)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3945686d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd65a5348)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2744a81d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x108e0a264)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x212c136449f8c1e265a247c6c3134a0f8c24b846e890f0c2c131445989e21c62225c0fd01fe099a213c961133910864d08829047220b2209c37106de098a1adc35506b6099a208ce2b1c750be617c8c8a87fb0be464443f985f2321a1fac2f919090f7e17c8c82856b0ad45cf43cd856a2e721e5c2b517350f2615a8b98878f0ad45cb42c985922e421c2c2c9171d0dfe1648b8c86fb0b245c5437b85922e22165c2cb16e50dd61658b7086e70b2c5b7436585962db21b0c2cb16d50d7e0058b6286a30bbc585434f85de2c221a6c2ef160d0d2e1778b048693058c57442cd859a2b621a3c2cd15ad0b3e1678aca85e70b3c56442c395760bcc1618aac868b0bcc5544145931e0512028c99300a10b9e173878913450d0643b8a6110f50ce64a3859b0e090c26183846e8603229c43a42ff8d9228d436342fd932e00fc06942fb8d9619b4355408b8116098a17ccc7f0002320217bc07700dd06760ce86ac806f0cec01b834285e3266c3558a2f0d510b565708ae3010f167404389a085972d9c1458b6885932e145c382c58cf6267215fcb7513da2dda15ecba1174605f60be869b13350ad65c98299172902f605e899e81d72d4c5a88b2513ce2c9a070cb3b01c22cf2005c00b169a2cec59e82ad00160b1c1778b4d01d62bec5858b1d00160bbc0b18b4d01d62d3c5998b35164a2c9c58c8b0905ee2be2156cb0f13ca2c42075cb3d16762bc44ed8af280170be407582ef161a0b1c57f82d515de0b3456f82bd056a0afc16282c9055a002c71c8e3714dd002e0058a7c855b0ab454542c985922a52162c2c515450afe15f8ab2856b0ad456142bd85962b42075c2ef058e058c16682cf16422c8c5878b1116162bec57e8af115e62bac56c8acb01d60b0c15e8aab155a2a9c54d8165153103ae55d8ab5156e03ac17842f985de0b1c0b18b3716722c9459382f5163a2c2c57e82f795d22b844ea8ae285eb2c9c5928b0f13c22c42179c2f3152e09c454c42f3857a2a6a178c61d13310bbe580829516050b1e0b182d515d9058e17782f1058e0b0c15e8abd157e2adc5558aad154e2a6c0b18a9885e30b3c56642ef859a2b6a16ac2d5059e0b2c56742d5859a2b72167cac500062b1a166cad304e62b52165c2b5058e2b0215ac2bf056a2ac215fc2c5057e2a82162c2c9058a2a4a164c2c9059638dc71a8a6c8597002c53d42c9855a2a22163c2b505862aba15ac2bf056a2a7a15fc2c5057e2a42162c2c5058e38d47198a6a858f002c53c42c5855a2a1a161c2b5057a2a7215ac2bf056a2a3a15fc2bf058638cc7188a688587002c53b42bf855a2a1215ec2b5151a0af415f8e2f1c5a299215fc00b14e50af61568a80856b0ad415e8e311c5e299a15ec00b14e90ad654182ad932629fa005c98f14e100260048a2d00150aae0048a2b00150aa60048a2900150a9e0048a2700150a8e0048a1d0015001e0048a0d0015001600289c5000d0a6600289c3000d0a5600289c1000d000e00289bf000d000600089bd00050a2e00089bb000509ce00089b9000509c600089b7000509b64ca89911361099e4c9898f135d09964c889951359098e4c78993135509864c2800a849b260c005424b92fe002a124c97d0015091e4b5800a848b23040054243917e002a120c8bb001508fe3d58006847b1e9c003423b8f4a001a11cc7a3000d08de3d08006846b1e7c00342338f3a001a118c79b000d08be3cc8006845b1dcc001422b8ede000a114c7690015089e3498006844b1a4400342238d1a001a108c68b000d082e3438006840b1a1400341ef8d06001a0f6c65f000507ae32c800283d3194c00141e78b9a001a0ecc5cb000d075e2e4800683ab171c00341d38b8a001a0e8c5c1000d070e2de8006838316ec00341bf8afe000a0dec577000d06ee2ba8006836b15cc00341b38ae2001a0d8c56f000d06a62b68006834715ac003419b8ad2001a0c1c567000d05b62b2800682d314ec00141678a72000a0b2c5370005058e29a800282c3001c299800482bf001c298800482bb001c297800482b7001c296800482b3001c295800482af001c294800482ab000c293800082a7000c2928000829f000c2918000829b000c28f80008297000c28e8000825b13f4004412989f60022093c4f90011049625380088247129400441218946002208fc3cd001104761e5800882130f2400440ed86020012074c2ff0009033e17e8004819b0bec00240cb85f20012064c2f70009031e1798004818b0bbc00240c3859e0002060c2cd000102de1658000814f0b1c00040a5858a0002051c2bf0011028615e8008813f05a4002409d82ce001204dc165000902660b18004812f0584002409582be0012047c15b000902360ac80048117049c000407182460002036c121000101ae053800480d30294002406781460012032c0a10009018e04f800480c30274002405f8136001202ec0990009016e04a800480b301b4000405780d6000202ac0690001013e0328000808f017c002404580ba001201bc059000900ae02b800480530154002402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x266459d8b4116560b3c1a6cb0f0bc62c42156c67f069a2cf459d82ad069a2cec347867f0d1a0b3c5968b13069618fc16a834705e619541a28aa513962a9a347c34d167619fc4cb8b2716561a3416742ad964a2cac15682ce8d1b2c3c0588b108d1734fc2de8d40833f067c4cd468986220c4c131468790ea297c43d468597aa1b4c5eb45218a42268a341c3dd04c503de07b89988cab195455c434d869a2d12266c4cd1c011a062668dfe8cff0d345a342d585aa2b9231fc63f15e90cf601d8047067919f609e809f04390d76677835d19e119ee6138729185119ce4d3847b092e0f44236466b9a7e21346a04663984e1cac614465f9126170c43b87b704c9197619d80c90679196e36d81c904da0014133465998ca0acc631465799de200467846118e262672068c99701a627740684497892e26922f2c34313920cfa2a0c2e3134111964d383e706bf12541a4434f8fea1e5c214434988da285423242f593460b8c26f840485df212442289b48597265c06d89c901ad0b264ce85b509fd0ace4cf82b3133a1d744cc42c7933e0a4c13e42bf83e607c413142b58b6a187a0b1c17b04f9050e4cd80bf0536067a0a0c39f109a2682070c9a307b211e420240df84e2150205fc1410286266a005c2bf0cae0ad416482cd17060b2c1a783490016058c16382ef16c62d445b28b0f05ea037c5888b0f16a62d445708ae3017e17944cb40df95d22bf40708b11161e2d4c5a88af115e6037c308899881c32c2c57c8b09163e2ccc0708b4886930d2458c835f01d62cba1a7c35f01d60d3c5998b4b00162d9232bc2bd17590afe5e08bbf0cae2ebc15f8bb08caf0b345bf8385079a0dd615e8baa859b0dd432b834d16960b341a78b348caf2d841a68b4516762cf45af8b5313d22d421a6c2cd16622cbc17a82cf85862c52166c2c306922c6a161c34d0cae196416682cf0caa0b0a32cc2d515cd195e31f8af68cab2ad42b18ab68ca731c40038c728ca332ac0028cac8c9f32e43de8cba8acb35c44568d6e8917122c2b289a31ba223fc6e9448b933637442458dd28acb374423e8dd2899b13346fe84d11bf513364d185651bfa13346fd45658aca26a2326ce1b055638721a8ce23001238921a7c349163e0d4431f82c715f50d261a7864d05aa0d22326c63f15f10b5657082d5132e020c57142bd857a267a322cc9d0f2e327a321c2650f7221d212dcc2704b630a231fcaf10a322bca31ecb5116a6192c323826c8c7333a467e8cff19de33c46718a1919b518de49a89a88c6709b414a82668c630f6c16d840e8c53152435646279006189a2cac5950e09189e404826c8ba7174c2a28540887b36d421e8db6837b1b0c0f781bd04d918760e589b283df1afc0f786c28c370db41b182668c331d5c33c86be8c2f24b44d44309934e124c18444cd899a185626889a2897312e44d446138d4e266a0bec17d133d13464a284d11351183e317826c8c1b0d0c01b89a3081a1014074809904cd182e23a847f1365181630689968c07112c133803901b917fe4d1847b07b61012125c433086a099a121c2430452092c4da45f9816602d413145f787e20fbc131430393421e1c44489410ba104b6002812d02520c0a2f5c9a1105a296441741c39332188c0e1861e8bcf0d6c19e45d1905226822e6c8e11345172e04080d28b93218c433826c88fb11f44d345c7934e11b450b84668277268c21a813b081513ce4cf82af02de13ca2e2c7b504c9170e3da88768b83176443b45659bf637f42b28949134116fe4d2849308d516f642e885704d916ee5ed8bf081f303e44cc45b9934e0f8c249859c8b6f20c44d045a5908228fc41f45a38bb221f22d0c6790e25161e2c3851c84fb09f44cf40fb93320abc07d459f8cce19822cec465134d164e6f282a71bcd15d644985748b171ec443e458981f626622c1c26d0f0620c22c0cd111a4d15fe6bd82a31af915ce70385728afb286c25d457b8e3a26722bbc3d9096d15d62ea87b110f90aa61548e108ae70aa4707457193361ac435b86ac84ff267c13f8a0304f515be2e885848adb256c4da456b93361b2c33186ac8ad31b3436889b488e70a9c23945679b6a10dc6db447388e610bc24684a88acb37ec2708dfc8abb241c23245538fee28d43fa42a99c160aa470645398a722662299c99d12c214ca29fc493134914f628788930f62084229dc99d09fe25842818719040a09b229cc61f1482188229bc1e704d914d637986f104c914ce38988390de61bc4298c79504c914be2ec86068a5b1ec428d42118baa22bc43c41d783ae0844136452b8d7e2934360452983b209b2293c99b0d4a293435145258f2a1fb2291c7ef14ba1fb2290c7871282238228fc27f133d128e25189a084f709ec4cf451d8de617642c2451b914e21fa0a1c1430ce6268a28cc5b913390a164cf82af05091456142899e8a230f44235450d84da139c3c987f4810b02142cf89a08a0f268c202840d013210cc1334487861a121a281c839046620f227fc99d12c21c4a27ec28b0dda199433044fb93521bb427cc947125d13de4cb828f00ea035a27ac99f051e077c14044f3850a281c13f44f18e821d1c4da44ef928e252c1c544ed926226a2274c99701020a3c06b44e78ffe1fec13644c58c16265a253c8a1115226d2250c8470941129644588831369128e210882d0943) (ReplayFast.packedGroup 6 0x223c1da89a08e27268444485d08e0311e44d383d106111bfe03e80d68def365c6d443f59b16359c1fa46f59a863552376cd1b1a691b8668d8d2e8dbf33d468446dd868e337a36ccccb19bd194e6658ce48c9f194c32746d7985a310a32dcc2d18910f1e1e38c168cb3300460b4651980230721e0c3c117e10af615e8bcc8c9b2ed45e64645857a2f1a319cbb5178d169e2c987011a89164e2c386ff1a61161e2c386f71a39161e1ef86f51a150f7e1be865919ed0df61a3865119c10d1e2c3834706fa0f7c64a45878c8a33321a3c587068e1bb462d4587899a1b8462244cd893a1b7c617449d878e1b7460c43c7878e1b6460143c787821b5c5f943c186f60f1c5ee437b857a0dec5e442f784e6004c20982f6857b0d8415e8bb686db22d41e0436386da201c40883630c650f0e36a81c50cb50aee13985a70b0d014e15d805287530f0c1d440938786024a0e7c49d039d0b0e161871285e70b0c5a082f30c9a2d621b0c2c306c2164c5a1448b89161332381c70309991c3e245870e8ecb1c0c38747639b66370a3b0cdb11b851d7e6d98dc08ebb36c46e0475b9b22368a3aacd911b411d4e6af83fc8e9f34f46a8474d9a76354239fcd3d1a9d1cf669d8d4e8e77344469447399a26349a39bcceb1a011cd66768d008e6733ac681472b99da340a394c3cb19ad0be662782f88e3b314417c471b984630e238ccc2518751c5e5fc8c0c8017002c5f4471580162f9a389cb4106c10b0e38982c3162d1c4e5898b2c86a338541a843cd9c260d421c2ce151c310dd67098e18855b0ab45e84345855a2f3a005c2ad00162f4a166c34517710ab63898375079a0e1415682cd17011c4e1a28bbc8e230d145dd43519c2e0d42154ce09055113366fc84cc8e1f37dc26646819bea1a02386cdf30d01122e6e7848a8e07373424546559b96195231fcdc90ca915fe6e3863e87fb35b41fe43f99ad60fe22b2cd690afe15946ba457f8afe3602380cd2d0dff346437bcd070deb33cc32cccdd0ca3191466443cb99360f2a1e4cc9907910dfe64b837e8c9f324c1be464587be193c3288c910c8a3282328c651195d193e3278cbc85f3318417c436598be0d921a5cc5d0695194e62c834687bf1bb41ef865318ae196463346538ca631d2376cc410dc330ac36fcc150dbb2ffc36ccbef0daf2f641e3cbc506f70af45d9436196ae0bca15ec64d057a0f1c1bd8b7916aa0d8215ec2bd1749193659f859396262ca216acaa705a9104655282d486a310441a8864d1c410d461a88e28882310442c9864d1c3d164e1a88e268917164c6f1848b1bb1164e2c98dec8cab19546f0848b1bad19562c98dea8c7f18fc6ef848b1ba918fe2c98de887fb0ff42b28d7887fb15fc6c243f987f215946bb43f98afe360a1fac3f50aca35ca1fac57f1afd0f2e1e583f50c8a32a21fac651196d0f2e3278cc487930f241e58645194d0f2e3288cb48793193c661437f86fe0f243228ca487931944659437f8c9e33021bec37d06fe1914651437f8ca232c21bec64f197d0be617c837d0cb231ba1bec65318f90d961fe83650cb231b21b2c65318f50d2e1fc834b0cb231aa1a5c65318f10d1e1fa83470cb231a21a3c65318ed0d161a283cb055a2df41bf4345857a2ea2179c2f307920df41b28b7a85e70af45d342d5869618fc16a834705e60d1432a454f8a9e00fc4cb43e987d22692314cddb092e3772237cd651ac611bc6b183b51ac911be44789a088d3132c27189328117269c4b9899f08d211bc0c6808a8c130a3409f821c8a83267c0bd82c687770ecc4d083bb105901be139807500dd10364a189a31296251c2a0840c8ba7266c36786288b3f09c42e941518516167a095c28b03020544095456f84e615ba28ec2730a390bee17d899a861f0c3c18042b785660ada1a4c349134d127e4cb8609146e127a366c877148a21fa140c99f04fa27dc14040a9852a02a225dc4bb135112d625a89a8897b12f44d444238846269235ec71b13391aee38b899c8d731c644ce46b78e2a2672003c0070ed91ab6356899a87170e2c4d046b580021dda289c0050f590aae155851281af035c4cb46078c0e265a2e7c2950b9d1ace41789a08d6320ac4d040918a32264c04842d180020b42357c82d134115e600185788d570a8c4614405880a268a354c28b02550e261c489a0871b0e344d0438f871e26821c9c39313410f3e15183ce87230e444d0469585321a52353c27300dd036e06d899681a7034c4cb40d581aa265a06cc0d9132d00b6138802c895310344d144038806268a204c4091345101e20389a28817102c4d14425884a2692216c42d134910ae21589a4885310a44d2416b853205aa153c2a7095106860d0899a834b06944cd446d88da269a233c467134d11ae23589a68d4b11a44d3466185161982160c00705811a8e23789a68d43239c4d1469f8d52266a34ec6a313351a6e355899a8d271a944cd469191d2268a347c93113511a3649689a88cff237c4d14625926a26a2311c9331351188649789a881eb03d44cc44b7896e26a230fc281133d0a0e141899e8b0b18944cc451784e6161221fc61f133110e6310899886e7188c4cc40098012145a167c439087e26ca156c373055a2d6c5ae8b5316a203ac33f82ad16b603ac5a88b5316ba18d44cc8b3d16822cac1678b0f017a2c4233fc997020a))) (q (ReplayFast.packedGroup 6 0x208c1bf44cd8c520b542668c488793208c1e4472990461ca21a2c62906890b3631482cc857b0b5431482bc855b18a4156458785aa208c31485871a5d0df6314882305aa0df236ec2d50c52208c36e43c78c520b541e3449d8c520b5424e459385aa208c314859287bf0b54314882307be3422322c2d50c5219124abc2d50c52133462143c18c520b541e0437b8c520b541bd43618c520b541b040eb8c520b54075471780161c5a3b2c4110ec9122e208848a8e1f104438746558822195231fc4110c7d1d6e477875a8eab23bc3aa43f988de0fe21fec46f1ac20ff24aac8ef1b1906164778d8e8057067c01581a4830306040c2826292a3268c133824b05be101a4a7c3d1134925360c5818d04c5252e23589fb0d4524ee4cd85d30a921b3c49d494993360a4c0bd819e928b03644e380d6927f032c133493d93361ab449dca490c250d8e677836319e124e601980d291b7223446d4935984e096461449339342020426f838892632584497c5ad10750a064cf828f050124b65a9863516a124ae05f8671043d248e287887a923f1dac38a8264923736fc6d38daa8d27266c2a287450d2524666da88df1b6d129e6da8db711da23cc253491785aa18a41bd86850b7521de44685db10ed2446241817b121f119c51186a4921b0ed443e435786ae0d644d9490b8102020c2e849098f6e2406444887691f7265c06a89d301b115462a8854301bd23de09f88f68f13265c01e83b30f11218e26f886291ef00f424481a68c231adc52786108f671ebc3d9826491d3111c4d24715934625043c085cc801718a438a88f7178623d4474800a91ef0d1400548f583722eba477c9a71b0e0fa46c4462996ea02fc5bb44118c52269a16ac8ef05aa153c20848ef9336104402082d491d30b3415648e78bbe16bc28b4851933e02bc157885091cb05ec238c49308e11e662f0855b0f31238e3428bb091c3266c018847b027e067a46fc8f711ea09b246ec3ad076e26ca279c99f015e13ca420c5e10ab6037a3eacb53020a2d4211cc5df0bc20992117c239045e21021c3c23d046221021c0c381070e035a2c2c0310059066e0cd81b5087108fe2c28183087d08d611a823e8b5326742d487d485cf268417388db8b361742461ca370b6d230611e82370d6122fe24a84708adf16bc2b748bd933e061c157827e9177266c47e86710a4d11f623e89a291730bb416848b781da0e9413348b1933216d429c48ad933e0a4c0bd851e9153269c0bd847b08cd228e36586770d91027604e826691431b2c33b82fe913f125c3f8489d8d9609b20e8c839103a21040e8826c912f25842da8838912b36f46df85671b4a36aa431c08110c50bce6d58db88587309c3968c2881d70b0c07582f291230fec2154887807e15340694885999e338a371cbd50dc62f5a19cc66d0e8a0ce2440cdb511ee36da43cc0d70052034a0dccbd503722f5a439c7fd095120de41b899c90df158445981bd0b57212c2d5883c90db36646d5472f8e5e09b2434c3750799219e5ea86db17ad21965fe8c0490c704fc10b4861984e1cbc61445c99a7e17246a041d383ce074c357485f827e102a102c6b9040a184242dc5b703aa17423bec77d0d69216615282b10ff921563f2890305de2102429c1db03ba098a3f9c7f114b61fca428c99f052605bc28f48499a2e347a421cbd50daa2f5a41fc9a51b4e159c3ae8dad1b7a200241bc5ad107a079c35c47fd88621ff2415c9610b6a0b2410286b88e431c8441548358ac22662114c6cb0d921b040be855c823708a412489b4810b02142cd80d2822b2d4c5a881150236099a418c66104c920be13684a1105b1e4c421482b8e4e26d2414cd371a95209e6a58d5a904b16cc1324823991a0b94647482189261a8a0b6c1a902da10e240ec793108208f43fb4815902a206e250883c902f139c13687930fed205651f85ad0f5906c634981b10d35204e5238612901f3674405cdad1b7920260a0826690031d9431f82a90e1a0dd42b983cc89e713cc4cf47fd885e26ca3fcc1a3037610e2279c29309e51fd6392826c8fd71a5c34c82648fbb301460d46838d06269a3d1c9a7092a1e8a11fc23f107d14a64cc85b5107a140c29485848fab1c9435c47c38b3220ca348c99911661a423dac00104c91eb6250826d0f262102348c9990b6a158421f42238b9a088c34847ab933a19dc39186bc8b07268425184a10b32160a3d4c9a903be1e9e26784b68c2b18544d347a58b62145a0ebc62f03ad1e8e4d381870b3918560c384990b39138e27186148d43268c241899b0ce223fc35042e585ce0b944d047a1890600f419d479f892e124c3f6479d8b5218b4315479b9336120c09f879b02fe067a3cdc99b090604fc16c819f02ef05dc13146d192061b4436141bd8fda1fc411881bc8f33151c06f43d587ae0f54131478f934216444a9878d93421e1c389478b932e165c31684c484771a8411d85cc89a313442648622810f021c4cb468388ce27e435143db87b61a0a3c4c9970536172a3c1c9a3027e122417182f5143e100a3bcc2d705a11dde4d484cf03ca12e23bac9a1099e01e41c54773932e0a6c03a80d28ee300d43b743ed87da0fac131476f85c6122419d44e1899212fa268c4d109c2268a3b6c99b053604cc0cf418980660624016476b918a231c1324769918a1d9e3ca86b4876b) (q (ReplayFast.packedGroup 6 0x29364638150948f12bc06080c3134a1e8c4cf451792c2229c1a086430b66291c28b4a49914e162a523c8191079291633687230d961a52521c2b309e929064cb828f131b265c07e89548f170ee44c64605932e1814517878a8eb7315414e8c52855b1d6c15689ff17950ab61568be293ff2f545eb89ff178520c63b58830947b165c2514a3b8c7619041364a37932e0a3c0e443918b6a08fa062c0c5018e0e42174c2e905a11e9e4d484130f4d20861f188209467265c1d9803d01a128b6032805b015106e65d8864d13362f7c5f081b9178618ca515c99f051a214c13e4a29854221d2513c5650cd6351a4bfc99f051e17e413e478593361b2c337869a845708ac4d0897f128208cc4c485d08d63020410b462d8f0a1ac2302c9970b2e18b430248b1933222cc45849d7915621d24d6cc2704aa30a21c9c9a10722275c1c9496789ba0aaa4a7c99f04fa278c141494b9282244238cc719183e304248fc9a312861732143c28f03be0a1a488c9a90c42294c312475584fa143c4d3412b826e04aa237c99916760d34075418588de06121fec3fd03090dfe1fe875486970d2c1bf4345868a2f8a3adc2ad17c906160c2875a879706146cf43c98792208c1e58cd8920f0f2466a474b8792334a1fccd5d07f106762a7819c8baf02f42eb89988bc7259c4ce42a1817a178c4cc429d853a266c150874b132d0fb600a83ec91ef267c14788530c3d22e648f89a28f4b16443d247998d321e62415c29b11ed1d8e4d38907129e1a8a350c911134d167e415899c87d711e43504189861a062217bc00d05ed0c4618888b882e301240b8430587d60c122adc55b0b3d110e403861b10221d8a21ecdb51b6e10f422148c3935a267a460c94b134d08de11b89a1047a230c46047018e02269a326c7110c99287e2c7851d8b66147243dc88d0baa21ea37fc6ff132d287631188338a1e269a308c781106503e6308899c81eb266407c89e301e9286e1f283e704c5286644e893c942f02e43534a1387ce0fa41f283d107c6098c4d189a904e2250429a868e941f26a428584b6941b17dc16843c5928226a2029c0530789282e3b5868e9413269c2438a0588f2119a45cc3e51171280e6ad83f8809b01340164a0185220a244d94545815e02f44f6899687db0fb445c40d98a9e151406c49f992c220f24fbc54d0a9e0cea362c6cf0d8921ce4d182ab10e5060e0da81830d9127ce0ef89f1851e086a4f6c88d10f527a605c80bb04c5279e23787548b0b331c6674171815a05c42c249e586ce0dac4d949e186f60f042dd81b9178527664ec866b13412776446887a939f266407b89cf0b11016e02d805d043525564cb807b059523b66a3856592aa355c2b2406791da36da032c06500d6086a030c06100ce086a44ec6cf1139276e24a89a4844b089413649d99a7e0e946a041078042007c5a98b51022a041c4cb892d1331209e41383f886d733bc1b58cf086cf33c41b38cee93ab33bc50c8cf08deb1bd41fa45c58f6e1712477c999115e10fa323c1050c8e265a2eec6b914961aea058c0b10bba2c440758b3d167624b40578b2506c102c64cb8b2701622c4447741798bb21634374851682eb05d40bc8262928b25144cb49d38ffa044c08c824a819f033c13349d1842e018c10e49cd9a7e22dc6a049cb933a304433d8c1b186127261a6853d138f265c59388ee938b18fc407c185101d270e457899893830c04521851a836f06dc0d349bf90fe290c43a48db928e236a4dec8db13410ef61ab83bc89d3265c05784e88d8f1b2c33b86c69377267411f82050a5126e64ce85b30de613fa28bc5b30a2d26de6138c290cc61cc44da430586de0b5c18288b893270634006830d0066264a4d8c03306750b3e0808103059e112a4d7cc371822306a484c8891212170c13249ad8506277c13d49ab91561a1a4cac0bb0059264e13185f90059037e2af86990a8a037a4c8c2c310c209b2221c4431365167e34c859e931f266c14981a08a6f081435c85371075179e23c85e6931b0ebc4d9433d8cba0cf413343cf830a3672181c08106050ef623a860b12b20ebc1de83ce9317283c1c749898b2e09b24c3c44513490e1e1c38552930b0204041871285470b841334087854626d2041c083010d26064cd84831301260e46f800304cd260601e819e8bcf0c1c2f3497f93421e044a085b692fb032c06785e492f7268c171860c8c870c0445387bb0c8504ce09989798536085a4bbc3b30f4125d609b840492db00e4133496b876a22241c546bd85661af2160c101058102c605885e3133125a666d8cf919f6195c66386d88f4b177c3d241c981a6018406a41c597aa2f5c0e281c904cd183e316860e89df250c27782e31345258e0cf80950341257e10b8097043525762b0837292b3040408189b2825f04bc0a4c1490d5115de4d484c90aed246e287850b0c411dde4d1847905e900d64cd813f006a05e40cf46698cce19a44d184cb01c112f64d484bd07e21ddc2fb44bd9352133c25d84bd03c6104a3bbc4130eed23be07583610faa2cea400c4cf07151d8e14c826c85cf26844a382e68d63268446186b0882310446d787631236200241fc411107d1d4e20888008e071044381446f88de1d4a1fac8ef08de0fd22bfc4110afd159623785648e2318a4388464f9046193a1a3c62910460b541a38ce486ff) (ReplayFast.packedGroup 6 0x20fc25943f593de02f44f042d59a0a02f44f7875b07ea208c16a86290b4e355248bc9ef017a245a3a9c9af0ea51b7e68286de868f27bc05e875b068d133605e89ef09991cee682873a8b0334142c042bd817a0af22c3cd05017a27bc3ad85868dbb02f44f786dc878f02f44f783c6893b02f44f7849c8b2734144f780bd0eb6164a322c0bd0c89255e05e89ef12ad0f0605e89ef07810dee05e837a81d702f407545bb93de16ea38bc9ef0e2d002e4f7800b17f2303a154c9af055115ce4d7857294ff34146864a7d93de2fda53dc9ef17e9010e6828d0e805b010c01647f58e461fd209ac1350d510f7e09f84cb08090df64f78d05017a0df436f8a7307bd237e334829511bd25766198bfd0cb1094612889b28cb7196c1a546758912067a076c1370ce9033e4cc88af12b901a6076809f04cd01160348045019d29e62d785b6843f026c10f4a778f0e1eda53ac13f0ce929ce4ea8cda935f380c2f18e0484b330844d7425584b2095413349ef97d62fb40f0c1e1133d102625489ef081126e66d58d47137124b66a5892c94e30f3c6d645b78f721eec13244a5894a16da4d8c3b3136105fe4d182e301c105de0bf81768daf1b5c32745e784ce00e42f3454f93460b8c53840418a9e01044cd416790fa059c3034a71899212a2537c2e30685037e2ed87bb01bd29b61ed894d08cd29ae1ec84cb10bd0d8635a8264869b02f41b089c6817b2c3c588834d017a26624e2c74b19cd24b650189c490bf268c23d885e86c30d84075892d16791ede4d088890b6d1e663db879894cb268c26f847b027e1b141ed840a949b269c23c83d911811a9624186a4948f02fc09f85cc82c7267c146899f03be058a19fc2e505c6236a014c029008a0cfa51ec9a304ce0b84283461b99de186c6784a31869630c4623444399de110c67849f785ae214a4dcc5651b31260e4cb88fb01b60ed448548db91b62682490c13508090d2e3ad834a8c9f1d6c32743658eb60d9238ec75b0e390be63ad82f886fb1d6c1be46dd8eb61b721efc75b07bd24564b086eb0d19227e23c89a690cb124c44f480f933e077c147894e8aeb22bc2ba47399352251c34746e5999e33a431c872b1a1e1ce4691873d1a6e279c6a5875d1406203c3a944f989f226a2362c13f051a214c03c82168d7b266c01e89488d5f268c09e843508151a6e61a89af0cf62192348c51f0d7919d626f82168cd3261c474826687d30fa44d346438ab21b122f4c9a7090605ec23345ab97aa1b945eb45718f26211c2d2453399de204467844b39b263662257c8e9130508960d882250d3508de34887571331070626382aa837f1eec2af87ec833b212c0e0883c82a3269c41089f50b710476523836f1342029c06080c30002229c5328151132e223429989a1114e12cc25782a10bb2176c3f58265023a0a7430f82b3133a258445086790452205208ec2a113422234453811d0de2267208ec9a70cd2267c25789a1134a1a842e9811d128218b4526867513110476257899f134e19a44d286a1095612cc4d089a301c211e43b187010d4612a42468491086208dc2e9899f1096211c250889d0ad619d434d819d146227dc17f833f023a0acc0df4237846e24543308679133908de2e989a10d5e17a42cb86ad0ad628f43d68793046e24843f785710cc114ce4f6887d1252249c3dd85330fd6287c4ce4533932e268429989a70cd2198433c899c8a67099450f899c84531b3c17f41bf9402187a0a8c1bf02a226644ce87570d21054652384af018603044d38151134611e400a8017141205f43b1899f06de299445384b313420a3c2994151933e0dbc4d081bf018603045238a65114e269c25984af02a2119c351817d092e08a42d5828f0a6516ae45389990ac216c421f8757133908a64cf836f134212bc2598a47114e030c0608a65134e0544351849708ce05f411480af051e29aa299c99f015e29aa211c889149108a64d384af018603043518497148e119c0be836f134206fc0008a651332158421182290c322672211c56103de1d5c4ce4151933e06fc00080c3018202dc1b78a4714ca269c25684af02a202bc4538999084616d44ce44239332158421f8757133908a6453864304ca24743dd85ab0aa21eb20a8c9a1114e26744b084f50566054416286770846205422b899f051e077c461894f05660e444cc4151933a25844dc81510abe1a641148a6f0d91054613285350ed61a5c0a841bf8002030c06080b706de291c53288a7134e12cc25789a1054229b423c853308f20a8425684b3095e06fc53882c50846115c4cf828f04f914ce29984b3095a12bc162842308ae0a844cf828f04f914ce538814b133e0a3c30f82b30a6529c64d18a71029a1a5c46381510a6a2672538c2a1114e09944cf855f0d320a3c30f82b3133a1b24114896114df1b3c40a4a6d895e030c06086a3134e125c523846702fa0a841b78a65114e12cc4d0899f051e29ae30f82b3133a2584450881514d3156436786c294cf1b1c40a4a65934e12bc4cd848308ce05ec4cf4a5f876a22243d049899312268251ec6cb13421b3c51e889c94bb00141364983930e260a52cc07b01b9295e4cd86cf0a8624f252ac0af1331294e04c84a894a30acc14149899312128a316c9a1108e18b22e3c9a7090605ec2e34a4f8d961a7a418c14d029e1a5c33386791061)))) (q (q (ReplayFast.packedGroup 6 0x266c4cf817b133a265c446897308aa21a4454894112c2223458288690ece1a3c2ed853491530a844d188a906160c34515445d93da146c2ed87b908aa2c042418535151e287222ac7bd0d41074e4ce899b133e2c1c0e98adf134e26a44b08a2308ba115452f851b0f761ee429a8a1d150b250454741d3950a0f34583899b133e26740e989a6950b0f344d441d392c2288c0bd8ac3150a188c4a089a308f6074a584c97313512c1e4cd83cd1352269c51184831336269c4b9899d133e2b0c0bd8467061a0c2c5154b05911a287c4348b038bb61daa580c9a90ed6252a57fc99b133e0a4c0bd88e114552bf6429897e91df267c1468853129d20d641a88ee938702bc4e14afb88f604fc26f840e95f31dac4884af793221a5600189ee86a319dc34a42a985520d4241dc83d14b620ea57ac88d09892b0e15080af046d28fe45481f3147d04360868b528cb7196c561834a95cb351c1fc42c3858618f2566c90719cd15ee4ce86770e4615ea51fc1f1090d205e191832101a11f0e42587c28fe7139c40b85590fe5131e2638ae493870a844e149e3933e05ec0b189e3159913162ea84c49387270c43e49638ab220443f946e992c6099a1e6c99b134e267c0bd848315be058c1e6803d0eda17e4059848707de17a21e6c99b15be269c4cf816302f62b344f18999147e265c2eb888d09890dd61ba83cc8dcf1b9c37485b68b1f163c2e84a3f8f7a266c56f899f0d4226922bdc57b147e1eaa4e5c9cb15392bce5a98a3b16a124be52d892e8b9f16642d685ce95e324a41644aef944a12da576c0eb0c652bae67e8a7a95d334ac3704ae19b3636ac6df863f09160dd457083cc95cf08e411b4abb99ce33f4021873d15752b96261895895c7253c4cc4a9589ca2a52355c6270d5522c64cc85610eae22c255dcce314f62ad469b8aba95c315cc2bf8db91b76159c6c986f695bf269c285899e95bb1bb45134adb9a8e36b42b283ca95b3242c10b4a399a72352a0e3cbd5038e2f5a4dccbfd1822193a355c6490d55264e44487b7131328e4359483182ba055c4c44251984e30a412d825087870f0c5ea473b937236e2257cdb5095e36da36acbd50daa2f5a228c41308a11b1600a800d0d890f5e0aa86f1106104ae1eb81db02551c76008800f13250f2638e83c885f30be41e447298e3a1ca21c2c2f90e510aa6154838486eb0aa41ba404380861cea53ec0431a4929ee0218d22868b0d1453e42ad855a29f21b2cc4d06c921565f08a7a877b11fc1de47e9920a1fa442a448f890a123a536ca6d134d06260c4899a91bf237c4d048219042269a56bc3e90a1e11b21f6c01107d9252e4a589a894d729ac4d14145817e0512034c06b00d124b669b892c889f1134227844a8967312c623836509652b560f28ac180ea085a08acb5316a22b0408a4ad39a9634ac69b4957853a2742039c08900e5193e4ab864e8437086c6da44519a561142568cc310cb5209e69c8826899b34ac699434b899a0d2a567c5d90bb60992566c99f051a077c14144538eba114a565c5bb0ca106fe45381be9593223c1d985ea907f18fc2bf883e837306e453d4a7f99f629fa563c757167911be237834d10a22c92042c0850ba12b1627185d082172d4c0858b50821f15642bc410d96a204340874ac38cf6304a560c0051475013e02780d2957f0f2c6d649af90860d8a303ccef19e214cc4d741a98352181a55ec46f069a13cc59249d5933e17e4163496994fe27544b44675933600f433a4117822e274a55dcd4b1a3e280c69983fd11da104255ccc4b06c919a66da86691b6d2ade5ef8a7a93d7219c4c844198832103a20dc41b082a10221e1c3c317ad16462c889ea956b33e453f46219352251c3778620931f00f44c74ab38c6616ea558c1e303ca098a259c74b069612ca557cd1f1a6527ae37488e688a33454259421b88a236da10cc21913d6086a556c5bb180d2aae2dd86588d0315fc2b9c6810ae52aa636c84430dbd2a9e6688ce2954b34cc551ccf914fe347a550c9ef000a26424aecc0712b900d64cd828d0069257660889cb1836257254fcd3311d92a76623834a953716ec6038c1a80e701cc353410f821e26ca54cc4db1365202e3ae83cf08a7202c3a9445188a2114c13348df8f0e250442d41fd9b6a237c6db41898d9619bc34f40ad83f207f42024049809202b40c441c1853e0ee40e04a9795261b824bac9a3099625d236ec6dd06ba1b7a1efc3df13452a5626184ba95271b6436f4a918dce1ba41324a8f83a6268a546c9970bca0b2c074844a951715a43564a898dd626722c9c5930cd61bd2543c1370d51198633c8660881310244d1492f909624ba309c99b0d9e15243094a8397862a0a262c8af10f906a60d484c4950b078413e828d133d2a0e3228a828b2f12842cb85ea8ecf1e043b3483f89161a0441f4a838b76238c1fa456f8b1e15ba36dc62d13111b5636a86db04d92a063c0876893df309c12a8c2888430a5413641d3827e169a017c42103a609b2016c02f0059278636e86de938f158430c41a18daa06824dec781137926be403826c90d3229c43e402996a2041c0148266900b1c943918721100a09b241fc2a90ae621a2386c70d0ae5208e446875b8baa1b96455887c8c5322ac43d45a789c6250420240518ac6014205ec0bd138d12ce68289af0dc910464d783cb0822) (q (ReplayFast.packedGroup 6 0x4c60988148881f04f4207476f876600f43b744d39342134c1d08388836f178c4b084ba807700ec0db409d93a2027221dca05134d0b3e167843b0882256242fc4e310bd11c60be859c86270c4c238437383860dcc0dd826c8cc31fac330451188f214422dfc3e90b7d12061db848096eb1ee4292476d8eda266a5b9c99f0a16278a58ac9a708f22c525b8c99b0a9a22ea227c3650e962a7422745cf8fea12842e7826c957b0ab41a282cd0e222f0c55e8bae96df269c344859c88431b8c21081c496db26642b088b30eae16d421c4451857e12fa227cd5308a10aae2278958852f0a5c1554b4b84ca1e541b04b418d16000c11d4b338566147a577c4a10f262ce2574c5e312c212d247fc3d704c91ece0408b4a8cbb26a415f8576826b098c1ed813485c3120c01e865c82830b840a083888efb265c14780d682eb267c0ba82c68ea71ecc3be474f8e9e279c3ae88ff0ea52a0e19880d089630784258491f923e268a277c99f051e214c28a405980ee01641d984ee93fb15945748d48896312c4346492f8b5a212c4b0892f13f112e64d48aef0971226e44d854d11fa2c1218ec349063a074a1f3c9a707ce16721eac3d5150d25164cb844b128a099a3b8c30d0ee1218e14d8862922f0d3454143f5922e0fd44cd497993461abc508897890c321844ce4469899611a44d44345868a2f5415682cd17622ebc4fe8bd6874f268442683a6839b266c36981cc894b12944d0465b8cb60d2a0cdc19b133515462a889a087830f04599404d80220132595c3c116812c8659089a094ef0794595497992f2268a113c227135105ce0b989a69063057c418457d94ee268225ac9a90afa12d22eec5dd133908ee11d8d3e96332c640dc4b6b803a00640e24b698046007c0e2476d807a1db201fc03f01a519ce33989a49327264c4d0409d881602740d24b67934604fc24482f493eb269c2ce89f50d4500de23c803696cb11e446043f987f2351c6a4866b1a2e1b825b1c2371339045e08b89a084330e6c10c4183830609b25b0c2990d152bee33782f095072a0c55949d3913a0bfa404ca630d191fbe4a6859c8d071ef444f86828bff0a7430f42db9346137c4d182db0bfd120624089668a470f44133824b05c22bea11dcd4113b22022112c23b044913fe3c985230fde201c1a1409d8056027208bc2d7071504464e981170222092a0cbc6f1056619e427f4195832e065406946ff81fa1bfa5afc2d7062121d6457887496bb10fc082862a931f266c241898e8477268c338894304752d6e3b589a894df250c3474a0d941a098a11ec47914dd08ce119823d0fdd2d66460899e96af1ef426248ff9b7a36b41e78a03099a353223ec8ff08f92d564d3848508cd275655b868503710fc60be846687df0fbc1f884b113a92ace5e1899b175e1a145594b4f8d1216e25a6c48d09222562358c28f099e077c3584b4b83be133c4af42c3878e0b0c36b48e78de6239a5a4c50b133d2d1e1da8b428b0f161c37a82d505d319ac68b42d385a60ba25a2c9a304ce0b7c2834b43932e00e407f80d496832ccc54e4b39914e1692292c8a70a49262e6a4856484330e8c305406b80fe01ac10c491f8ce2247a031c06300d5251603e8944885b10b41334921934611ec49089a2926f250c3b58936894b0bbc25245ff934604fc2ff45e9934e142c2f4418180fe01941ca404d830201321c6c9a113160e32035c9a100d6262c59c4b3f980a2674610869a967301ac031838c966f0b8c1ca4b358a162872599c34d0e222f2c55b895c896f26a426583d3096d2cc63d987668cb7127432d464f9826193a226c07508992cbe4cc8b3d0faa1912596c3e3134d2cae006841300f21a9a22ec8ab08b907160e28685133523864cd829b11c12b7e56f89a6841b08340fd894e965326a428587a88b772c9c4cb8999167a1f544dc434b869a1c445e58ab70c6616ec4ae8bfd06963042472c48311c9206e4d68114840b081440d442d85d610b24bcc13d086a101a06dc07501b5113609f897888931124226895894a7294c2024a2d80f628b2280c5810e79070628081c096472ac43d34b1b91562c6a590c8810b2e246258fc61309412c7619a833701a12be6193832901a12a96367869e952b121435149898d260992290c8fd0ce21482394c9a912822be235bc9a311fa199c46385208d4b15945528d4689671ca42594099813208522c1c8af0b6e21d2179c9a51b4e159c17945518b0612844c4449f865e0ccc47d425784ae094c133422787c62a520dacdc50c7d066e2a4849f036a24f2033c0671b6905b60b6819b0d3d082e2a882648413082c11386b682d708240b5417382e61a9258dc8890b8a21f20e0c47f03812c663268685156d0a1e28580af050d2c5e47f86a2850f061c1578286962b0f64351473399b61cdc3998cef19e214cc67388070e962644589cc3106c92c463928594821b1b5c583825b02192c3e47483628d7316d435c4497892e269a586ccfd00852c1e36b867b13710f1e4dc83c7160d2c2e32b8cc6960f19ec36b498f931e266a582c7870fad2c064cd829b13012b7e1ec8a08951f15040f881f311510f0e43089350785200e401880494bf055c2e44a238996077c25b48a9934e121c2f4445d8b6a20f20e9c9a503a60f344d441d383a60f344d3899f132e267450f8961111a266c51188a708ba) (ReplayFast.packedGroup 6 0x5c44fb89768db715843ab84b28d73214c037465d92c21ae2324c16f050918e607e8a588c671d5c2b088af0f3918665e186850821170659f8ab88b63267434d8c1f182111f623e83088af3123424889b28aef25040a489a2843b224c2e04097933604e404b821c8a8b245c32c40c196c208ea052c0c1014a25aa299c9a106e21dd21e9c4cb07a612ea25bc72b0e6a29cc67344a7869a18ca0dec5610c3222bc25385610eae1e740de44b38b6a22cc31544a794f218aa252c9a7090611aa229c1f703f6067a227c1df133d10465e58ab6873303ac1a68b3d06c3175459342d186160b42064c30d13610116022844b01920e22181c99716ba035a141c083060509d6075834d04c32cf42ba8b268397072c369899a8407229c3ca883883871e443bd83608337223443440f98eae16d407c418f983e30d208dc8eb11e226d2054c399015102c60858aa080af19dc5224027933e269c02b89a9004e09d40c689a507c6142c0c587a680af267c4d289a9134e142c1f18027133a02c43888349092a2f0c5e589d5054208dc05789970176229c08d8d9300ae1fdc663819b06de104c69582bf096a253c2728415083e36d4354818f0f7a21f44468d17135226944cf89a70a160f8c25a84e5129e0d242498cdb0922123424a89e314022814141418f93522af40058711134a269c4cf850b07c60d2424a8bc3179627546058719133a304460f869b187e2ae41e484930fee331c3a58cdb19ce1cac2488d531b8a369c6f885e908ce2acc23f895d153a333c31c8ce300860834144820317fa27946138659156a1b5c0c7419b934e26944d4899f0a160f8c3d4418f8db229f436f8d371a421d3a08dc99f134a26a401381df133e269c150818f1352142c1f184b50aee046c1a4841f150d015e4cf89a51352269c28583e3004e268c0c7805703e212d44d189a707c611e42a784150691015e4cf89a7004e268c02b818f1352142c56f40579352142c006801500ae19720c7c9a90a16062c0c68275082615da08dc36f13d22d8a013c9a9134a269c4cf850b1b8a369c55e800b1be230fc4d0802702f6061c0c5818d13362ebc5e18685059a2f2c3358ab718161c640588ab3180e096455c83c90386114c15084a5134226a44d3899f004e062c285818d087e331c45384111b26070c55e800b02f6266c342818717862ebc1668bcb156e302c38c80b11566301c12c8c3f15720f241508d530cd634ac0c78d151b8a369c6f880af0a8a265c4468869089e265c55c874b0792266c3428bc3175e0b345e58ab71b4e1b3c2ac85330336152439a895d153a12cc6678db51b6e019c55d88f319b61f843ec86c30af20984324811a889f2c84227895c894b08dc4ce4453934636542b38453087e331a229c44f12b90ad64cc87570569104660889a1135226944d383e3133e009c28582750cd634ac68a8abd001605ec4cd8685030e2f0c5d782cd17962adc605871901622acc6038259187e2ae41e4843f198e1d2c23c830919b6339c39585810e7a354c6e28df112ba2a74667863919c62aec53d8cef19e214cc69b88071a96280c1fe84110aca351c6998d1f14fe1b6445382a1187e267c4ce82371322132c05786d7036e265c32c8815111a2ff4337872310fa254c2cd87450dce1c120e1c9a9133e269c01389a50a1609d425b899f134e009c0bd899b0d0a061c5e18baf059a2f2c55b80b11566301c4d282751352142c6088c1b0972138c4ae899d07c62af460582590542002c38c8d2b031e37c461f81c3015e08da0e1cd9313462ae454e8907079226846a9866b133634546e289a71b4e26944cb888d0c5a20c444e85b1134626844cb862d111a2c946c98d530cd6266c3428bc3175e34546d3866f0c7a1b6c0cd87430e92070c59e83c719a233a431c872b008629ec39e8d3713ce352c50183cf08a636d46db8067094e23cc46c84a513da1d641268a688b630bc424288fd198e12cc1848733199e220466d86071575070e45587570b6a183c2aa862a804f268421f89a9133e077c4d48abd0016269c4d283e3133e142c01384670906266c3428a49092a2f0c5d782cd17962adc60587190876364c4d18cc7134219ac695849319b634546e28df1187e0a0c4cc8b3b116615840758ab3180e09644ae81c31352269c4d283e3133e142c01384670906266c3428a49092a2f0c5d782cd17962adc68a849319b634ac4d0866b198e10ec4d18d930506277c4cb88b11339070e52881c2887f0a8421141c3953a333c1c28ab90e96336c673872b1b4e354c15084b31576070c2998918850730fc4d48abd0016302c38c8385134e267c2858dc51b4e37c40578b251aa60d345598c0704b22ae43a58ce70e56257454e84b3199e36d46db8881161e2aea013c9a7134a29242498495092e26844d4899f0a161ef401382a110d2229c4468997061602bc4ef82bf13320a0c2b082b3087e070c0de85250b621fac1e64a499352267c4d3850b134a0f8c1a4496787d2119a3d0c003132110862d58420893302cc2fc848705ae1e821d8c58d11cd05ce4d38499060e05ca0d2c3b112cd025e04b809b03491fde4498a488347068c3fb4b7b8b6a22ac2814b7984da1fd42d6871e96ef266c2a6869c909319ac4244a059a7e0e6c6a040639342019403f8063015119d64d08081099e045a015c13f005505264cd813f0ce9))) (q (q (ReplayFast.packedGroup 6 0x268403b83888ed31dfc3b448f19b6a23cc6db48eb961a203402148e3869a18645d848558d0a21465768aaa8cb32f0c32c442188422aaa326caeb0c9a20365398ce28057266c146802a900b098c1ed89208b1f163c4d04803853a09f23adc8930eb51fce1e88493060e2d923eccaad11c6114a06dc997051e036a3e9c0bf0ce2268c264817e8fa3135454c47cf93460f44204434d869a2adc42a89ff094d1f3645381d08f332b2c27e840a8acb15945a08d46835f0b344ae83dd175e2cec592829b035d1d4e55b88f501d51d2e55588f508dd1c864c78095130119ce33987208e67138c2be47118e8a2dc237fc4a715551a6e40187f48ce72034402465b914e1fca205cc111555101e2058a11080d01565988264809f015402740eb81d62adc42a89ff15d919664ae8bcb10aa18645d88aec8ca3114c556868517610e6638b83988b8312042588719127217020dec5d503790af64ae82bc8c9b33fc53d464999fe29f2021ccff008518d667e8a7c896f241c25b4633920e33a22fdc74b096d170e3a58ce886cb30cc1b244fd98662a7227ccc1f186d0d161a28c0889e70d14605400b868a002a156c2ad181112c61568c0a89030ab400543f587ea1942237c3f50cb1114e1fa8c06869b0d3432643dd869a1c42075c0eb0c990f5624284970d45070e0e1826487a71ccc4d44141828226821e0c5b716950ec60aa8752853f004c1ea4275969e269a110c3c10cb507ee34b84fc8373175431941af8c92267a098c3dd031604c20d5c3d3135105ce37f899682df058457740cf853e120205ec0bb061a0634016406987d212c201dc54b0fa61f3c2a84031933e02f459d80eb0e220ab44758c11133a07ec4ce80bd167603ac38882ad11d630440dc8293019e267437580bd167603ac38882ad11d6304461f82f915721a6c30c816f035605cc4d3850b035e13e44d083b3010200c43758943123500c64d182db05c6137c01889331346122409f82e3044200ec0348402837306e434d83c9187e2ae20fdcbaf163230fc2fd41ab92e605ca067c0bd167603ac38882ad11d630444ce899902e2331c2b088af03f6269c61f82f915721a6c58c8619175e05bc147803d0906033c4b981ab04ea1f343e8874f092e19cc56b891e835725cc0b78755035609fa067c28f13321d5c45787b114520ec404083b3007a26643c480dd0baa033a1d8c9a111121b320fdc0bd167603ac38882ad11d630444ce81b90d360f2461f8ab8835707ec0d581a6819f18d406743998e3213ca13ac7b1138506be4d3830707d205ec241846b0926269205ec9a7076201241578171198e02f41cc89fb04ea1c4415683e9015e30fc47582f915722674608869b16322ebc14784ef007a1924241830b03f6069c0d784a4876305c4663845304ea1c445e18345187e23ac17c8ab90c32302c49c439982e2331c1cc8851175e11bc13a8b188733114c1cc89a7090605ec05e83e908a602bc23788ad0c321c440758b3d01e21c74515830b08cd0e665d782cd0c3211ba05ec45302e2331c1d889a70b8611bc1cc80af030e0abc428851f175e0a7458c8b7101790e6630c845302e2331c4d382cd0e222ebc0bd839888df11bc61f88f118160be455c89388b87269c1d889430a16143c488899c8b832ae417c44f38b820be21d8c45302e2331c4b4839912d226743758c11187e0a3c22980af0e220ab447582f915721a6c58c8619175e0a142798851040225cc27c89a10f0626921ccc34d164e03ac59e899d0dd60a3c057839907621e6444987d9000225ac4b985c292d7147c13e80e701e207fc4298033132a0c8406e496988a630fc4d3817b12d2061c4cf496993f626746088baf08de0b3447586190bf70be434d8ab888a705c466385fb037203ac59e899b052600f44d3817b0906114c4e4894e8bf730fc5d882cd055a23c460582f9157224e20b8c99f12d205c42378abd161105c6156871101d62cf44578345069a2c9c2ea8b3b015e2f0c1668baf052619244ce81710bf61b6a1d8c34d164e03ac1d88b3c92d323ac61f838492bb03ac3884939933a304433d818e922f03f403e80dc91e3002c60587188d37302c60f869a91d730444ce800b0e361c6433d8bfd1811193e24b84950d7d127624e864e916f288445b83da91b3004c53b419d833a1aca188c11d062107460d181d083c7020426781e302650f861f089748c9f2c1c32748b785c626c2434c015001a2ac4226413582ee04d241ac3a5071120c64d484130f51001e3a180068dd3266c16e84830dd1201e2da88ab10711fb64cf80af1179068e0d187ec8fe71ec43f940f981f226723f8c3e906911fbe4b48ab48fb3099433286608db3269c28587ee897f133c24dcb4907c612fa1dfcab514fe29cc36c4009877e126c004404d809a26823e0c6d70f3b2dac2d58aa08f23269c0c685b88ef70bb44a64775933a1d5c33c82c88bbf0994000894c8b5f26642ef85af10690ad64cc88ab056915be379856e8eb316f400188b68b1722bc2c5446f855a0d141668711178611bc5d7474f8f821f1c3f84735932e02041d9828f12711cce4b085350d191cb65348a4b0c851cae1ba850f0551191e5a98b51020e191c22144fd8cf213f2373c72d13391b7e2ec8b02898b0b7c133404d876619d2018c1dd03b617e41318689006201320b8c575098a27743de89a71342) (ReplayFast.packedGroup 6 0x1e0c4d242f5934a265c4ce80791b8a25844cd80df1aa6336c5fe8b2511c630143428bc3175e129c61f8799198e333c6718d1707ba0ab459f8acb18222aac1b288910e320f245778581134611e44d082e309be36541e8856712f21f3c17a80bf026e02c43de8487138234ac6d3874d04662e145598d1f10522ad417e89cc846709cc49388d90cc2146410182648163268c1e888a7132e26744588961133e266c23c8b250ec60fc43f9872d031a02c459e85610eae167c2da81b904da08cc41642bb8576099220dc6770a5501e64cb8d530aea1ec44538b3d134a37144cb899d1162258468b8b2507ba2ff415688e3167e2f0c5d784a7180a266c3428acb18222aac1b28c3f0f3222444cf871907922bbc2c089a308f2268417184df1b2a336c1e8856705ea04dc20d817d031a02c4243832100f214cc1c48da71a561d3468b8b25132e2e145598d1f105229646a088570585106e4d189a105ea04dc6e282e31b2a345c66d8b25132e10ec1a48a090642125c6d38533103a2e141618a768163268c23c89a107a20bd409b85671b8a345c1ee8bfd055a238c59f8bc3175e129c602899b0d0a2b2c6088aab06ca30fc3cc8891133e1c641e48aef0b0226741718d9519b61d8c460872d1b4e106c0588a591a3e2e140ef8413097d2e2636b80b113222dec59e40b197fa1b5c058849c970f345c4964b859a561d346998a7f15650f0e6088c1b133a28c41e1879891c70f744714b8394060ff41e58abf0eca36f43af872a922b24544d44b819352258450e4b7f9352258431147399352258439c4b7d82062662130c0eb04c20d325b8c4a704c22bb25b2c3dd04c2257255dc70d0e5524b666d8d2b199e2244671874d1576279c68f875d156a1d9417e8a3d05520304496455792c2155a5b1c23913ad156e2ad8b2695c31d84570439191560e424b6c8fb12aa25b25b0c9cb11212d4e057828491eb23d41a64b0f8caa2c3a343c2390d0d2d465a088288e7707f4060873a969f267c4d3850b030e0d7c4d24b0f94f62c3a5a5cd9313112c1e6d389a51a5627744148a0307fa347c6998b06823319a408c843c843334fc10c8d40841708e41054b37858a125c2154b31830e0d7a31ac891105113264d18cdb1a3e348468a8a930992294c1b145858c6a161440648eb961a23ac2c2c6570b092c1e4c488ed1b262afc2b38b06950f247c39549899a56369c6998a7f140629c43b08565150d0e760bc8988872f0e5c1ce89b2965f1c8c3ac4b078eba2c1a2b2cda7134a36f46df8db51b6e22046d584470ac922566ca88949647262c6cc4b1989922cda206c479081923d647a8410950f29f45434b0f923e0dd2584cd33147a2a8a15ec0eb11ea0af244acd991129202e39e882913ce202a583ca7d1b7a2a1e5438374953b1d8454e4a998eca2a62543c63f123d24b6496870c912b36544d18a87112a18fc48f837509161d841e785671b492c0e6cc8a8695df336c39b8b0b0bf52af6281826c912f1e5444b4abb8e9a34cc4f3871b0eba280c3b28a71055236f43af4ab790522ace4f38a0315631d745388a9d8eca36f454cc3750ebf18fc38646f78dee36ea1e5c3cb0ebd2a5e1e58dae879f0f3c3af4a87879e36ba53fcd391a991d3669b874c8e3734dc6a6448189021c6a38bc7170e351c6624087188017002c38c47659bde1d92387cdef0e1d1c366f7870c94fb37c43b24a7b9be21c3a48fcdf10e19018e59189a880b7016c0308062921f247c4d1480190022682330c14f02aa19821d8c15307610a7e007829e876f14141db43e187c2268a203c40713451fce48789a688a71fcc4d343f588a60fd23f8c17d0fe105be0ad816e93bb27744484453869a114a15ec2bd156d29e62c0873e91e328f455a406780ce23c4043843c8aaf16cc41c44d9947a030223bc1bb0d350fae2ab862f0965089611283ea876f11dc26c8297876e0a5a53bca591a3d1b8e5938b2e8843108436b45ab964e0f1a0ffc6e30b5607fa406c635101a1922325cb530c962d424dac06711e226d252ec9a309961abc5a2489199b62b3415c43f387e6224252cccd119c61fba528c4cb12f11abe4d184cb0d5d278658589e09497331c5494a4998521b9c6134a458046008430d4a3d82ae05643034a2982be058430342fd8032006c30d42b995d62c2c326409381260ae20ffca5d038907de0ff81f705f9202e5018df1101528961778b38822b2da408a485193362ebc371885094430efc68f475397961d4a2cac7f50b2928465a086f4940b345c57545958b2a09b24ffcab50c91278e4d083b300ee278a4eecacd13b91936667864c93ef2ab456548058ca60efa3b8ca970de91936319864c86bf269c1f1835e8aff268c1718771100915ce2b98dc50afd278e4d082e309920e2a3d7c3b510fd1da63d7876891c3266c131817711c118464a0861093bf268c12587ce8fb32f0c32c86450fb115962b28d9893bb0d7457549db97fa1e624eac4eb09ca26ca4e4c18d133d26c63578a3c90030204400497592722ff459f45c3999e170a4b5c8b3112d25a60f9894c8c8f129c55586d719b62a4c323837c917f061c45f41cf99a2194a0e6c1cf0399248615988f2923f11ec1ef445189921142212c9a5084a2894214490789ca130c24d409f87d20d244ed89a68133027c04c40738172077403948f3933e14544fd861e8eff)) (q (ReplayFast.packedGroup 6 0x160466d8c051786265c25c83e3133a30446a9836f06e234ac0db894d11622dcc4cd8baf05121a1425387991556224452c82a30e9a347c50183fd1b8a0a446c9898884ef09dc476429f97860a7c5b48646853f336c5e18a93135e191a015c17b051a04fc01589d10a45021e0438025132e267413cc99f11620a7c4b989a716e627043dd87b904f10a7e4d288b1053b267c4d386a102f60c3418588ee810f265c04388b113390a464d384df05c611e41e88a0908da076c09b8419053d021e4cd8025133e265c06f8087134e2d244b989c10f72267413cc97307a614d45318b8084971b6c450860e83af042c32580c0834f280c1fe88ed157e2e0c3b085670eca364c39585650ebd021e012899b134e267c043818b031a05f468b8b2507ba2ff415688e3167e30fc55c8c0517862ebc25386850f3222441cc8aef0b0234ac3a68d531b8a265c4d08cdb133a30444d2896115560a8c6d38a0307fa04346638ccf19c6075c68f8d33034e133c0ef83e3082612fc27584e504f2364c17184790512092c4cd8685175e30fc4cf8cdb17fa2f0c592899715260d9c1b58a4505fa28044f7805b0522191a125c6e113162afc57086f51a7e35044ec885d08860a740ac800304962d0214ecd411a7e215c695868519b62f0c34580c1132222840858ac70b0d09e66958cdb14e204a42b2883f053a34fc6a089d9073e217413c84af088636e45498dab0dc22c8a14ecd2b19b623b46cc8ae11b561bd46dc86e11b6a36dc4408447130e0d8c13c8a928497092c2074291888606e459e428997862c945d784a713361a145fe8aab132e2e240ad82c3167a096e2ea875707d5069e6958cdb187e333c67181d71a3e34cc3a68a0307fa369c4cf82bb1b2600d45c181a711da34fc6a089d9073e217413c8aa883af296455a8a3d17110436453876911261ec42d18124810f345c59283dd17fa0ab44718b3f187e2ae46028bc3175e129c4cd86850f3222441cc8aef0b0234ac3a688a71aa600946e289a7132e267c4d08cdb133a30444d2896115560a8c50183fd1b4e021c0ef83e3129e0d2414e82890522125c246849106fa075c4cd8685175e2f0c59289970dae2e240868a4902b62cf42ea83e083af296468f8d3311da2afc57087610dea0e8c3708d9308761ef44e0881d1252075c66d8a4904b60e6c4f28a4a83af100c59e85d503721d5c2cf83eb04d9021e0128997133626746d38b251786336c61f8baf0d0a2ff44718c05094e1e6468b83dd055a2cfc55c889112c2304455582a307322bbc2c08d2b0e9a354c50183fd134a37144d3899f13420aec6c9803508f20f445c187f308da1ef4186830b091a12444e0885312de25c44a7829d05120a441be88ed1a66347c52c86d703ae309c614866304a223e439880868807266c3428baf17862c944cb819f0c8e18f4663866f0d9623f45bb43e18c1e1b6a1d1c025132e369c4b089a51a5637143428d1719b62f0c59288ed0aca3664570883f1b561bd46dc86e11b6a36dc440843d088a0d9c1cd8cc704f22a4a1cdc0df0ed201e432d437d9a7e35041cd83a30af10a8e6958d17134220a438d8d3f1a8234cc1cf82a28577369c6958c3f133e2ac45388db51b6e04a422287650e561c3431f85651a660a8e68f8a5904f31b5c34a8b8883af266c3428baf17862c944cb86d717120434614815b0a922cf429385d503ae1b6a13bca59155d09a64ea84be834f1d343708a0307fa262c5c18abf1b6a36dc4408ae1088e28420cfccdb13c20df2094cda70ec1049606f88fe816316cc41d40a382be055c4ce89610b5a20dc52d853680f30f5c15d40358ace2692012c02513420bd44d34025934e268c4d084df004a1e0c4d24025933e009468b8b2507ba2ff415688e3187e0e6459f8ab915de16046028bc3132e266c5d78685094e1e646a9850f169227043d88cc7139a2692012c9a11346137c0128783134900960128035132e267449486f30de216dc4e040359a2e2c941ee8bfd055a238c59f8c3f157230145e18baf094e266c34287991122268c1cc8aef0b02365466d899d18222aac4d2856700f2354c6638dc5199e369c6718b851a3e2ad43f782fd147a2a8436b4025804a26844d389a9133e077c4d184df07b2142c507836f06e22534171847907c22822012c9a7016200d44cf827704d209e44d189a105c6137c4cb85050a1211e40cf8baf027e1b145b3860905b6100c1ed8129004a02ec0d389990146049429e89b3075615fa0cfc0350162267c4d08acb033d02c64d389a5134626841e88777026e137c3c18997006a267c6a9899d016222c405c8486833f268c26f899b08f604fc16d817b051a1b14015819f004a0f6c5328853080a19f44e882a2806b268401a89a705eb268c4d483d905c611e41f0899f0a162ca44188371031a2b7a01ac9a71342268c17a899b16ce267c4cd847909be00d436283da85eb268c4d084df05ea2ebc3c189a485eb345c59283dd17fa0ab44718c3f07322cfc55c8aef0b02265c17a899f0d0a30145e184a70f3229da565c99f1a2e2c941ee8bfd055a238c59f8c3f157230143428bc3094e1e644cb839915de160453bcd530a1e2d244e087b1198e26944e6cdc5134636542b38da7170d0bd617a89a6905b23b44c589d915521b82299c74d1a2e2e145598d1f10522ad417e80c085eb26844d184df05ea) (ReplayFast.packedGroup 6 0x371422987bd0f761ee444f83d10a6a230414a84d1092a365405c8a530952238c0bc8433096217044ba852f00522ae43ba8aef167a16043ec89cb125914ce4d4899d12c2265c4d182950de21bcc297c5b71381148e396805704d913664d489610dd60a5215ec2bd11c513364cd867108e22c5c34988b889930c1c47244c5860e120c0bd86a10b7e246a232c257004908ce44682331351095e4cf89a7030e119412b44c1934e12540c383d10691122e449852c88f726a44a1876b09d90a564d4847b0d19060e4d4896106aa20245c040c1818220a209fc1d90cf2060a04bcd171a5604fc6da8db7110219a44748295012d11ee53186228177291405d440f8cca174a161cb3d13322dac16140978c0e2d0455a8d1f105234cc50183fd012d0ba647682e9081d11be4ce85ad0e4a1772223c4c109ca126a222c403140510fe388899a8833265c2c6852e806b00d46c9440f8dda27f2201c4cd14fd0fd6695874c87cf1b9c397439f97fa2ebc608846f133a266c3e089b8829b0dc436c40b9934a02e40a689971346269c1e8849508f217544cf89a7030e23042368355061d095e4cf89e9117902ee17e825713c902e64cf814d1346265c4d38479073e02e44e087bd07cd02e64cc814d134e265c4cf89a306aa22f42eb80b901760f6c341819a873f26640a689a7134611e44cf899713420e7c1aa89c10f7a0f9e4d2849507a223021cfc9a7133e22f405c839e87c322cc44b439f933e061c4d188bd01760f6c1cf40a3933a25840518abc87a719744ce43b192c2117213cc27913390dee4d1847913bd07fe5fe8baf069a30144cd83f506f628c449a8bfd0f3228c443081fe86df0bf426c413f827e23c429943559066267a17ac99f0a1622f2148c479060e0b7c1aa8342829b267c4d1802508a626920a5c14d0296176c32f413f901a03363a68ab3170a2124414409d93460f644cd890f14d6033423d813f0996077c0bd828d01390a2608586d684f31bc43ba410b978609e2043c9a309be1e0a012c10b1352267c012850b134d00964cb802511622672012c0250cd60bd459283dd17fa0ab44718c3f07322cfc55c8aef021626a44cf81df19b630145e189a716e6266c5d78685094e1e6456688eb133a26941f18dc5114e34ac0b78d53010e354c012866b19b62c941ee8bfd055a238c59f8c3f157230145e1810b1352269c5b98baf094e266c3428799159a0e6457788eb1a561cf46e282f5133a26941f18997133e077c51e83b1198e333c6718ab50b0a20a450183fd160e345457487a918220a241b783711526253469082911695021e4c88da707a62ba43d48c11102a0dbc1b882891102253452c82910b0a021a1e9cd2b0e7a336c5fe8d15160e296436b840a8763055c0ac87b109ce226a1d1c59704d90bd608589a91346132c6ca8b2507ba2ff415688e3187e0e6459f8ab915de267c0ef802519b630145e189970cd626744588d53134e0bd41ec8b731a2a34ac0db899b175e160434284a70e7a1e644f388911052280c6e2889511da34cc68f8a59051230421b2c8ed0aca36645878dab0e761bdc17e877085e724d425742b999b62ae44e282b915d628c45248362853f102c1b2427993362ebc34286fe84ef1e541d8417f94b2347a085c997004a042c13c899c8277062c1f3410b934e26940128997111a267c13b810b053e1754457845510f9042e4ce827713322dcc59e89a308f6159c1e88025132e22346ca8b2507ba2ff415688e3187e0e6459f8ab915de05fc68a8581133e30145e1816f125e229c4b086d51aa6371414e850f124614b428d85db198e1ee429a84691b4e04ec496810b0c8a1e6213bc025133609dc4ce8997111a1754302856f0eae17540b7896b07d609b43ca87eb114109de4d18dc5167a26640bf8d15164a0f745fe82ad11c62cfc61f8ab9180a266c3428bc3175e129c3cc88910ace00946ca839915de16044cf8cdb1a5619ac3a6882906fe354c50183cf134611e42b383d11b2a2ff46d38a711b7a18fc245872b0e1a1a0435782f30216366424e82768217268c23c8107021613144ef417f82fe269a1cfc777026e2822161c10b09390a7e28788af10f508ce1a086df129505fe4cb817f116226720bfc9a5004a265c0bf8279133905fe4ce89a305860f8c23c82e30ace265c5b9899b01be00944468b49187e267c50f829f12c2133c0bf80bf13462d2421f852d124e24a411986610bbe0a4214fccc71b4e34ac012866b19b62c941ee8bfd055a238c59f8ab9180a266c3428bc3175e129c3cc8acd07322bbc475873d1b2a354c4f3875d132e37144b089a318220a2452c85851052280c5388dbd107e0bcc6cc88ed1a6634842648a490cee0a7c59e86290eae2bc21cdc36f06e22532161c025132e0b0c13c899c858726746ca8d531a5600943358cdb164a0f745fe82ad11c62cfc61f8ab9180a268c26f878313361a145e18baf094e1e64566839915de23ac39e89e70ace37144cf89611b4e1d743b2872b0e1a18fc6de8a71140620a42c28a590512304213cca1f04f2266c1eb82bb824a16dc540409791da025c55f8d93006a2a72151cd9b152d025e6cc8a970252159454c402b82f60a3426f847b012e00aa012c025134d021e6c9880a804b269459289a11a2e0094043899f1352142c0ef84cf07ba2ff415688e3187e0e6459f8ab915de))))) (q (q (q (ReplayFast.packedGroup 6 0x74220ccaa316162882207cd171545001e00388b1132d0fd64cd889d15f609b21f5c7f504da19dc38f43c194060ff43ae82bb07821caa19cc2fb06722a1a1e1c91f10da06d2021cd2b00850a7e4fb829e878329c417d891e80832ff402081fe868f27d426689a28443088424e8cd1068d0efe1ee88f511c50eae32c895d0ea50e8e6df870e836b36fc0da43919b7e195219fcdbd0e1d0ce66de8a7a85f736f40da42c39b3636aa15eccd10c650aee6e28a7c852337143b2427b9b8a1c0a12ccb0d0e99010e021874c848b16043a6422f961a1cf2107c0430e790836586873e83f7010c39f41f3955a09620f8c3bf0c9107461df8d2083532ad4690403f807e265a0d3c6dd033d010602083c283470a442f341798a1606a209dc13b134d05361c8899882371d2c2a24041857a1942017c3c915dd00a655c839915dd001e4ce814d134a001c08d8007134e0c1c4d28029133e05340d4899b07c6124c020802f12c20c144cb85b90db209d413985190049046e38089a2804b080c0924007829a01040178029134a265c4d383e3034e00944cf820d01be25844538179000e268c23c854f086e015c08d8371023a25341a4843b1412125c3de828b0a62074208dc02f005226944d383e3000e268c23c854f05c6267c0a6811b03e607c42438adf162a272420b8a0c8237069c1068025000e268c4d2802f0052269c1f184790a9e10dc02b899702f2229c020896101be1f4c3a286eb133e05342708415069223040bd817d0f7a27042e98927122616540fd822f0781001e014802f134e265c0d3802502f2229c0208961041a037c3e987450dd6267c4d283e3029a250c1eb80cd126e1dac0928b11078216dc4b78971038600043ca82e5113a154c0ef829d041e2ce41b88245129a0d2424b81a303a21a6c02b87050236235c3a880070be61a72107c9a7088e00041f184cf097e080c275851904ea0d244a7848d041e28041d5838a84eb062c4a689e911b108364d2899b029a0a720d3c029134e05344d2835f030e267a0a6c0291692269a020c99d005200bc4d389a507c6265c16182fb0576267c013814d0e8a1f4c106800d001e0c340c68275115215745aa8527008215244ca856303be037c25a827b0bc60acc0bc852b0cf219dc0d3420d805e0b0c4cf814d134a00a44d382bb041a0ce20d3c5b7034d08364cf83e303be12f4418841f031608343544339934a00a401789a70576267c1f18349031620c20a6c9a50052269c1f1802516520c14183849302990bee4d2899b053a00a44d3850b133d0b0e4d289a7092a00a41f182bb0692061c4cf42bb8a16267a0d3c8a7103a26743e6826d0f2a2a4423740c18182280a05ccdb7095e232c42d402f987e2c941ee82c311c612c438c8bc30576269401489a707c637144ce8d151342265c5b9899b175e1a142538aad04b22ae41e48d53111a02e44d3802916e6266c161899701be267c0ef82bb134a0f8c4ce89a1019a009c017899b134e265c249830708fa11c40d389a113361d0c51787490bfe0624159825714d2055c0b38903120a15b43f441a78f0a184c12b402f805e009205cc9a31b2a02e438084cb08f21d1457785811a5605bc33581a7125e075c173826d080a02fc106817d0ba5069e4d285671b4e2d84405402f92a6265c4d0888d1336166c3a28671034e2a443828723005e152449d84190fd50b0e4d382bb134a00a41af8187133d0aee4d380290a16267a070c0bf01c1095e4d0888d02de06e61d189a083530f8c26441a79342254c4de417788f2121c45f4167908a229444c86aa820f1d144468106821b2f545eb81c70c39025e4d3848302ee1fca014c9a500520d5404b810d02ce269c012899f030e12541a483e508c9059e4ce8997034e266c3a289a9114e06e42cd888d02ce251c4d38029021a0d544b086eb0e72075c0bc83e90aca06a44cb899b0e8a1ddc05f820d102a05f42e941a991b6128c11681a9159e08ce3f5840e82cf265c2ed81668373267468b8b2507ba069c5d7834d0962266c4d289a900520d544cb809713421a144cf81b9134613045e184a7155a096438c8c3f15720f245778581134e0f4423c833f0ace36546e28d531b4e272c44883f51566137c3e78a53086e34ac02b8b5083af1bac39183388373037c2b241a7821a00a41aa829d134904364cb88b11339041e4d0859b05f6184c2514097933a267c4d2809708a6268a04bc9a900520d544cf89a5134e0c1c350899b012e265c066c3d7143e0aea04bc99f134a025c22989a2812f26944cf89a900520d542bc89a7060e124c35082331a56345c61f8b2507ba2ebc1a684b112c2095c5e184a713361a14556825915721c641e489db096e16045fe84531b2637146a98da7132e04346638ccf0c9a18cc1fa81b9167a025c16189b9020e075c3348ab6812f0fd46958d17100a194c68f80cd012e100c699888100362d040d341b98baa1d5c2b081b907d62dec403826d0fca106a119c99b1352269c4b08355132e19c429e856507d208ca12bc9a7060e267c30a83e504ad15e645889968acb26a44b086eb02f211ea29ec9a90dd629ba119c7f1152a1a4a014c029133a265c29b8233017114de4d489470dd62dfa299c7b9150100ae015899a8053268429982e3134a159c4d4899d12c2354c68b8c3f133e369c59283dd132e122c4e08cc7134e) (q (ReplayFast.packedGroup 6 0xc7656189a90a1608d4147827c846b077c4d440f58ac615845be80f4841b26a40138458810b1ec404240f9933626843c787eb13261944250899b0cda293a042c085134226a44d283e3004e0e6a042c9a9063a267433d8c11041a268c3c389531b2622244d4850b187e027c5e186850ce223f44d285cd165a16ac24981790fe22ebc21f8651059a2c9c30c84cd094e25d42e08a9b157228c425b850f0612009c19a83371156179c2da823504da0a3c07c80848a1f027c4d289a902f230fc4cc863f057a26a41ae8da70a16354c33585e7123234ac11783c110522bac2878d148b5708344d186711352254c3c388fd0b9a2674444850b013e16ac3ab8561115e179c28686770bbe14ac24b87f08b57195c66d820d134626a44d28b2d1b4e027c4ce867b1822364c2858c3f1aa62f0c4cc8b3d015e257432c84c9089e17044ba873715722b3433585e708b218fc55385ab03be26a22d5cd2b02de15b444085f2863b266c0bd84830a160c741f189a4863b0c74233450d91fa143222cc50b151d083610689a90a161c044d2420d987e027c2d58889138626a41ec8653073626742da866b19b62f0c57a8b27099a238c4ba8ab90cf6266c3428c11175e129c54d8a31159a26942b38da70cae0f742e087370eae26a42858d531a2a22441068d2b10520f046ca89530f1a077c0d586fd0df21162286c50d09ce19522d5c889138626a41ec839b013e26a444489c30ca6266c3428c3f17862cf4264865912ea2ae466d865712ba170439b8c110a16267433d844f13321f546a98d15112234ac3358245105226946d38a030ace0f041fe875d1b2a0aec2d5837502fe247c6998adb05f519562a58b048ca70f642858a3f0a81172668a89a110521c6c58485c88ca3266c2a586cf102617fa325caed0815192615089ab1331030668b80c08bff17fc4cd461d881e2a4c50181d114e234cc17d82e90c39191e45586868c7f266c3428999167a1f542d5463d914e1ec4444887e873726a4285828f1652077c1cd4633934636542b382848c3b21b413d861c8c531eac14789208c3b36e42b982a88c1318244d344b99352133c0ef84b88c2b0d540f08540856b26744cc82b504f208e22cbc99d0cee1eac2cb875714a9113e61f844e8b5730444ce8bc3175e10fc2d5461382c205740ac875707d511160e784a50086111207cc99d0cee03e40ef8ae88c13124c5b744f1920613c2302c96116f517fe2a58aa48be709b444e854b0be602bc15089990eae05322f9c8fd0ce2150445d869f02fa200a11ac953046a19fa227ca31089e150423545e792a622243c387c28bbf1d5c4504445888a0a122bac8e30aea19622d1c5fb0b45143e28789a88adb083c4ff856c86af09ec699872b11da0d5a2cbc723051e1a42144cb2705110e6e1cd827c8aeb2c9c3ad8b3c8a1f203c0ef818d03161e9a260cbc313362ebc3428b71155511ae32c8bc313362ebc3428aed1535027e04f899c876b20a4145ca03050b269c4f3833e814b34cc145409f969e269c0c3809f0149044616782ca814b02944d089a5134e268c23c828f030e1254260812b0a22143c28485050f7a0c3418584870402214c03a828513322bd436682cb076a0444069831b0f9d0a2e4d3871b0b2d080605782a110ea26620f5c0af05421b944cc40a5934e061c5a7899d013e02941d98b4f1352267437589a7134a12542358999030e268c1e882e308f2130428880c90a1e1ef418583b107c225842da8b81122a14dc5b184d1081a0a2c0f58a5304c61aec597877e814b26742358b4f13521bac4d2899912c222ac2da85750306177c17e87bd118a231c11c887d13760acc4d38187118602040ed820104fe02942fc4575934a268c4d383d1076e11ac4cc8495030e15d409582e308f2130428884090a12121c19181110166036a288c511134d177e4d486eb05fa060c1f487a2822b2cec5d78aed10a2045208dc1cf03e1045659d89991556045408d45d79b4a175a2edcaf5164d0876567821d0cbd0bf64d489610a7903064d389c513ba221412285d713ce0bf451e80c1067d11ae4d38049169e269424a80af055e061c4ce809f13460f4423c846b061613ba04fc9a90dd625840c1809f0a7910d621a843700ae2d022c1c2390b05162e11c858a8b2f2b942cb45d78086279c5518445067d168e280864d0ad90d96345836487970f6421d433987960ce21e1c2bb07861caa2cfc99f051a05ec4a7459786fe0cfe53883cf067d165666d8acd097916364468340897f2a8c210ca45145212fc21043a3897e1b5a19fc2fb067e2aea1c8c2c30ec20e8c1c882a88b0f34540bf8d3314fe280c0c2849d0b0b2afc3b0829106ea1c342c0c2fb036a00d4436449d9a2a05fc699849c87231c341c8857f9b7200d437b457994621e74205456d90520f022b2ca030a6329c417d435790da0d5a005c34500151386279800a899b0efc27944c9875613ca205c9f7081613f225fca4505fa27ba207c829080619ac20743f98352100c69983f8893b345424e44bd99b6083c1178b0b110912d666d8aa7083d0e0e1c18d16894b073c51041fb8cd607ea24ec4a502ba1272258ca9f02ff336c0bf44a59a2a26844768a5f093b336c4164465860e12921abcdb90ae508964cd89a30d4611c458b8224800f001c4ce435386ae0d4a20fc9ff161607c220dc1a91616) (ReplayFast.packedGroup 6 0x159c0d04059933a0a3c04286eb0cf6269c02c846101f200ec4d182e31b2a00c461f809f010e266c3428bc3175e0b3420884f3167a2bb40f98ab915de26643ea8a150f7a336c1d98d53182211ac5188acd0a6e25844e084d11a2e2c9c0b98b4314a622441e3861b0436141c55385d6834310d42ca8891076901c6185894d00ee062c18683b312d2104c58c8a17133a278c4268519114e27e202cc0f900760214544899d0342268c17189a7142a02144b0806909a2188c202805900e228220d0c28f04f903e64d389990a16203a043c08701f2269c5a4835509b22672043c03b010e269207cc9a702f6120c01e8293013e03e405780b3054202d44cc8561115e269422a8a1b0692125c432879f046226744cc875706e619dc29581a10d8103e64d3817b134a1a84186830b1455013e24b872c807703e44d3899b090605ec3b680f9010a26844cd803b06aa26944d386a106160b9c1618483007a252414985f9009d0b9e07c83cd134100ee16180f9133600ec04289a105ce269c0bd84830a160eec1f784670f7a0802173c2e7010a268446388c50b061bbc3d242e78c4213ec2c185b715010b0e07c899b13460a4c4d3817b029108ce68a8aeb0466268215acd1513421bb453f8a03030a289c2c2427b830a1612119c1fb15460a143358826845b0fa418489a48423047416c82d083af2a0415a4107851e269c23c84970ec60d24186830b129a23dc03a80e7059503e6042809f0076267445789a10b221bac07c83e10fd503e62ef82790b6a258423785b7105e0f84105403b810a268401d80f91336084207cc22d013e1a144d0866b134e00ec183835d17862cf42648999015e1f5404289471a2a30fc0188d53133a304449c867b0dd6258455c8b3503ae02144ce8961013e1bac23789a1128e269c59a8c3f17862cf42648939157219ec608822d0d0a19ac01d830706ba266405787d51a2a00c46a983bb089e2ebc25b89a51b4e114c2dc88211b2605f42428107164e0f1c15e8aeb14f2279c6958829140629c43b0828f01f2290466384af094a0bec1ab41d78a7a075c4d28da707d22ebc2358453092611c458b8a311b26041c25b8b27078e0af45758a79051e03e45208cc7094a28e405c828a845b00ec4d18453134908464ce81d7928e269c37584c5134903e621f82830a422c741f483088077266405780851342269c4d2803b13360a4c01e848308b2252402789a70076266c0bd82930292268a027c99b02f6120c4a3899d0dd614dc17e8b810eaa231c462896715ae1154038848703a6096c18c804e81c31bd40da403b813e1a144d0866b134a336c5e18b3d0992266405787d5010a251c68a89a7187e00c46a9899d182224e433d86eb12c22ae42378b3515de0a745d7846b1462224453c803b134219ac0428031187e027c5e18b3d099224e455c8aef1a2a267433d8c1113321bac4a389a712c22cd44d2829d08d628c44488a79175e11bc3428cdb015e1f546a9880f03be05f4314860701c203345938da7078e05fc51c8a0307fa0b0c6638a930dda23b40da86f51a561b8201dc73903ae2c9c52083c7088605fc13d8a39118a084450183fd1b4e161414288ed1b261bb446988d1119a2a4c02b8cc7007603e20ebc9a1128e236c3a280df111a166c50f81d7045a128c1198264858719c44d088fd11121e1c2ff855081c30f8c4d08961114e268c23c84cb102a000c52e8a410e8a223417380e10ba509ee4d0866b1a2a05fc51c8a031b4e18ca0dac9a705460b0c3b081b504f61cac2bf857288b3269c28583ba817319a45a380b88777269c0bd83ef08b1012e025871c866b266c5d78854810b02144d3431d914e205212dcacf033508460578669095e1664425828f15922d0a106c8e30cb22c9c59e888d042106fe3c981be810b26a404283e3134902160428027073502164d4850b010a08342e3899a841b08344ce4107820e2682121c91f046b06d46d3886c8427228440a420d813e2684042820d13460c1c4d4850b134a124c238847d0ce2171c561821303be26a2109c28f09ea0acc109872d0362241448187e50e821d1c51242139142229c4d08815094225942d282430fce1b42106c0851352142c38089a4810b2674042899b13522b0c22c4085933a027c561867b0d0a34ac66d89a10cd634540428cc702e226a42858c3f1aa62f0c1068baf059a186418e817d066a268c6c98da7046a084c4828903051e13d415988a1048628f439b850113ce0eec55c89c515d620a45018a710ec20aec1ba891f036a21b44768d331546221412d8c108427027c4d08335134626a411a831d02fa05bc56188a70a161cb414784f505661b1c40a85cf04da095c0db82130596041431d899884b730fc5188bc31536113c2538b3d04b62c9a1ddc4f31271090e4d089530ce205bc45388150b9e09b4250825712b606dc2cc821309460eec441888b048600fc5454335813e0c740be8bc3041a2ebc166861909e62b0c33d86851a56229c66d89a10cd634540428cc702e226a42858c3f1aa611e419a89a51b4e159c26687630f7a132c27a8c11127206dc1598ab911422bbc4e288150a0228f4575882914060ff43ae82bb06ea247c17d8abf11da34cc55188851462113c54d8b3d0bb6129a266c09f1352142c4d08ac3063a05f419a88a70e5a132c27a81b70566299a19ac1df1351))) (q (q (ReplayFast.packedGroup 6 0x1234351403b83920cf2018cc11078d00960428087133600ec4d380310fa6142c0128307076626942298493104216e418283e30f22268c09d848508fe11d40be894d057e250c20985f900ee0bdc2238519133a1bac1eb896108de015c033877d0e8a0e74462822480cf040c08080e312b2275400440578dd6258423789990eae22ac0b6853a80630094043803b187e267404480c1013e2f0c5d782cd13361a1420884f312722ae460880af0faa02144d2845313460f5c33d86711b26269c2498da7076600c46a982fd07d2231411687f108fa015c4d284531346266c23e80850dd6258423786710eae16d445583d30a761bec0d84057967a11ac51884b7073a2c9c1e382bd00ae331c19b828f0b95015e05787d506ba266c3428baf07662c9c03383c700ae01f2033c0af00cd03060128085133a1bac4d284530306268a044c085004a269422989a3010e26743758943011202143758182811302241f4896109d902264cc8757010a114c4d1899b07ae1bac33889a709260c1c23e84710b6a0bf44b088ab0c2605b446282390a5101f60e7804280cf0a3c5a140439a5627fc20780430515015e4cd866903fa01f4367869f051e00fa012c02515862672012c0250076269c0428067134611e402b89fb031a062c0448a4d07b2104c2a789a507b2105c20a821108a102264d2809f010e266c4d38067134611e4012805713f61d8c0be899d0e5a02144b086eb0cf600ec1718bc3175e0b34342841109e630fc0448b3d15da07cc55c8c1108de11ac5188d2b010a00c457789a30ace365466d8d531b4e030404f89a7134611e41718523086e1f3a060c16102de196c06040a9969a035a044c08512c21bac04f817d114e0ecc2b085b50eae271c27f8b7507d608e436d81d908b9015e03389a3004a269c02b850b0795015e4d2809f010e266c01280671346267404289610dd619ec4d3847900760b8c6ca8cdb17862ebc1668685082213cc61f80311aa61fcc1e8851106aa2e0424b84d1081a294c21b805706c61cdc05489a305c61bac4b084d114a614dc1d985610112183403e83890eb21172054cb3d15da07cc55c8d2b01b228c454d8c108113229c3a7852c80cf009404f8087133600ec1d989a7010a19c414780670a1602240be899d0dd625841eb846f01f2227404081df09ea18a4159826d0ab2123c34f82f1007d02264d380670a160a3c0ef827c80cf0a3c0428943004a021c4cd803b0766269c04f899d0dd625841eb8b8105fa019c0be80890e8a11bc040803f01f20682044c06702fa2674042808713360bf446284d912e225bc4a186eb170225841478671004a00ec1d989a708de020405486eb12c211bc1f4899b0ce21bf404485dd0a4e24f42d983d5113a06fc3b540a98e0a05cc054803e82e71c9c4cd867102e503e64b088a70f2603e42ab85b683430fa44cd8671113a1a7c1ea88c90a4505ce293893d1192233c3678569113a1a6c3c9884f0a25019e04f899d010a021c4cd83d705fa231403887d507d213644b8896f1b4e250c3758b81134a258433d828f004a336c5e18baf059a1a1420884f300760ecc4d38c3f0062354c2d88b330b2e1fcc28f8755087616745aa855d15723044237865b08fe0a941588d9315de181c663837d138a05cc3a28741164e019c2538a9b146222144ff8043050a280c51c81a915260f1c59e86fb07a505ce4cd86710a4e02240fb80a98a3a0492044c0830bfa00fa038cae71331016630085ed10f900964d3830b061a214c453899d010a25844d3803b004a268c1db82e30dd601c44cc805906aa0c2c50a87bd07660a3c13e88f308de118c4a682b3054a0ac403b857b01f209b43bb840909be26940018207085e0aac43989b1011202a206cc9a50ace369c4d38947081a345c0d04025934e0c2c1868853133a02144b0809f0dd619ec0188c3f010e266c3428bc3175e0b3420884f300e22cf457681f315722bbc4cc87d500b20d544d3830b19b600ec1d98d53182211bc314846b0c0e28c4566828f04fa23cc4a6827300ee34ac6d380d90a32038c01280d681b30bdc23d80df164e205c1e38cc7154e107c549804308360fe469980d881f31e4c1c340d985d209ea038c085134e0c2c3de8087133600ec1d9809f00e205f44a6827300ee26744b085df0eae1bac30280d90cf20bfc3678b7881b31d5c457856107c216d4132823910822d7406c40c1998e0302038c09f133a1d5c2b08087133601641aa89a700e2268c4d283d10692125c29586790f7a22bc432879f0462021437589610b6a14942d483eb047206ec2594071810e266c4ce89a5010a0f5c3ab86eb115e158402c897112de0d544d38a150f7a25842da861307a616a403888af12e225bc4628ad70472219423b84b280e30bf41f1834910ca189c339405980b226743de80850dd61d5c164867907c22d8a02cc05900e203e426c899c80e3267403884d900b103e601d89a706162534139809f02fa02143de8087133625a417b899d084e1464453851b0dd618a423789370a0620ec2ee826d048e09043968a57120a13c2038c999134e142c4074059810a30fc0438999134e00ec4d1805908c601c44ce8d9513460214018809f13361a145e18baf059a10442798b3d15da07cc55c8aef13321f543de89a71aa61bac29b89611382345c3118b27081a26946d38b2b1a56) (ReplayFast.packedGroup 6 0x26940bc89a912c22672062c1df066a26a2035c76b0c6d01864d08007076626840038081004a1a144cd828d021a268403580cf018a001c040868513362da45ea8335134e05ec0638483007a087c5808499032a044c003803d09060204012828d00c218e419d89990baa0c3a089c33d0f7a2702086c9a314ea03b40ee81c9134d031e4d0806b019e1a144cd8007018a0a344ce8961052a1bcc37880c7007a17144d080070102229c12340c7815e1922030c377014e04cc0308242818b001c01289a50d0a266c5ea81df03c61ac41b88863082606640c889a3018e03144d340cf80d6001c01289a1134a1a144cd8bd51352077c0f186b106e2218c20981990322268c06389a7018b142c1f1831280d726944d0810d1342001c0408025134a1a144cd828d038e2f5c5ea81cb00d6077c26789a7019e09a41d680c4821b26a425c850b134d0316400838f019601940e2406b86820cd44d0800701021a144cd828d133a258414a86f30de201ac27184dd09ae24441f488c50ed6269c0bd83b3018a0084086868513362da45b58647029626640578944821b00f410f8499058e03742848113021901ae1a0833505a2268400386851336009403542d1838a269c342899b17aa0a3400380251342020410b819110ce26740e38bd70396210c067838d0b7a0e5c1d88356818b1a144cd81c717ae2f540e58b6b038a268404080c5133605ec146803d0dd2087c1c982d1072e14244bf43578a122b8a19ac1e1066a0a521a0c9a1000e0204012868513360a344d18a7501da07740e489a68123024440043398b5a258441d433592c2267217ec1e10306267217dc8890f6221fa17bc47916890b4e4b082d285e702cc02c42e7851e2d4a169c5350c450ade4cc82c3104610e432082ca84af268c2658003036229744c689d10a92066c05f85f10d5908a60be827c837f2284114831c834f22ac2aa85b50c5506061aa8181133e005c00a88a88303004400a8a1b13490496006801515f90386150827c80b3001c0638d1513420bdc0128bfd134e0adc1438bc3068a0a3c0ef80af0a16336c6a98c3f0a8209f427a8baf031606340be82b305620a944ce8c11059a17dc4508619167e00a43ee8ab900b200940ef89a70a160a3c15b80af04fa253408e828705ee05f427a82b3134a241c4ce8961018e268461f8bfd17860d142a08baf059a186459f8ab918221f7401488a1031a17dc15282b10316345434287d519b6354c24382d300ae1e2c0708961023a26844a0800105ca0604446858f024906060e0828703be02bc285890700ae256418e88fb0662013a070c2d10f2e34ac0b7896b0cd6033418e850115ee369c59e85bb164e013c5188221034e0af425a817f08f2172437686e11b26280c1bf82e701c101660e084870302142c05781df050e267427a82b3051e09f40be88a1134222243c387b1114e016442584a10ab2143202cc8a7134222243d8828f0f6e1acc271808300b206dc58e804f0639060666389c5134a089c695816f13ca19ac2808aeb1052280c1fe8da70302055c4308257063a28c459381ab110a042c6c98aa30dae29c4699812906c9060666d89c515d620a450183fd04da013c23c8d93037e0f041798a30818f269c15b8025051e077c057850b099e02043d9827d031606344a684130bee0ecc24382d70ef206041ca80c70c050bde4d382b716e6266a173c66b11d906d66d381b4856f2674003828f03be0adc4cc89a70a161d5c2d78237054217842a0827d133625341eb87b4810b26742da808485930a8414042b7856e269c4d2850b16610ade15b8d151342269c0ef850b1b4e2cec32c8bc30992001c0128bfd167e30fc55c802918221f744cc899d0eae0a3c2b08cdb1aa622c4561866b164e09f42a0810b02fa266c27e88a3159a2244695816f097a20a45798a03073e0ff42588034856f269c003899d134a0f8c561839a8127229c43f4091871e21e4032893e80bb028402e809101260ada161c5b513390b0615984f4857f0acc27a42ab9486228418e404f87e2013a0d5c5e312c206ac4d241ed83da1682154ca511345046e08d8444853f2cfc014429b93522504505421f9336120c3b64095812a087a149c3e90a7e0d22047ca1b0c110236047808d0429026e04a809a851703ac5e186850c9509ee0578638848f26fc3d780d2848717e406e409b81360852067c505019d09061aa87ec8463292440d410f9492218455084e70a961b3c08740ed83b603b2116c8fd0ffe1952112c773090d081e106865911c621c459e887b164d07de5fe895d055a196459f8bc313362ebc3428aed053d07ce24087190cf62ff4156407b80f603f406b41d9856623ca0e4c9a313360b6c47041b9899621a20afcb490a8105760ae815f037106fe6c98cdb112220a45018885154634cc4768b0302520aec12180d88377266c14d803d0f3506c6012899e82e72a9c0b941a193ba29cc575417386ba27fa0b0c35d045d04fe5e1833480db01b420940d986ea0d5415440c1911e0d0204fc2a505810226553835d1545021e51189a8806330fc3ea8030810b20dc29d4035934e2afc01a404f809e2302038c99900e21e54403407d933208dc03e83e10d2e08e203ec96113322db411b83e10eae0ec42ef8b7b027e08e203bc9a3118a1c5201ac0770ec200d41e140778672269a02bc9a708ea)) (q (ReplayFast.packedGroup 6 0x21ac51d823905961e04485400980c205e4229849300521ef40ef83e316921e4409d882100ae11fc004803f019a2672004c997051e0094057898d0012265c057828f03be2d2406a861e80131b6403a82cb0202040c4ea806f001202bc26184ab00ce1ae2004c95f09362b544f8844b082605141758147025a0ea41d383e306120ef427582b1001101be1968a8280c301bc0bc845316920f8c01f847d092600a43de81df00c20d645a4849300521ef4410832506520c9c1888007169204ec4f483e30db2077c147802500ea257c06e88f30562131a030c35b133a0f5c3c88471027620841928329064e0c4436c89e904e601cc51b84ab08260d1c030889d07ea0bc449d80bf12ad01be014884b133a1f7c498403f892600a43de8b49162a268a018c8ab010900a603e8999000e02bc147810703be0f8c5a481c1023a00a4018805900ea057c4a784f50452117c15982b1133a258406681bf05960b1407182cf085612b403740318052285403e8999000e02bc012828f020e077c1f18b49013a08a427a859f056626744b088a1125e05bc18e889d04ad00a603e8999000e02bc147810703be0f8c5a488a70bd2266c1148029137e0afc4ce88a1019a268c23c804f133a0d540d5831c805301f44cc8007015e0a3c0ef8b49131a036c03e8b3d000e009408383e30bd207dc08e8cdb13321f545e1803b175e2c9c1a58acd1a5619ac32c84e109922ff459f802f0b2a2d2414780af00ae07046a9805900ea0b2c08181d515f233bc23c8b1d1b26331c4f3888513fe00a441483b31406345461f84f50b760ac4608849d04a20b540da4029823a01f44cc800700b201d414780af03aa12145a4810703be0f8c2f4899b0452229c01f8189006224a448e82bf106e1eb4534802909960f8c24b88a706aa077c23c846d0d4605ec0c581870f7a001c0128a350d9e0a3c18584870bf201d456a82bf017e0bfc16282b704ae0fec1a781b30d3e001c0ef802513e213d405082c5051e257c0e086cf146a11e41f18003092e229c1588257133a0fec1f988d10cf206dc1a784e50ece20443ed825b10722634165870704ba256412f81cd08e500a64d1805904e60d5459880070d9e02cc15f82ff005216dc33c899c80530d545988007134601640ef88a7092e0f8c36780b3057e0bfc1628a35051e01d415b8d2b03622ff45e18345069205ec5d782cd0c322cfc6d381c11206364c51e8157049a336c3358d53187e13d40148ab90562267460886790fba044c3cb8795084a096c08841139672154c42281b3127a1ffc1248cc705de26dc4e28743146226341658885095e0b3c071856d085612b450b4031800e047402c8075051e01f44cc80af0596075457c8cef131a03fc3348b3d004a041c1f185e903ee336c3ea8bc300762ebc593834b159a34ac335865909c213245fe8b3f005e16544538d5305f6331c4428031000e047402c8013001a2d24147810703be01f44cc80af07c617a44cd8229004a11e408987630686258c4ce8961055500c66c989e713fe20a450183cf133a1f540128bc300760d2c66d88a705f6331c4428d2b1aa6369c018861c81b7268c0c884790996078c05e80ff0072036c53641d580fa26640038b49051e041c0ef80af07c617a44cd8229133a258452188a1009e0c720c8c3e3134611e452e411d9692047438089a2823b26740c8807d1332001c0cd811c832305e44cd83d716920f8c23e8007051e077c03e8999015e08a408e888d159e17bc2f685f103122c7c308411d969202bc27a82b1051e077c4a78493038200941f1898d01aa253403a82cb01fe0b3c071806f095612b44af842c81ab0ac418381c1015e0a3c0ef83e3169204741f689070612015c196833112b20352083cb49030e0d7a03ec07d13ae07540eb84cb123a24a4455890d10fa208c14783e3133a09e40838071158626340c841e387c62d24185811d04222c5420e849a83af22ac03e887d13ae24a448e89a3020f14cc2b081d503be2d244ce827903ae1d5c1d8880f0b3e021440c817d1336239c105407d840201f44b0899c80fb075414781df169203840be815f05420b04164882307c6078c437810700fa2672100c9a30a6608e413c41e396921c020eac823132d057e5a481df1336057c0bd83ef0166087c45441cb803e006c4d182d906f5072608e8674834b11fc0d241c78e121c2c10141c599b62b340d0817f0149067661f819993361a145d782cd0c322f0c145840b167a0d8425340a59a5619ac052419193462d0c4bc82f6829717444468982826712840ce826c82270a3c1ff840105b2214c5608262821b2f0c166841108160a2c253855b1679033e27184cf0f1a07542be40c78b6a12844fc403b8076269a026c9a10826013201dc685019e031c1868011001a00ec4cd8355012e2692067c99b02f6001c241876d007606042fc40c78d0a266c0bd803b06aa0604515406193422504316403b800e269c0128685018e00ec04e80cf00b100ee342899b02f6018414689a9029215dc4d1853300761eec169899c80771a144cd817b00c218f410f803d09060a345b48bd50402146c4e0888f044a00ea067c50b133605ec0098124818f031c2858685133605ec18385b91349031e067868500c2031c4cd89a902f6250431283e9134a124c23240cf8d0a266c0bd828d0292268a063c6851336) (ReplayFast.packedGroup 6 0x142c4d3406d934e01b44cd899f03be26941f1899d023a2664143880f015e05f45218133134a267c0ef83e3023a2664407899d015e290c0be8287010e01b44d087871112266c45388a102de156406741339146021c4d0878711121ec4453816f045a033e1368133019e06da08ec99d134a0f8c03689a1133e0a3c4cd81df03c60474140827d09ea08a40d588471096227411a899b108e212c44e85b5115622244cf828f010e23f413980750ac21b24451867909422c6c2e2854b0baa0b2c58280e70ff108d64a680010ac2222436486790b15078e08e82c080db267c14781d7046a009e4cf81df134a009c0f1806d04f908d64cf850b134d025e1aa8181012d084e207836f105107ae0e8825881b32afc3b0858101b106ee2808245047619344d68a308373186432c82cd1676167c5d7412b810e267c179816282532ff4205888502e60e8c12b40b5960604a411a80d8810f00a4043899b1346269c1ec8007037206ea043c087134a268c4d38007133e142c0c381250255021e4d380870a16267a043c007010e331c0b88029134a268c608899d17fa2f0c1a289a707c60aa42b38da7016a26843358d2b1a2a0a346ca8d53133e30fc0ef8453023a336c1148a4302c605bc4508baf06c60b3439b861904f614043ee82b904d2087a043c99f005226944d189a70f6202d44d083e317fa2f0c1a28575167e159c6d3866b1a5634546ca8d53187e021c55c8453053e108c280819d0c6a087a043c0b51342222400389a30052267c04387b103d5034e0148bfd133e30fc5b98287036902d600380811346269c1ec899f0426142c0ef8247016a034a146c007051e267a118cbfd13fe10840f84177975e0d344cd84a702ee19ec5188685153505de5fe8176822b30445fe811504610a2e1c18d148507269438089a2836b06d44cd427b982226745e18975031e27ac20842319676266436b8231073d09e60138212835711740d581b70e66268a134c66b15a5097e3268a78849b34ac126419393fe07ea0bac13f0dad029e3358a78810f267c14781df04fa021c0dc81750326029c1ef425d81020ecc06e42279406061411342599a660ba212bc9ff081d093611782590cd62812113cd95134626946d38567044d092668b8d2b048905de5d7899b069a129c0bb4247851e03b2121ca3115a230f401d8aaa826f04dc203423f8f721a145e1828b08162cf42538af5164d06ee4cd81bb121d05264cd817b0291059e4f38166844f1d7411341678eba059a113c53101b105de3ee857882cf159406c412b82560f440bb404d8022005c026415982b2055c0b3406f80de265a092c013024a267a0bcc28f004a1eca06cc0d902f20a42004c9a70012168a02ec05d132d052e0a589a0826704cc4d0405b80b6001a112c96d132d087e4d380090781069e3ab81a6811f023c4d3406b832201ac4d44213933e00241cd4211867e269a08cc119000d07b60f6899c82bb055c0ae420b940e0bf2104c28f04f501ee03d899682c3058425e402b804a00aa100c28f0e4107ce173899e83df0d5415f409f851e027a076c02501d9021e004808683c7002425c413183b604c20b9c17309690226044817e83af009435841d583e626720e6cb3d01ce2cea0d7c99f004a2ff41568345035e2f0a0e4cb3d008106fe613893515ee07d400e895081c7122407141b5975e0a2a020cbc30c8a010206cc1b501b100960128006836b1c34004891e83670ce44d441b185a626a2018c031135106464b089a8806b002401a417980120aea066c0cd135105b61d889a88147028c4d4415f87c226a20a8c279135101e603c89a8829b155c4d440638012018a0a3c96b135105163b489a8827715bc4d4412d850626a2013c009004d0476004802680d301a44d44113925e26a2088c6b71351041e004822681c72a144d440db8b4e26a206ac8df1351034e00487a681970f5c4d440c7943e26a2059c5351351028600484ba813b23144d44091924a26a2042c6f1135101f637989a880e7231c4d440098012269a037c28f00ea02cc06940619a5619ac54f405d93420204048405b81fa03fc5a2403f85ca100456c40098012267c5a48b31134900264cf800702be267c003899d169200243ab8a551485002601480070012268404084cf13e61ac405f805b00122684014800703be133c040828f134a27cc5a4827d09ea06340c58413093613ac01f405b933a258405782a11332053445585b50c0a14a410483e70d960d4201fc9a10826133c040895f076607241c6805b0716098c06586a70c060172004c99f00122692014c1b1000d00261f18b4900521ef422a87a3133600fc24b806f007e125c0048b4907c600a43de87a3000e0a3c22a899b14c2077c057822900c2268c265843b03c6253413985b700ce190c4ce89611486084a037c99d133215843ab85af0a5619e42db40678cf22672030cb4908aa266c02c82730b6e0f5c4ce403f80122d2401487bd08aa266c58a89a300b209cc2db83d71339002601487bd169200240a8899a801300a43de83e316921e8c0048999007e1d5c4ce403f96920f8c01f80290f7a124c0048471133222ac03087e30fc207ba030c0c7133900fe01487bd1692124c1f1803f08fa00242388999115605e44a0815902b61554030800913321d5c4ce4061800e0a3c161816d047e10e429c86670542)))) (q (q (ReplayFast.packedGroup 6 0x26841d9899f0102269c147899d02f21454277827f03c20b5c18583550a12031c0a284e313460e2403f823d023e017c09980f7139e16241b6805300a1069600389a713420a3c0d241ad800e26841d98025051e137c17180651265048e003899f051e02bc4d083b300f6082401e899d02f2051403e899b019614ba07dc93513b230fc68b89a1133e00945fe899d18220e94695813310522cf4501813f0dae129469988ed016900de0038cc702e230fc608899f004a2ff40f587dd008a0d1427c8ab90bf6354c4d083b3134e345c057899d02f2061c1578049048207cc27780c500d20b5c18589a30eee00dc0fa823b1a56309c2808a310c9a20a41134045800e26841d9899f0102269c057899d02f22f0c0c382af00921fb412081f309de142428281e1018a01a416b830b018e268c3bb84e3047a11e449981f5095201144bd83a5023e017c1d08123026603ec4d981ad013d07ae00389a10766269c4cf80af133a05e40f58bc3030e0abc02487ed048207cc27781e1018a01a416b830b018e268c16d84e308f224cc5d7897b074a03ac0998b3c83d7001c4d080af051e00ec20881eb000e268416e83b30102269c147803b08220eac1668baf02f600f424182e101ba032418581cd09dd07ae166844b175e00f412e41e5998e073a0f1cb270f120e7a013c027044d059e695824d04ae059a067c9a311fa26840338889044608b4067826c83bf286c46041d784d2089a0e2c145044d070635280d880b3345444880a700b2089a0dbc021003a268c16f837a8367106415e81a108050566151815883630604477407f934201fc41a408997fa12fc04440e38012038a0d5c009036501ae004806a834f002414d4197801206c2018c0090061064600481c4814b002405241838526269a0bcc009032101de0048077135105b600482b48237002408d40438012010a0b1c0090465057e0048533135103e600480f913510576004828482b300241c84151801216120a6c0090421051e0048586819b0024066414580120a5209dc009030504ce004816c81470024051412d8012057a095c00902a101e60048078825300240a6411580122a044d441138012051a088c0090289041e004813a81e700240964069801201a2077c0090225039e004819713510386004872881b7002408840d58012036a067c00901a9032e00480ca818f002450e40b38012031a055c009129502860048b5a813b002430b4091801202ca045c0090139021e0048090810b0024042407d801201f2039c00900e5019e00483c4809b002404589a8806b0024347402980121a32013c885138a34ac094804c80232a4c0f540098022002411b899c8023019c0048999133e077c4d3850b0baa265c6a98011198e033c150854100522cec14081f7004e0164501866b17fa25741568719187e0e142fd8d1504be0ff45e18b27022a12940308da70069009e4d380091332267c28585d5132e077c14780e1031a009c0eb40679342001c4d389a507c609e2004c009134e001c143899e80bb17ec2e1824c801300240034059934234543268268809b34ac1094009934e021c0e08009133e077c28580af09ea0a9415880f301e2013400a8059134a269c1858493020e0bb41a9404d933e00a44d3850b101e002405784f501de01343358011198e05c461f8bfd17860d145b9899b03be06e459f8ab90bf6039c14782290582267406780871aa609d44a68d2b1a2a01d4280864d059609a42ea888d00da2c840508d931b4e087a026c9a71342013413a4009987e269c014800900ba0024033899b0d0a00a45e18baf0b762cf4055405d9342133c1d9899f03be142c14780af02f21cd4407805d0316104a055c9a7134a0f8c6d38011198e033c0e7802917fa2f0c1a28659167e2ae42e181f102e217ec0098d53133e09e468a84a504d2018450183fd0069019e5b989a6802707ec124400980262cf45e1802917fa0d1432c8b3f157204ac4cd89a7010e267c0ef850b051e02bc02c804b04520c1c2fb89a5092611f44ce81d900120c1436c40099a56266c0088cc702e2033c0438d5313423454335888d02ba114c6c9816f07ea369c49d8a6902b200243a48743120a26d2009c12b0026267a031ca0307fa0362009c8a7015607941398015002600344cd89a7010e142c1478229134a0f8c03189a1026622340cd89ed02ba16dc0f7806713a605bc4ce41339342021c446815d133617bc2f685f1024a17ac0be8847143104ae5b989a6823b100c50140d38dc6265a067c007019e2cf44cc80d3134d033e4d3811d019d02864ce89a707b2132c0ef850b0142178c5bd824a823b00a45fe82a10baa267c61f899703be142c16481630331033e0d38133019e001c4cf812b051e269c28581df133608a416088ab0faa0a1c4ce8c110ac212cc2ef85710c1e2c9c08e41a7846e2672099c0cf000e267c095899b134e142c160828f134202041d98133050e26742b089a70a16077c11488ab0b6a269425985df06060f8c3078ae916f504ce11b899c8257269c2858162823b00a461f816303fe05dc59d82f51785033e003899d046e02bc4cf406d8c5e069a008c99f0022142c4d34011802201b40678307134d033e4cf80110d422692036c0070256269a008c99f00da001c008818d134d00464cf8011001e077c4bf850b134d01b6003899f00da) (q (ReplayFast.packedGroup 6 0xdac522861b01761f442258a2c80a319ac69581cf03e2083c0eb40278b8634ac012803b02c2009a024c00706aa266c0c08afe80670d540bd81b0801b001c006844b000e267c0c6871d01ca00b6003899f015e0a3c018827f11e600dc1aa85051346112423c82df0041003e033899d01c2054c0cb400d800e267c025899d001a01f4029400d800e005c4ce8179005a20ec423899f004a2ff40248bc3068a063400680af0faa304410189a500a230fc029814f01662c9c1ee88e304f61f7414f8ab900ca1c7400780f10391003e0038d2b187e012400b899d02f200b441d8847133e00945fe8bc3068a014c0598b2707ba09ec55c88e3053e19ac2ca8cdb159a229c057818d040626940068051029e30443ee80650566081451e8003054a369c0188d53001e0a3c019825d148223ec68a8267075e0ee457581b7087a09a409d8a031412364c0ae4065800e354c423899f004a2ff4147899d02f2304413f88f3006e0d5459a89a30c7a0194234881f198e08e40df80d304860162032c0090a2e26a2029c007187e01244ce89a502f200b410180171076211c4cf802517fa2f0c1a2818d04e202bc60882650256039c59e827f12ba19641aa827b0fba0a7c55c80bd00a500b61868007133e0634057802d004a2ff40248bc3068a26742da8b3d0cb225d460887dd0b66005c006828f134a014461f829f1572014c1aa875503c2267c0c6800f04e200344ce81791412069c4d14053800e30fc6a98271133e0a3c4ce863d01c2331c0db803304ba27bc518805880a326740bc8a1307a2057c4d140498092001a022c007048218f201cc007051e076c0c5827c802b00540be808f134900864cf899d02f203140348408802f001c00b899f004a268404089a71a2e02bc5fe828f182226741d98d53187e01140288039007a0cac19183370666266c5d78cef059a0ab40298065004219a413087dd073225d455c8d2b0476017c59382cb020204140368355048206945e184c10056269408784b70dae140415e8aeb1052280c1fe807b03ba286c5ac8057169a12441cb84d7071101b6003899f015e0094040828f1336017c1658105164e04444538c3f17fa2ebc16682ad04c225d455c83990f62354c3ea803b133a05e460880c5028a14b418088f301221f1c0b489a51b4e0abc0e6810d10ca2f0c1cf84b7021e0af4460822107a201b203dc007178634ac61f89a71a2e267c05787d5004a2ff4147803b182223cc0e682211b4e0702036cd9302cd0196003899f015e2684040828f08960b2c0298051007a266c00b805f933a1fdc08880cb159d014e003899f004a2ff4028803d175e0b341568c1103aa005c1998039187e354c4d083b30102345c057828f133a268c26f823b1a56014c4d381b71349014e225860313de0b2c03f818f02662ae459e82f901d61f7451884b70a02122c1aa8227050618d2028c00713420ecc4cf8081134e02bc14789170c06014c003899f051e26841d9808101a2005c4d3899d00a2017c00081810fee266c0658ace80bf001c00b89a713420ecc4cf8081051e0344057804500a20d544ce88530eaa167c4a6899b04e6032c06f811104c9014e0db89a480a3224c2964045800e26841d9899f0102269c057828f13921c7439a803301ba1ec4072827f06aa270201bc007133e0a3c28a827f06aa0312018c007015e1424158827e803307843aa4017800e354c608899f004a2ff40f587dd008a00dc00b89a107660a3c04080af0c06001c00c8d93133e00946638171187e30445fe834509f22ae42fd801d1a2e34ac0dd89e7047619a44d082dd134e00c41838977005619344148a031b4e0532018c007133e331c0b88c3f157217ec00e8d171a5606ec4f3823b057220a45018da7029900ae61f899f004a2ff4608899d036a28c40bb8199167a2a840368b268033001c4d082dd003a331c0b88c3f1822267c0128bfd068a13e455c85fb076602044d38d17051e267426f80ed08f224cc0d1823b028234ac064897d19b60ae409981bb10520c2c24389a5167a280c429844d0056369c0da83fd175e03644428aed11da02246994017800e00dc6638171187e30444cf802517fa07ac3ee8045068a13e455c85fb1aa6345c4ec89351462193412f80170032001c4cf89a10766082401e899b00660a3c057807b01fa354c4ce8179019600c46c984df05c624cc0d6807f00be214c135813301ee000445a883d01be2092018c99b133a032c49a89d9187e331c68b899f004a2ff40bc8c1113ce01440008acf1a5620a450180b511da34cc25280df0dae024409f8b3d0eae01b401840519336267406589a7133e24d44ec8c3f198e345c0128bfd182225341398d2b1052280c05a88ed1a66129406f86d704ca04fc0968b3c803334ac4148226802f001c6638171187e30444cf802517fa07ac3ee8045068a13e455c85fb1a2e276449a8a3104be19344d083b3041200f4019828f015e01ec07e80371aa6006415282b100a2001c4cd89d913420ecc663899f0102345c4ce80150002005c16b8053000e269c18589a105ae00541d9802501020a3c26f83b7047a22dc23c893309a6019408f89b304de048423640539b26279c07d8393071234ac06184e309ba135c41489e5140602d44d288ed1a662a8c06f8885032e336c1aa860880a3214c3aa81ad0246268a00cc0070032) (ReplayFast.packedGroup 6 0x76003800b198e012466d8017001a005461f899f004a2ff45e18345133a1d5c59e865912ea2ae44e2829f08f2076c0ee848710a60b642f283db1aa601b46088055003a291433580e90812008469580cb06aa06041178da7009e2ebc019813f15422bb444286d70462051c1d9805109d101564ce8757004f001c024800b198e336c00b8015187e267c0128bfd17860d1459e865912ea2ae44e2866b1a560a7c60887dd133a05bc57b8a31097a22140ed81dd090e07846a9806d015e1f541478da700a22c9c16580d30a8a020411886d7004e04ec0a34051800e30fc608899f004a2ff432c87dd1462331c66d8bc3068a25d455c89c5053e354c4ce80cd00b201443b78174809300544cf84531349005600389a3002e267c057899d002a26940248055010a01f42db805b022a099200acda7000e268c4cf80af1482267400b800b198e364c00a8cdb0c3630fc0128bfd00722f0c1a28b27077e0a7c07784af12ea2ae44e2824d02de30443ee8d5302ba00ac501878904d2345415c405b800e2674042807d0b6e037c4cd861510ed0156033899f133a05e4063859f019a266a024c99f133a076c0ee80c5090e025c066899a808b001c61f899f004a2ff45e18345164e0efc4ba8ab9138a02bc52080670faa0a3c0208885032627fc022808103c60b2c5498119035204740ae4045800e267c0578a41051e02e40b140159b26268c0058cc7001a005400b403393362ebc1668619178630fc4cf802517fa30444ce823f02ee06d45938b3d01be041c1324015800e05c461f899f004a2ff401c8bc3068a00cc4cd8baf059a18644ba8ab90bf626746a9835d015e00ec60880ef019a2c9c5208177095e170c02481db10a6082c00a8da7008a010c3ab85bb039d0126003899d019a267c14781d9008a05f434c8755001d011661f899f004a2ff45e18345059a18644ba8ab90b8626740b780ef007622841368da70e5a010c3f281cf022616ea015cc3f133e00945fe8baf059a0ab44cd861912ea2ae44e28c110fba2f0c4ce8043110a00ac3d08a308033001c033899f051e26740bc8035003202aa01cc007133e02bc0c382af006d002e00b8045001600e4003899d1346267c01280f300ce364c3e287bf0f921f1c5fe8bc3068a02bc147803b18222d943ff87fb0822264413d87dd162601544d1805f000e036c608899f004a2ff401d8bc316ca10443ee834504f626744c88b13134603cc0338d93015e0a3c0bc8b27163a0b2c40b80ff03fa0124111831c80ab266c0bd8483007a00c44c080370286291c152807700e6269414e83550a0a08745938a410596205c08c804880670c1c4cf899d02f6120c01985bf015501260038c3f133e00945fe8bc3068a00ec5b28411073230443ee8a31096e195c6a987d507d2022c460858b134a369c2498b3d19b6151456686d7154e059a01cc01700720d5431e4039800e267c0578039134a0f44024817d005d012600389a5133e30fc6a9800b0f961f240128bfd008a2f0c1a28017015e00ec4ce81791822195c5b287ff0ff610444c8827b0fba0e645898a31096e012415988ad09821c0436b8cdb057a05cc5538193063a09a40c482268093267c036800b008a005c4ce81790ffe228418e402f824a2822009caa70085002e003899f004a003400b80af051e26740bc87b100ca01b400580130016267c032806d0f62005c444899d010a01f4017878711fa1f5c2a38054805f001c032899f015e0a3c4d283d10016005c0db844b005e267c036899d01be09dc048402f80920b2a009c035013a138c1aa80390026037c4d2802f133a05e41e88479006a267c036800105b2035405f866104b500be429826304e601d410b80bf0cc209dc1324013933a05e400b803500ce138c4cf89a5000e11e4057828f07a2012402d82ca8017267c032806d002e002c043863c8017005c022806500160fa44cf801300f6005c03289a5005e0a741aa863c80f701244d2406d800e0a3c0a44049800e11e4057828f036e112c24f822508120ebc1dc8859015a23ca009c017008a01940058013005e001c00b83e9133e02bc147899d02f200f44d281b7053a112c06380dd065e038a017c0070a9a1ec44cf899d02f22694229819b114e02cc2f885530f2a2b3c3f581e90ad6174c18e4013800e267c057828f0596112c0db89a48017001c1f48479187e267c0128bfd17860d1401d8b65082225d455c87b11112354c678800b015e1f54147899d02f23044033878701e601cc468808b028a2cd44d28da70fae162c024829d0612221c2a68b3d175e06d466d802f07660ebc1dc8321164e16ec5668173154e3454460805700262a8c2488251033e05b2032c007187e267c0128bfd008a2f0c1a2803b16ca10444ba8ab907321ec400b88891aa633c405787d5051e26740bc8c111346364c033878701e601ec039808b134a369c2c58b3d00ca2cd414e899b175e06d447e889b045a16ec25b87d7164e290416582bd110e03fc1d9866900d901ee003899f134603cc00b878700ce1ec444480af051e26740bc8035015618544cd88fd11361f5c165888708960ecc00280ce80db2a84110816280cb001c045807307d226744cf80f3111202bc147807d010e0244484821d02ca205c58e8b05118223f44cd81d30d7a05ec1978195131d0116022801680a7001c012828f06ce))) (q (q (ReplayFast.packedGroup 6 0x2040088cda804f121c460804f092e0d543968699001d00860ed818b025d005e0c680188017001c012828f03ba002a008c007001a019c001899f004a0a3c4ce817912be026404681e103b607741058035134a0fa4008400d800e267c001828f004a2684040895f134e0034046809900960ecc4298117018602dc4d28493085100464d384930c121dec214400d800e00444cf8003004a0a3c4d080810136005c6088bfd135a1c5c4d3800d134600e45e18345031e30fc55c83c91b2602646da8d1700762bbc2418baf059a10443ee8a3111220084003899f00060a3c01289a10102257c0ee8099134e00441d9808d129a116c22b8117016e10a2010c031043200761248da7133e34ac414837f029a354c5014015800e269c241899b133e0a3c02f8b1c8023001c4cf8003051e00944d0808112be076c0ee800d134603141aa801d134e00e400a809b002e0044129821502722694010899d1336032c14c84870fe606344a68a1b05ae013c1c480f90b7a06ac136401d800e2684001899f051e0094040895f03b6077400689a713460314344801d134900861d98006803b269c249804d07ca230200bc007049e027a00ac297000d0046003899f004a000c4d3800d13460a3c4d0808112be03141aa81dd03b600440bd818d129a266c00a8007134e267c008818d00060a3c01289a10102257c0ee81db0d12269424981de802b269450d8487000e269c01c899d019600040018299133e013c4608491091a2d3446e84e901be01e407c826c8023001c4d3800d1346267c001828f004a2684040895f018a0d540ee81db134a121c3f9400d800e267c001828f004a2684040895f03b600440628355134e00340ee8a09000e267c4d38003051e0094040895f013204f40ee894d08f218c2008c003027a269c0068777134d00361e889a4801701d44af40038006269a002c99d02f202c2001c007133e02bc4ce8179001a005423c8003030e0abc12081f309de01a418588c1092a2692001c9a5000e005c00a8021133e02bc147801d00da08a44ce81d9114205e41e8831d000e005c0058cc7002a012466d801d004230fc4cf802517fa2f0c1a2806d03720a7c4ce80af051e076411488a106c6001422589751572271460887dd0b3e354c23c815b0006013c57b82670f7a28c44aa888515ea064c4ff8b3d027e1b5c54981a9080603341134005800e267c61f802517fa2f0c1a2806d037225d455c89c50b3e2ebc4ce80af051e076411488a11aa600ec00289a507a210cc0db80cb0066369c442819313fe009c0ab872d13a6125c16284291a5609a43cb80cd1406044c1fe81510b760042013c99d02f20c72010c007003a005c0068015133e01b4057828f133a0d5401387bd061600b4225802100ce003c05580df11a6089418f89828043001c00a899f015e0a3c00e8355002e003428280270f7a0c2c016844b004226942b3800b198e012466d8c3f004a2ff45e18345041a25d455c89c5005223cc15882a500a6354c6d3803f085e10c43c589c1044900fe0038d9502e21cdc23c899f004a2ff4147840905ca0b8c18d831902c603744428083033a217c0a5402d934a001c002899d133e01b4057828f03b205e40db800f0156037c34c88d111aa2284077831d012622744e98543111e0b1434f803d0ee604d2013c007133a005c00a899f00da02bc147801d03b20d540148479001605e401382df0bca03a4204800f11821a6424b88a10e5a0c72013c007002e00544cf80af051e00741aa80290a0a112c01382e505c62694023802d133a01f4042852e805b0b2c1128083111e2b140038017133e02bc147844b004a0894447801505b20034479802d00ce00fa023c007002a267c057828f003a0d5400b844b0042002c663802517fa2f0c1a2820712ea30443ee8c3f009200a401382e31a2a0ae40b88cdb11e60ac4152850500a61cdc4ce81791a2a029c6a98269038900b6003844b015e0a3c165822500ea0ebc1318859026d00a61e889a4804f001c00a8479001617944cf80af002e0d5422580210a0a0a3c00e88f305620a944ce81d900da05e401380df0bb2003c2048029000e005423c899f002e0d5400585e5004e02bc22580210bb2055429740298fd602441328029134a19e40f688c10ffa1464327810901e9009e0038017002a30fc4cf802517fa2f0c1a28355015e112c010820712ea2ae460887dd0016331c0b8804919b60a3c00e88f305620a9428280530e6e27ec6a984790faa2c9c52082cb044a099c04083af06d2011c68a825110560ae45188baf0216029c44286d715462a4c0d98add14060ff40138bc3187e267c0128bfd007630442f08b3d1b4e164c0ac4027801e102442c89a48043001c4cf828f0b1a0304112401d800e267c00b800d002a11e400580af051e26740bc81e103b6077442983db090e0b642f2801d06aa031c01080d501d207e42258a8d0b1a1754013401d803a00544cf81dd001a0f6c00b899d133e01b40ed81dd090e11e41f888a1009e05e418e401d800e005423c899f03b60774243800b001a214c16c85e507b6012466d8d53004a2ff45e18345002e30fc0368cc7182226741598757167a19644ba829f1572271400e80fd089603fc30d866b01d200b4204817b13f634ac0658baf006604fc027822f1b4e2bb44428aa104621b5c414801100c5) (ReplayFast.packedGroup 6 0x137c2298d151122029c00789a708f2002c4cf802509be00140c3817b1336267400380cb13f60004001829917fa3044085813f164e2cf444680df020e2d5c13280a10b6e013c3c086b5001208ac4d4400f8dae05fc2018d53140606140308150800f001c61f899f004a000c4d68c1117fa269c002818717860d140c78ab902f6266c5d782cd0c320e643ee8a31096e06344fd817d0002369c4d2800b09c6007c00d80af051e26744d18d9506f6072c10d84df08f2114c172828b10a6076400786d7021604fc5938b3d111a2d5c2e887630bea06f2007c4531122029c0c84005800e00046d389a50016138c61f89a7133e009400189ad003e006c0578bfd051e26740bc8c110062005c0038001134a269c001899f015e00641f48021000a001c608899f004a2ff400189ad0e2e269c01c8bc3068a063c61f8ab9079202bc01b82b3000200641f4801b003e19a41008da7134a002c4ce84d509ae364c68a8011001e0d5414e8183175e2bbc16686190fba28c444880a7002a0642002c00508fe14142338125090d0016003899f0006269c4d280af000200641f48021006e0a94039808b040200c400584e3004a0a3c4ce8179000a001c4cf80af006e0a944d3803113ca2694000800b09c626740bc8497092612345a6878b003a001c4cf8003134e2694057800100320fa40108037056601cc04580390402002c147813d07ee008c34c855f01be1afc36180d7058a1b4c0b54023801e09941aa8273141100766c9801d053a00f41aa80c711f6016c007401d99b630fc4cf8025000626b46088bfd134e00e45e18345031e2ae438b83c915de006c00f86690002369c14c899d02de03bc32d8cc71aa600aa002c34906aa09bc063800f1aa601f406f8583167a00146c983f708f214442438075059602544ac82a7062a0c5c0374005800e30fc4cf8025000626b46088bfd134e00e45e18345031e2ae43ea8b270082151436b82bd0e2e0f2425b89e5134a0fa4010801b003e19a40008da7001602bc14780050206182c4608307090e336c03a8045102e331a00bc9a31b2a0dec10d84df09aa136c229813107a20b9466d801706aa031c6a981e1010a01f40d788f303e616dc0c782a5041a2ae44f287dd053e28c45668163110a331c3898333065e24044c285ed01a1005e0178006802b033414440118016049c00189a50882000414c899d0d3205e40b7831d01de274c59b872c800b001c14783810596058c07981e48003001c4d2800b09c630fc4d38c11133e00945fe8003135a1c5c00f801b015e26740bc89a11a2e137c26e89a31b2600e43348bc3068a063c55c83c9000200dc10082a5000a01f459a8035053a0fa40c18baf06922bbc166837d0c321f74518889100390016003800b133e268426e84d7134e000401880af09be268c01b82a513ca000c10080390036007c3348d93076602046d384e3187e0a3c4ce800503c21d540358d5301be2c9c06b81cd1466001c608899f004a2ff400189ad0e2e2f0c1a2818f15720f243ea803b175e0b3430c87dd146212dc08586d704420af40214005800e000c4d3899f0002080400589a109be268c26e84d7076602044d284e3015e0a3c4ce8179166a00d41f480a10692037c0544001800e30444cf802517fa000c4d68717134e002c4d084df134600e45e18345031e30fc55c83c90036007c3348d9309ba135c0408d171b4e2694271828f133a05e44fd817b031606344cd8baf01960b3430c87dd146212dc00681e103ba00d42438a1b000a0004050849101be1a8c5938b1d0216331c36b85c31aa6046a002c007134e26944cf818d001a229c0ee8a1b0316121c0f08c3f004a000c4d68c1117fa002c26f89a300722f0c1a2818f15721c5c1e4817b13362ebc16686190fba28c425b89fb02fa006c00f86691b2602046d38299133a05e400285b30252177428181e704da181c396804f1aa600543f28cc719b600aa006c0070016267c26f89a3134e00e44ce817b1336062c4fd817d09ba135c1d98081134a138c001802300360a64057828f02f223cc0ec82b1114e004401a83e9001a09cc2d984870bba028c02b82550d9e1cb44ac892b07aa0bc4274400d800e002c271899d02f2004401a899f09ba135c4d380af051e23cc15882a513ca269426f89a3007205ec4cd80cb0006006c00f86691b260ecc6d38c3f0002028406f800c8023001c005899f09ba135c4d380af051e23cc15882a513ca269426f89a3007226740ec817b1336032c0be80030036007c3348d930766369c61f817900fa16dc000800d01be02440e3820305fe16b405081c311390036003899f004a000c4d68c1117fa2f0c1a2818f15721c5c1e4899b175e0b3430c87dd146212dc05787d500762c9c27b810b039a1b5c11082bd1aa6010a000c007134e05ec4cd818d031627ec1d9894d090e286c000805704ca256406f84e880172694003899f0006002c00689a7015e00441f483d11436005c4d14011934e000c4cf8011000e266c0bd8200802300344ce817900060a6418e8da7133e269c010800b002222243d8822d12f100466638979007203345938027000e30fc4cf8025000626b46088bfd134e00e45e18345031e2ae41df87dd1462170c0b8800d133a05e414c831d147a017400d801f0cd211e42418d9302161b5c0e789ff014a12940e88d151526)) (q (ReplayFast.packedGroup 3 0x7c3348399096e06340008da7134a002c14c899d02f200246c9801106f200344298b5f063a336c6a98a3d002500460048d930006000414c899d02f2003c18e4007933e269c002818702f6266c4ce8007000200945fe8c1102160334593400f987e267c0128003135a30445fe89a7000a061c5e18345031e2ae40bd899b175e0b3430c87dd14620af400d801f000e19a41cc84b702fa00046d3899d147a1cb400787e11aa6058c0e78cc7111208b2007cd15057a06840538190801330fc4cf8025000626b46088bfd134e00140c38bc3068a063c55c817b13362ebc166861907321f7451884b713f600046d389a50016) (ReplayFast.packedGroup 2 0x8999133a05e40958070800330fc4d3899f000626b414c899d02f226940008005031a001c36b800907a2286c6c981dd001a003c18e4009987e267c0128003135a30445fe89a7000a061c5e18345031e2ae40bd899b175e0b3430c87dd1462001c36b82bd0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44008848000040080000000000000000000044020000060000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44008848000040080000000000000000000044020000060000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44008848000040080000000000000000000044020000060000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 77, 86, 90, 175, 186, 207, 210, 215, 219, 230, 234] 0x44008848000040080000000000000000000044020000060000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j11.mp hpred)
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
