import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d234464889)) (.fork (leaf 0xc21642b819) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x15a29416825)) (.fork (leaf 0x110197) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd159b244)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee19c31827) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xb155b2b4)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1962ac45883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x129822)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c48851)) (.fork (leaf 0xe619c32863) (leaf 0x134838))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xf61cc35863)) (.fork (leaf 0x1422744a81d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63cc718b3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12689c)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x11e88c)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x11620c05803)) (.fork (leaf 0x1a22c448889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf7de825a)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de37c6788f)) (.fork (leaf 0xba1542681d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xba15426845)) (.fork (leaf 0x1762744d88b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfa1d432855) (leaf 0x1418d2))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd85a9248)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a432849) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xb956b236)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x87)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12b8a6)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e636c69893)) (.fork (leaf 0xea19431845) (leaf 0x114621440))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x17e2dc578a7)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x18622c41803) (leaf 0x14585a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe35bf37c)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x120890)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xba1540e815)) (.fork (leaf 0x1aa2744a815) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xfe5f525e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 2 5 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be3446788f)) (.fork (leaf 0xc21642a819) (leaf 0x106605262))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b22844c889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfa1d439835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd4da2246)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23646b899)) (.fork (leaf 0xd219c32829) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb5563234)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x10f18d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12a8a4)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635469853)) (.fork (leaf 0xe619431823) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de33c5788f)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1448d8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe0dba24c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11f88e)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13a2644a893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 13 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xbe15c2781f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0xde1ac2784b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023c4748b1)) (.fork (leaf 0xee1cc33857) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdbdb035e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61bc3582b) (leaf 0x126645274))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11d80a)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7506a)) (.fork (leaf 0x14224447889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf3de0258)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ea35462855)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee39c6b8c7)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19226444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe65c5250)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021c434851) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xcd593242)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x130830)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21642b819) (leaf 0x1318b2))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1b22644b889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf21d439865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd2d9e33a)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x138840))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb355f2bc)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15a2744888d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea5cd252)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd619431843) (leaf 0x110619430))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023fc4087f)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e638c69873)) (.fork (leaf 0x1f61ec3983b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdfdb824c)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xda1ac3284d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc3d802fe)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x12222408809)) (.fork (leaf 0x13625c49883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12e82c)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xc217c2b84f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xde19c27847)) (.fork (leaf 0x17627c4d893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ea1d432835) (leaf 0x13f677282))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12581a)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63746d8cb)) (.fork (leaf 0xf61bc3686b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbc5712e0)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x5702e)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf1ddc256)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3646a895)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1722dc5a8b3)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x13224444809) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe45c1380)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xcb58f240)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xbe15c0f817)) (.fork (leaf 0x13e2644b893) (leaf 0x150870))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xff5f73ec)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de33c6588f)) (.fork (leaf 0xc21742a84d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xee1cc1b833)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd65a5348)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21c434865) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11b806)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19e27c4888f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee5d5254)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b635c69893)) (.fork (leaf 0xe61ac31823) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ee35c5b897)) (leaf 0x1be2844f897))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2022043c871) (leaf 0x14968b288))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe25bd24e)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc758730c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xfcdf225c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c234467891)) (.fork (leaf 0x1021842f851) (leaf 0x10de14266))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x20238440861)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63d479873)) (.fork (leaf 0x106a0b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdcdb2362)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x128649276))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc05792f0)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2402803004003004)) (.fork (leaf 0x16224446889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf5de4258)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ce1bc34867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be36c6b8d3)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13623c45883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe75c7250)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c638a7)) (.fork (leaf 0x1e61cc31833) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xcf597242)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1422741081d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1025fd3f8)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21642b849) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xde19c17827)) (.fork (leaf 0x1422644b889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd1d9c336)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be35c63857)) (.fork (leaf 0x1ce19c31827) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xb255d2b8)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15a2744688b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe95cb252)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1101d1)) (.fork (leaf 0xce19431823) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023e440879)) (leaf 0x1ba2744a81d))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f63cc698b3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x145683504))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdf5b724c)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b43584d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc357f23c)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x14620c11803)) (.fork (leaf 0x12e25449883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xea15422815) (leaf 0xf8dea25a)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1742a81d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xea1942a845)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c678af)) (.fork (leaf 0xea1942a835) (leaf 0x13e675282))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd95ab248)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646a859)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x13a844))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xba56d236)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x4f01e)) (.fork (leaf 0x15e27c4780f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf0dda256)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1b434865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c5b8a7)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x18624c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xca58d240)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xea1541a815)) (.fork (leaf 0x10f195) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xfedf63ea)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0x1b21642a849) (leaf 0x106e06262))) (.fork (.fork (leaf 0x760d419813) (leaf 0x7a0ec1a833)) (.fork (leaf 0x13e2744d893) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239c64869)) (.fork (leaf 0xea1cc32835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd5da4246)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a432849) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb6565234)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15e2444788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc214427849) (leaf 0xed5d3254)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b635c698c3)) (.fork (leaf 0xd619c31843) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x17e2dc4f897)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2022043f871) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12781e)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1b43284d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc6d8623e)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2744a893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe17c2b81f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb215c2a853)) (.fork (leaf 0x1b627c4d81b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1dc2b837) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdc5b1360)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13b846))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xbf57723a)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2102202402803004)) (.fork (leaf 0x1a224447889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xae15429813) (leaf 0xf4de2258)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1bc34867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ba36c6a8d3)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x11e23445883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe6dc6250)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d239c71867)) (.fork (leaf 0x1e61d439863) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xce595242)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e27c4b893) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x101dfc260)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c6588f)) (.fork (leaf 0x1b21642b819) (leaf 0x105e04262))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722644a889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d439865) (leaf 0x1408d0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x123896)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21a433865) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb4561234)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xeb5cf252)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1c61ac32863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x17e2bc4f88f)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x146685508))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe05b924c)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1da1b435865) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc4d82302)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x15222414809)) (.fork (leaf 0x16626c49883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfadee25c)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xc217c2781f) (leaf 0x133836))) (.fork (.fork (leaf 0x720d419825) (leaf 0xa213c2684b)) (.fork (leaf 0x17627c4d88b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x114a27)) (.fork (leaf 0xf21dc2b837) (leaf 0x142854))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdb5af24a)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xde1ac3184b) (leaf 0x125643484))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbd5732e4)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x6704e)) (.fork (leaf 0x11018f) (leaf 0x14b866))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x12c828)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3746a895)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc5b8b3)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1288a0)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021c437869) (leaf 0x13466127c))) (.fork (.fork (leaf 0x10613f) (leaf 0x121812)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xee15c1b817)) (.fork (leaf 0x1ae2644b893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xffdf83ee)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be33c6384f)) (.fork (leaf 0xc21742681d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762744d893) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc738cf)) (.fork (leaf 0xf21d432835) (leaf 0x13be704de))) (.fork (.fork (leaf 0xae12423843) (leaf 0x124898)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c23646a899)) (.fork (leaf 0xf21a432829) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb8569236)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x85)) (.fork (leaf 0x15e27c4788b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc214426849) (leaf 0xeedd63aa)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0xd219431845) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ba36c4e89b)) (leaf 0x1be2844f88f))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12622c41803) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe2dbe37a)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1bc35867) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc8589310)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1aa2744c895) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12f82e)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 22 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e234467891)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xda1ac32863)) (.fork (leaf 0x1422744d895) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021e434839) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdd5b3364)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc157b2f4)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16228448889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12d8aa)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1bc33863) (leaf 0x1378be))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc738e3)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19623c45883) (leaf 0x1478de))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe7dc8250)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x122894)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7a0d416825)) (.fork (leaf 0x16e27c4b817) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x102dfe3fa)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d236464889)) (.fork (leaf 0x1b21842c857) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1620c416811) (leaf 0xea1941a825)) (.fork (leaf 0x13225c4a889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be3646b857)) (.fork (leaf 0xce18c23827) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xb1d5c2b6)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1298a2)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xce19431843) (leaf 0x1348b8))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023c440871)) (leaf 0x1ba2844e88d))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63cc71873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x145683286))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdedb624c)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21b435865) (leaf 0x13c848))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc2d7e23c)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x12620c09803)) (.fork (leaf 0x340580a012223846010) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf85e925a)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xda19426845)) (.fork (leaf 0x1b62744d88b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfa1d432835) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd8daa248)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21a432829) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb9d6c236)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x4e01c)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf05d9256)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba35469855)) (.fork (leaf 0xca18c22825) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de39c578a7)) (leaf 0x13e25c4781f))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe3dc024e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc9d8c240)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13a2540e815)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xfedf625e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 7 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3446784f)) (.fork (leaf 0xf21642a849) (leaf 0x106605408))) (.fork (.fork (leaf 0x760d419823) (leaf 0x720dc1a833)) (.fork (leaf 0x1b22e44c889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a473869)) (.fork (leaf 0xea1cc32855) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd55a3246)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1d21a433865) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb5d64234)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x110a1f)) (.fork (leaf 0x11318d) (leaf 0x149862))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xecdd2254)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e635469893)) (.fork (leaf 0xe61ac33863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ba3544e895)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2022043f879) (leaf 0x148689288))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe0dba372)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21b43284d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc658523e)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2644a893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfbdf025c)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1be17c2b84f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1a233c2884f)) (.fork (leaf 0x17627c4d81b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023c4688b1)) (.fork (leaf 0xee1cc2b837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdc5b124a)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61ac3184b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11d88a)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x79072)) (.fork (leaf 0x16224447889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xf45e1258)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea3544a855)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be36c678cb)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1922a444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe65c5388)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c434831) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xcdd94242)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x151872))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1308b0)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c6584b)) (.fork (leaf 0x1b21e42c857) (leaf 0x105603262))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1422644a889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf21d439855) (leaf 0x140850))) (.fork (.fork (leaf 0xca12422843) (leaf 0x123816)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21a433865) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x11a804)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15a2744680d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeadce252)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b6354698c3)) (.fork (leaf 0xd619431823) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17a2b44e88d)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e634c59873)) (.fork (leaf 0x1f61ec3583b) (leaf 0x146685286))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdfdb836e)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xda1ac3282d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc4581300)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1322240c809)) (.fork (leaf 0x16625c49883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12e8ac)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xc217c2b81f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee19c2b847)) (.fork (leaf 0x1b627c4d893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe3bc678af)) (.fork (leaf 0xf21dc39857) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x12589a)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63746d89b)) (.fork (leaf 0xf61bc35863) (leaf 0x125643274))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbcd722e2)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x6604c)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf25dd256)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13683c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc5a8b3)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1141f5)) (.fork (leaf 0x15224444809) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x128820)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2023846e8d1)) (.fork (leaf 0xde19c2782f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xcbd9031e)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2644b893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xffdf825e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be33c6388f)) (.fork (leaf 0xc21742a81d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe60d419823) (leaf 0xf61cc1d833)) (.fork (leaf 0x13e2744d81b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1131ed)) (.fork (leaf 0xf21d432855) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x124818)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21a432849) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xb7d68236)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d53a8)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b635c69853)) (.fork (leaf 0xea1a432863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x14227c4e89b)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2022043c861) (leaf 0x14968b514))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe2dbe24e)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc7d8830e)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2744c895) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xfcdf23e2)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 21 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c234467851)) (.fork (leaf 0x10218428821) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xd219c32863)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1021e43a869) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdd5b324a)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc0d7a2f2)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x640a813024043084)) (.fork (leaf 0x1a224446889) (leaf 0x14c868))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12d82a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce1a433827) (leaf 0x13783e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63cc6d8d3)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15623c45883) (leaf 0x14785e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe75c738c)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x122814)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x102dfe260)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b633c658c3)) (.fork (leaf 0x1b21642b849) (leaf 0x131832))) (.fork (.fork (leaf 0x106131) (leaf 0x620bc1682b)) (.fork (leaf 0x1722644b889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd259d338)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ce1bc33827) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb2d5e2ba)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13a2344580d) (leaf 0x148860))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe9dcc252)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe61ac32863) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f44087d)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63cc59873)) (.fork (leaf 0xf61cc3583b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xdf5b736c)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1b435865) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc357f2fc)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x18620c21803)) (.fork (leaf 0x16625449883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf95eb25a)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 2 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1742681d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbe15c27847)) (.fork (leaf 0x1b62744d81b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ea1d432855) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd9dac248)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b23544c859)) (.fork (leaf 0x105169) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbbd702de)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x5602c)) (.fork (leaf 0x19e27c4780f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf15db256)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xda1a432825) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1622bc568ab)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x18628c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe45c124e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2023846f8a1)) (.fork (leaf 0xde1ac2782f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcad8e240)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x114195) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xff5f725e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be33c6588f)) (.fork (leaf 0xf21642a819) (leaf 0x107607262))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17627c4e89b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239c54869)) (.fork (leaf 0x1ea1d439865) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd5da4346)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23646b899)) (.fork (leaf 0xe21a432829) (leaf 0x139842))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb6d66234)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15e27c4888f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe214427849) (leaf 0xeddd4254)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe61ac31843) (leaf 0x1358ba))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be35c4f897)) (leaf 0x14227c4b88f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2022043e879) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12789e)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xda1942682d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc758723e)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda1341680d)) (.fork (leaf 0x1aa2744a893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xfc5f13e0)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 21 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c64851)) (.fork (leaf 0x1be17c2b81f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xee1cc2b853)) (.fork (leaf 0x1b62ec4d893) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63d4798b3)) (.fork (leaf 0xee19c2b837) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdcdb224a)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbfd782ee)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x610a212422843084)) (.fork (leaf 0x14224446889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf55e3258)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1a433827) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3cc6a8d3)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13623445883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe6dc638a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xced96242)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1025fd260)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c6384f)) (.fork (leaf 0xc21642a849) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1622b41882d)) (.fork (leaf 0x1722844c889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1d439855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd45a1246)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a859)) (.fork (leaf 0xd219c32849) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb4d62234)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12a824)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b635469893)) (.fork (leaf 0xe619431843) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be33c4f88f)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3783f) (leaf 0x144858))) (.fork (.fork (leaf 0xba13425845) (leaf 0xe05b9370)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1b43584d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11f80e)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x19222424809)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfb5ef25c)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe17c2b84f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023c4748d1)) (.fork (leaf 0xfe1dc39857) (leaf 0x1428d4))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdbdb024a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be36c6589b)) (.fork (leaf 0xf61bc3584b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbdd742e6)) (leaf 0x1131a5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x6a054)) (.fork (leaf 0x12223c46889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x10c151) (leaf 0x12c8a8)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3746a855)) (.fork (leaf 0x390360680ca18822024) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c678c7)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15226444809) (leaf 0x14685c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe5dc4250)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021c437831) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x121892)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e27c4c897) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1005f93f0)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1742a84d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x20230440841)) (.fork (leaf 0x1b62744d893) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc738af)) (.fork (leaf 0xf21d42a835) (leaf 0x141852))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd7da8248)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21e434865) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb8d6a236)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7)) (.fork (leaf 0x19e27c4788b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12b826)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219431825) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be36c4f89b)) (leaf 0x1be2844f81f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14622c41803) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe35bf24e)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be36c6789f)) (.fork (leaf 0xde1ac3384f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x120810)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14f86e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12f8ae)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 22 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e234467851)) (.fork (leaf 0xd619c32863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xde1ac33863)) (.fork (leaf 0x17a2744d81d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12681c)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x11e80c)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1a228448889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf75e725a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xb0d5a2b2)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15626c45883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe7dc838e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13766727e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xda19416825)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x152874))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1035ff260)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9222ec9a90e02298c37d443d877e0ef411f443b905626b20ebc9af10ee075c43d443987760ee411f4437908e22da21ac38b072209aa218ce311c810bee17d8ca2885b0bec650442b85f6327a20bc2fb1939105617d8c9a85bf0b7c5dc441385be2eda207c2df17690fd616f8bb287e30b7c5d842e585ca2eaa1f7c2e517510fb61728ba687d70b945d243e985ca2e8a173c2e717190f8e1738b8a87c30b9c5c443dd85ce2e1a1edc2e717090f660058b7c878b0bfc59243af85fe2c8a1d6c2ff16410ea617f8b1e8713043c58142f785ee2bca1bcc2f715e10be617c8ae486070be457142e995aa0c0c1748ac686db0c0c5614359933a1f6a1aac99d0bc50d3e4ce858e867322cc53988b6866f258c2ef8750866b232c46b88b6866725c43f688fa86630cfc25f432f90ae235c458432d9346010c07a432b935213a4194c6b50dfd0c964d684df06520df2190c6890d1626fa040c081047d0c2e65a8cb706031fbc19589ac85f7325c0008c9885eb07444d442f3811e021202ac9ab06be01541b342ef95f62bf404ec5e1013a26ba173cb8105162e0a172cb9f0d822e82171cb8f14022e420d0cbbb177a06560ca81a1134e1b5c4d442df975a0a845d7411196da2dac59f89f91681002e0058b6716a9002e185811105fe2c9c1788b1905f62c2417b8af905ca0b8c17382ef05e60b7c0058e3f1c7a2a22005c00b152d0b7e16f8aa485e70bcc55742ef85de2af2173c2e715990b8e1718adc85cb0bd4575411185fe0bc408782f705f22cec59e8b2b164a2c5458b8b0d160a2bcc572830105d20b945628ac715822ad40888ab286032b54568830086170bfc178810f16a22d4c59f8b41060a2cdc5928b1716062bec4f18afc860b2d0459f8b2913e62caa181c303156209fc559430385ca2ad2180c66113490bfe58d828d16390bc608782fb160d043e17f830105e20ba41728ad715b22b445628ac715822ad40878ab286030be457342ff85ee2bd217dc2fb05f20bd457442fb85ee2bda17ccadf00062b8217bcaed050a2bba17ac2e305e22b6a171c2e705c62b2a173c2ef05ce2aea177c2f305de2ab2179c2f305ea38f471d8a8685eb002c54a42f385be2a8a178c2e305d22b22171c2e705c62ae2173c2ef05ce2aaa177c2ef05e238ec71c8a8485e3002c54942ef85be2a82174c2e305ca2ada171c2e705c62aa2173c2e705d238e471b8a8285d3002c54842e785be2a7a172c2e3154e0b941738e351c6629fa173c00b15190b9616f8a9a85c70b8c1728e371c6a2a02172c00b151d0b8e54e82df933e2a62005c99b151500260048a4900150b6e0048a4700150b5e0048a4500150b560048a4300150b060048a390015001e0048a1f0015001600289cf000d0a8600289cd000d0a3600289cb000d000e00289c9000d000600089c700050a2e00089c500050a1600089c3000509fe00089c1000509b64d0899d137509ae4cf899b1371097e4ce89a1136d08fe4cd899f136908e64ca800a846f25fc0054235925e002a119c8ed001508c6475800a845f23a4005422d91ce002a0fdc803000d0796400800683c31ffc00341dd8ffa001a0ebc7fb000d074e3fc8006839f1fdc00341c98fea001a0e3c7f3000d070e3f88006830f1f5400141858fa6000a0c1c7cf000506063e5800a82ff1f24005417d8d9a001a0bdc6cb000d05e6364800682ef1b1c00341758d8a001a0b7c6c3000d05b6351800282cf1a8400141658d3e000a0a9c613000d053e3088006829b183c003414b8c1a001a0a4c60b000d051e3048006828b181c00341438c0a001a098c5cd000504be2e58002825b171c001412b8b82001a094c5bf000d049e2de8006824b16ec00341238b72001a090c5b7000d047e2da8006823b16cc003411b8b62001a08cc5af000d045e2c08002822b15f400141138af6000a088c5770005043e2ba8002821b001c2b980048217001c2b880048213001c2b78004820f001c2b68004820b001c2b580048207001c2b480048203000c2b3800081e3000c2b2800081df000c2b1800081db000c2b0800081d7000c2af800081d3000c2ae800081cf00242ad800a81cb00242ac800a81c700242ab800a81b700242aa800a81b300242a9800a81af153c00440cf8a7a0022066c53b0011032e2788008819313bc00440c588760022061c3370009030619a8004817f0ccc00240bd865e001205dc301000102e617f8000816f0bec00440b585ea0022059c2f3001102c60c38004815f061400240ab83060012053c181000902960bf8004813f05f4002408982f60012041c177000902060a7800080ff051c000407d828a000203dc143000101e6062800480ef030c002407581820012039c0bf000901c605e800480df02ec002406d816e0012035c0b5000901a6059800480cf020c000406581020002031c07d0001017e03d800080bb01d4002405b80e6001202bc07100090156037800480a301b4002404f80d60012025c069000901260338004808f0194002402f80c60012016c02f000100ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1eae6a7888f1aa11e6e45981830cd102f64d5835f017a0d823cbc719040609b4002826a8f2b31f41c48c7a8f13313c6208a1d18850d8e1b189aa8efb00041d886e689d313a449389ac8ef726ac1b389d306c51d7618c83ca8b4f169c4d2475b89c212d20ecc1d913511d564b0895d137d19564b18967135e0c6423544b5897a28bc25a463d863214942354583934603f44e980f88a9f0c64289846a87b3064c15d82ae875f17ec2a743898f8a26921c1c2c305510c161158229047d0bfe2fd866a85e326a435f865a85cf0e0c4d642e5888e132423542e384fe160a16fc6b70ee61d9a087c3fb07ee26f206ec8b514ea22c2005c2e30eaa0b7c17282f7173a0b9c1d783890016043c17882ff16fa2dfc18283d916562ca45b68b6b15f62bf406e863d13450f665818b1707b22cac5b68b0d0caa26921eccb2516262c8c59c8b4d16aa2d8a1c4c38916660f640888b48875f0f6408883af169a2d940058b7e8eab06845e342e397b62f643aa8bc905c62f2a3aac2f717320fbc20983e383422f1217bc3e30eaa0eb45b282f7075e2d3a3aacb7b075a2d7c5aa43ad85ee2d2c5a4830505f30ba459742f785d20e2459a42e9875a1d543ad82f705f21d1c174475b85de2c023aac55f16211d1e3a389a5159e169c5684747935a1d1c4d28ad10b4a2b3a3a3c9a915a2018456747439912001c645471b99860014662471799a20d3466945a9934a35ec2198d7c899b37542668dd68a2f16a470085171bfd16a62d489b28e2b388416d8e22878b38a40048e2a875f0e2459c83c50abe0bc458a4389875e1c5417783888e2b157c58942ef95f60bbc4d1809b15f91c46132824d0e1f025c04989af118a268a37bc55d04be201c45846f58d7e1ed43b546f3988209f462146ef936615e42ae894c8abf2c2c2e68b0c83ab341468b8d191a16343467f8a3319e9074635f87b50abd020e4d481d101060752375c26d0dd30a3413546e786460d2418346e58b121baa371c6b50df91b86099826a8daf20f44df46cd935a209441785990d8e09b441a89be8d8f20cc36345db8bb61d42365c91512091b266dd84991b791b1e41c826c825726a437d816f025609b2362c9af0d8629dc43e46c390ea26ba0b7c9a90cb605bc37d46b187560e8413546af93521efc35c865a8d5b26cc4a68a7712a90cc64d884df06611a9e4d2866f02861a8e33d826c898b26ac130826304ce09ac1ce84c513791a864d5836700aa11cc23580c3014e09aa328c65113451a7e4f2824e8d3b098c0ad82508a3f147c133824c898b26ac262839f06cd1a6e10680848923132c224846a891f123c248826a8d330344069823e8d27116422b823e8d1726b41c3843313490d364d8880b069a26b20a1c9a50cde050c3354689886a0d82334c877135d199e28984470a0d1996132826a8cc7026407a46619142229c136465f8496277c12744cd899a26c232dc6f71351194e4d884bd146212da327c8d311ba26fa2cdc5330b35191e22684b68c8b263443086371161190638f8723137d1576430855c8c7f184435f8973090e23ea2d4cdff1c0216a44b289ae8c771df43bd89be8c5b14941e545b78fca16dc484890f137d00ce01989aa87030e044d645bf91c216fa313cbf718191886620826918851876368850a8c131af4304461b949e19d230ac87f135d184e49486048acb111c2b246118f7e17d439d857c8c1f1474127460d893e26f2305c67d0e361f32304c973090e181e47f8a6f120516fe3e385be8c0b26c425a8a3d0971180e44989be8657139c19545fd896a26c22f6cde905aa37aa2b6c7a10f5215b42f5ca170551178e6a783ff1aa117866dd8dbd0ba3245448b826c8b9b17f44d245cb9a5234ea2e4cd87058236222e0ce0b0b81171e22384fc8b8b29ec2b945918b2238522e0c5911c2516c62d889ae8867239421989ac8a7b1b4435d853c8b7f26244cc45bd92de25b44df45b98b7219c22ddc2ab142a0a9a2dcca4d0ce516de47e8a7d120116d630a85ce8b6726b427383828a03146410785008b630f3c51283d08b5f1c1c37f45ad9352139c27745ab9b76124c6de45a99bfe149c700459b841e141a2cac897137d164670782d71c21163e35f88fa8b1b1efc2be457b8af626922c0c73f0e7a097a2bfc487129915f64b986bf0ec515ee3358a5b0cd915e639d873904bd15be2b789a28aef268c3d086170c95076e0ed89a88aeb1db453687648ae7186446f88b48ae31bdc53386f88adf192c52d86488adb1ea427d456b829e09b22b4c9a70dca299c371456788de289423845659366083c2b24481890226ba2b2c5150a05158e430873b0c3e173a2b0c85711ae22ea2afc73712e61d8a2aec85f04bd156e4d6838514520e021c2c3851359156639b89b28a7f0b5c29f4557888e113419989b289ff13fc4d94555887e12ea2a9c341067a08fa23cc34508f1153e4ba87628a7b0a2c39886a90d4914ee4b1894e8a6f268c15e808d01f1146e35e825e8a1f0af410b82ac8a1726a435d86f689f7082415844f38562286c15544f187fa0fe413544ef83aa26a2276c009131224844b7899889d726cc4ae896d091112b64148a6f105912264d9895514f62542243c8f111e6097a242c9711365110622085068907193c4d1447d911611f2240c1d710f611f6446826c88f7194c4d14479868608fa23ac6bb11e6) (ReplayFast.packedGroup 6 0x2f92179c285002610e417941a187b606845e840078f46001c3054085850a0344047822101090eae1d5883710820e8437546d78e2607f43cb45b590ba175414287330bee16d2304c0ef01d618222c9c92d0b25180649687de8bdb24b448d45399326180228bc9931089129e29c84a682e714e40b942e985d220b2181c2e916b60c0c36b8b7287b70ba41ed85ed16b9133626685169053133441445c98b9220a244acdb71b91224e6dc8dc6911f36dc6e348879b3a36aa442cd9d1b51220e6b5842c90ff35346af487d9a96357a43dcd4d1ab921e66a58d5c90ef34a469e48759a5634f2438cd2b1a7521a66838d1a90cf342468d48559a0e3472425cd091a3920fe2078cf085f7319c17d483d98d20bea41dcc3f18a520e661e8c52906b30fc62a4833982e30a2005c00b180920be0058c02905b2d6c1ed42e9905a0ba4598482d965a2d1a1e2ce190789104e70b83c487df386470e43e39c2e387217bc2f717d90db617b8bea80170bdc0058bee85f30db45e942f7905a0f8c20983ef05f20bdc5cd482d86da2f5a415c36d17a90f1670d83c48b2338342c845179bfa145a414cdfb0a2d1f0e6fc87c2904f37dc3e144cd9ba613322e4cdd10999162e6e7858a8abf37342af442d9af210b2215cd77085516a66ba85c90b5236022e4c5c91b191e5667c871b8616338a207ccb3081d0fd665883f487db32bc1f6471799560faa185c4150e2e1c6c654830b19711c6e38d8cc68e2f1c5c66a42fb98f20bea1eecc7707b90ea663a83a88e8731c41bc4415904a10543a18c6f0f2a31fa3a1c7431919209662c8823988a1dde617877198361d1e605871597ea0fc65f083e983422f321edcb710605068636b81a107e20fa45c98b6f07b506860d08bbe8daf2d642f6cb2d16850bbe56082ee88632afc17743c588620f1438a8e26878b0f147174431886217b438a8e248bdb0f1471644cd8bda379c2668ddc8bdb17b46f8458b8b1637942668dda8b1717b46f7455f8abe378c2668dd88abf17b46f6442d885a16a46c2442d8b923642215c42b0b52360a215c5c91b1d105e20b85a91afd105e2e48d8a881f103c20b830b1981105e38d8cce881f1c5c66e43f587ea103c1858cbe881f1c6c66643f58e2e336a1f6c3ed07ea0c2c65e43f58e36332a1f6c71719b10fae1f583ed061632ea1f6c71b19910fae38b8cd685f70bec1f58795190d0fae3a18c9487bb10b41ee879519090f763a18c92875310ac1d4879519050ea63a18c9086f3105c1bc879519010de63a18c8e86db0db420782f9172e0fb21b6c1a117850c0e18183f507d60f745ca430383422f02177c3a90abe0bbc1bc830306da1d1a021c58b0086268a366cddf09d23782363cd711ade1b1c6b784231ae11b1e46389ae886710cc4d244bf8ee226b43ba87770ee61b343f2826d0b3220a436386d6897317ec4d240819362263c25c84bf034e02020a8c28b033605a40a848218576058412746cb8fca1b2a3ebc001100e1fa43eb45d383260e0a2e7c2850ba6173a371c9a90e0a1b8a373c285011a0212372c0010dcd1a7e4d387090dc91a76131815b0d3e1a7240fc285015a021234dc2850d352076160889d11dd16fe142808f076a02120b5c28b033205ac0a84009801216fa30ec61d1351206e14285b48aaf10fc2ab4563850a158a1a3c33f068e0cbc4d642eb87120baa27dc2bd09f511d61458474896b12d44d8464d93461934529847a902f22cc52f88ba83670aa450482ac8363269c0d889fd036514f6479853c818f0a3406346fb8df626a2380c7011351140e28189b28a0b14144d946fd8dfa26a237fc6ff13510f2e1e589ae902700043eb42d785ae260a402c0051009153641289ac85b70b6c2a640f981f2268a325c64b1345192632489a2902319344d1480f90fa26ba406c879135d13b646e84ec82e31b044cf8170860f000418345ff8b9a26842ff480b90f626ba2e1c0030b8512b625689ac900720bc4d64801905a26b23ffc82713591ff641489ac8ff70a2c0a843c9879226ba1e6c3cd135d0f3e1e789ae87a70f4c4d743d187a226ba367c2a10d9d1fe6142808481e703cc4d140fd81fa268a07ac0f5134503de07b89a281f703ec4d1435f86be26aa018c27f00610d761ae89aa8677001419d41b7836e269a3fbc1b1134d06b60d689a68feb06cc4d341b5836a269a25ec4bd136112de25b89b0897712ec4d847f3897226c2352c28b0d490bf600382fc86ff0dfc4d6436786ce26aa1b2c36513550d861b089aa8fe312fc4d84387870e26b23f7c37d13591f6e4a889b28fb325544d947d5929a26ca3e9c95713651f464a989b28ceb253c4d944fd89fa26ca338c671134919ce14285ce8cdf19d44d2466b8cd62692336c6731349154633689a487c319bc4d243ad80121542021c04313550be61f083ad16ea2ddc08889a516aa2d6c5a282f90f9f2ca431a8b2a875b0eb45aa41af835e269a3e6c8c50c4a0ce21a4c349069608fa3e5c9b312e61cdc35647c997e21c345f947c7889608fa194c9a90e0a0ca20b7c9a908ba05bc384826c8f8b016c13547478e8e2b4a1d6c3ad16bd145e28b8e048f87145c70142ef85de2bfa2afc55f161d01764d5803f00ba0d82262c26504c626ac1358315098a0d9a37cc6f913511ef61268a0304a11ee60af80b1049d1ebe68583931a191eb662087791885))) (q (q (ReplayFast.packedGroup 6 0x6760cc819d047d2a7e0d281a7047d2a664d384d7035e0104022856e8b0f16142c389a709962a6254ec4bb141a1fc2353c9a5020e165c3534a9b934e0b0c54cc193035d2a5e4d38041059206b254acd0b07563432549c03701e919a64628668952326ac01b892a951f26b42d189250a991026620827b18851006200840913790d964d58391007a0d92546c9af013214941e44a8b93661cdc4ba87d495130af40d94a8792e61afc3b54a8596da1a045b54a83935e34bc2f182e89503067c16c82ae94ff0bbc36683db0c4e0fa43e48bde94f3231431188b294ef13440c984b7147e1fca537c2c303260ac24efc38d071e26f207dc9a301ee277c07d4a69936213440c584ba94cf024c132825094bf058452f466393460104210866294bf010426b81b894bb0b641584a5b99ee26b468b8d1914b31ebc67f8cdf19d11c7e5f889e30e3e269a529c591104e17045224a518eca29a43b14a438866237c3f7482f8f4202644d1400b8d9a20bc5288bdd1492290c0054a5186da002a524c9e31791291e4d88d93089a3652366cb8f02c62e42218c6cd13610bbe52382ef008610c2523c9a7135610c402282ee8d8f1b1c4d54a459c3e0f12521c2f905ed28ee31585f50ce528e63e48bca9457269c01a84cb02c206ba50fc191143d00ce02680330061106e20d84251379239e0ef88e6945318bc2ce82e28a5714ac48140d581aa22ca512c62b0c5e097a50fc0350061286e338811b0cd5285e33e867f137d28564d286790bde19ba334c5df0cd1282e52986149413269413685990d4d281e4d286790bde19c2467c4e10981206e2fa881a8847233c21189aa919f233c4d74a05807200c2500c129024a19222bdc9a50bf615ea2b8c571135127fe4d487050d6a1be2043c0a3010d14ae0e788fa8a1314ac28485068d071a1434189be93fb26c40c989fb899612da380c9a90e0a1acc38049f9815e09aa4ddcd251a72351c4dd413d92e604f24fbc4c31379270616c89c093eb1c1413649f39b8637142d58dad1b6107d65f881f517e527be620877f188527b65fd8bfd09ab1f245ef83ea8607135429082da85d334cc6a18d5482230ba4088830293d704e417e49e99a26279e6748cfe866f2fc438e8bf281f31aac3d28336809f03e402780f493c72fc40f38bf293b7353c2068d508077269c13588cd007605020bdc9a90d6a240c0bd86fe93b3368c6d8411d93520bc435f811c93ab30d44e9cc19184105e64d486b30ed605e437f49cf8a2a141a4e6cc410f02310a330cd4f0cc235424e5c16108e1272610f8221047d271e1098215047d1236652831b194d122e246848a82eb25d42fd83af02ea1da208ec11d0dfd26ee43f889d1106359c442842b137524fe2d189a4827b1dcc49f413796da2dac09b813d04d51f8e136847d0fc622224e2cd471ab1021e04387f8938735646b349c1833e0a9a4ddc88f1b3626d44dccda5136f36cc6e149b58b92162c2c8882707c61704209448b891626f24d0c77504d9267e17089bc8da31b4436a825e933b308461a499b91da26c24ccc9a511c626942fd85a30cd5265e2ea8672932b05f40bb876a932726c40c989839362132c3294981934a19e42f8867092ff26cc10b851909f9259e4b389b092f317dc33949779346177c3d2864a89e726c40cf85fc85730ae416984f292cf067c27385fc92cb0ae416882ac92bb1afc2fd897b0ec5255e3d0893a92ab0c3c11f49538f3a24b43cc495189d21fca4a7c4e909ce15324a6c9ab09a201041af494984be24cc171493f8d6e1daa49ec79d12771b4c3cc493989d21fca477c51311dd05064d387f713fe06da09fc141027e26f233bc5ef0cf219da49ac9a709a2058449a8197035d24d64d384d102c20c3c49881ae92671b7c36e825e9263063c11f492f85b20aca095c54d0ffa071c095492d8db61b6412f4443888a110c11f492b86c2288c1b24927828a0534338491b9346177433c84828edb132447645e98bde1dd4293c76d14ca1da20f7c5270a261f420f4c1e903de13c22e7c5e90b9d027604e89a2921f269c0f188f5807e06c2477c5270ce923b625b8a0b0fe11f1e22487c68cc7268c164866291d7058426b83190c7a28ec23448e9861a0c1a473c15d036923964d7851901220f2a280c501136523764d5803911912366188830691a3077c0f184f082d305a43fd41ad934e135c0b081ad140e06ba466c1df03c609aa465c099079523264d5831909ae0d7a460c5130a0d1a6e056808d0d3522be4d382c902aa06ba455c4c90c8d229601b81a3006118a63148672914726ac4638423135d227e46388c51356268c268804106c106160c2818711f50c6e18d89aa913b35646ad85e31a8634b4699489b84f6091a44cc4c9136210fc1984897872626aa42ec4c9067e12ea422cda11b5d105e6cb8d73082d20b66a98d62904b34c46a248239a6235023efcd0f1a451e5e6728cfa8e87339468047178e861c5a3cacc4718b51dde6238c608ee30fc46184747983a30c238dcc1d186d0fa61f48c0c834306845f44715979e2fa220ac1a117c50fae5e78be286f30c2c3ca8d1086170c2c38d8cfc86170c2c1bc83eb082a32b2185c30b19cd0de638a8379104a31ca38ac6eb10463172375c60b0eee3122305c3f10ee230ca1f8c3f10e8e307a1f8c3e90e2a303a1f4c3db07e22fe21edc1a107d2) (ReplayFast.packedGroup 6 0x27944d14b3793521efc17849e58bba19e4328457b934a238c2bd41f3849e279412841eb83d607cc2784b3590ae236c4584ad9988209dc6214aa3935e0f444f283d2943b18d4302483b936614542814835907620d46208c43187228746164149902205243254a6d857a085c159461d9352249430e4a5d936619d453687d2925324a42a589b09253263415448ed833e29720b5c15902d522164d28b550f9e044238bc129023e19b2198c9b111da0cc43f884e90255123638b848c885b10b424643ed885a22121d4c3a907d90db61b68bfe910f0bdc600448d9546221a207caa31b4d0fd61fa848d081e33ca47fc3f519dd1ea61fa8cec885735a4215463589d226c2167c63513490b2e16589a7059e1ea44d146338c6626922adc55b15b10df630389ad120623fc494830106f92b2e4d98219157123661a4823f0f8e236253bc433166626924bcc8470bb225e231cc6391361232e4d785251195239e47389a68d4f04143534a5f8592297a4b4ca771361217642e89b0914b0d1445242f3801a0bca22ac52912d10c9e1a18455064d216642c8978953b128c56546e588920ec418886e4943f034c50f49ed953a26c2181c41f06051cb639686a90db21a92495c92b1355226644c89b086ab026c1aa435986360d6238fc5f913d91c5638f8bf28bf31b3438a45638bae17e42b14b33918a186445b4b318fa22cbe2a589b0965b25c43e94b298f8e194a593c9630fa12c964d9854709f92c8e3128b218f6a1cdc4ab4b1f88f226aa58ec9b108f22c6e26484b69633359c2154b178b46196a58ac05900612c4e295826c9623085c15e824c961f113c228823e886f231421b4b0d8e2e22122d2c3db07d2189c4f18bdc80c301842d289a880db231445b406980d201b41264b0b9346024c2c14aa59aaa16a65528d650b512c2619f89aa960f2fc43208bf283ef2fc40fb8bf2960b01cc03c824c80df01bc03a824c9607268c2418a4b0ca127d638489f496031edc3cc43c9914623144d783c9063226aa519c021003e04dc4d18a851349270e4e1842a905b342c5198d0c882f20b420b4a3790a228da57fc0dd146f0ecc4d74503936613f451b850295fb26b446f85a30ff9275e4d288df0cd522f646f88c5117906de4d381b713ae06d2530c76914c21d9a55ecabd1656291a339c61f0baa1ca43394afb831a064411f413b891604d409d848e818303041354af9849201c41274a5b985a1eb461a8c4a948b20fc631886907ba172c1fa887919da1c5c68188851a2e223c69385c91a6e16446a38a451ab217046b388270856162c4dccaa3137126d62e58d2710f234dc38b8d47136907560ea8a5a83c7078c0dc466992c619a2332c2630cc919ce42c85f90ce52bde0d3800d068a00dc57b4a27806e0d7a4fbc4c713ed1e266288789185a30d21c0c3b30a66199a153c2af13e20a9a173c9ad05ce289c1c045b98b72269246cc3230762236257bc23f0d3200c257ac5a10daa16141714af393de27341364af1909a2314459460d9b7636f4364860c8fef269c16187f68def1bdc4584a2193560d8c510836095df26ac2648688898b13143aec4c91355080645188c513561d744d741ff83fe08044de4acb894209ac48a8aca95db10744de405d817a01741354aeb914622da574caa31b492b9e4d3818f15a12b96189826a95c728841e74ae18bba09b231cc4e710b918de31c863704bd2b7e4d7831713c12b7619f89ac95b7201c4dd49e1935e0f4c4f083cc94c70c5c13544c5898a26aa04ec90514c623fa04dc09b01392b464d384d115a11316495803d09892b661c0838509d20c0447d4ad7916e0ce43454ad58e6e25cc4ac4ad38006101c1354ad1808206ba344c9ab067e1a22567c2630cbd2b360ac824888ef1fec23b84709597000c1364ac993560c643504ac789ce26b2197c32f11ae1bde40486f6958b0b241244ac382b211aa560c421156d0cce4928332957f18e42ae4abd8c6a269255dccf51a2a33843cb49798c5625e255cc9730fa9080e07a806f01ed07f65f88bf303fa080c13546a38cf21a8a55bc9ab063213241af4ab5835e027c3fb4ab3934a0f8452a866c814b0924052824c956326ac189836691d3168c1f0432787620c9c4744aaf8f7624f22e3c0ad0b7d169e4d985130b8d018603085a713592ab6264863c9557269c0b08039155306440d7457f936625cc2bf4a4782222d52505c9af14160f2251ac9af01322a342928a0b946a0f2a4ddc8df0c6222c24dacd59110a359c447842b0b922a8c2c88da5148a36cc2e08dc30b16209a441c2a104d91b1e4d78a0b101910c621886c7148e34646938d13137520ae21889b48e2f1b1c4414417948e1b1c20b455f8862157a2d4c6c70b511b36366882a8dd7123438b43ed891a0fb2177c6cd05de1bac63043f5891a0fd241fc48d107d0db6366836c85f31b3417c41a185de1b340d042f78d9a0bda185c6cd091a0bbc18547718d9a0bbc3b8460b8d9a0bbc305437985de1b3424683791a45105617786cd08292a9e17786cd0dd6316a1f4c6cd05de0fa21edc6cd05de0f6a088c6cd05de04421f8c6cd05de0fc461b4833801620ca2e4c4310b91133621884cc905310c4414458b8862162a443ca47110d2216523888488571b1c215442d8d8e35b42164aa5948e3662551ca471b352a863158861116101460d780510369)) (q (ReplayFast.packedGroup 6 0x37cc4d9863507d62f74704810b020e17846d6809d03f607946cf8d511a1a219c34586f119ee340c68b880d1362372c19f87cf0fa6263c0cf8a1c901b1afc29547cf9672251442b884d1a3e34fc69789b48de3249435f852a8d1702740f289ad0d162494539852b0de21ffa3c9c15902a11b0e2ff89a516aa2a141ed468b813a07944d689250a561bc421d4635948e17fe3e789a483bb308c61a8b788387070c0ee809c8bcb1ea468145398996272a280c79318ad13fe2a38380839f14cc1d9851909fe290428040a39c121afc29589250c6a073c04e80a31366085c4d889b3088e151c41d4537888e20ea138c43504e2277a196c9af0d8629d440643019362151c5d940a3839235443f38d3f038e070c3f08301136226b435f810b0e6e1cec39c872b0af20864196827f18ae26c44d686bf185a028c68689ab04fe26c44d6833f0a6e26b44d8833f1ac209fc67b8107021617846d68539135a26c46b08abd19ee28344c7854714ba37cc4268d2f180e1b3417b8c15183220cc13f8a9d1b9626c429286e510ba1f1c5c389a717921c7c6088ce1178914e629c8b3f01a22eda29cc9b1067e30646038833157a1b3417b8c15184a20d417d8c39059e2cac54e8dcb1766269c5e487c90e3e18145da8c11033e37cc61089d317ba30d463189a516aa0f74542860b07ea33846268d9f10d21ea462f8d030752345c6748bc28a6f268c0688bb6814726ac19f84c90a4a27b43e38091076a1fe44d285cd01461efc512859d0aea19ac345843504ee2f1a196c9af109a1854363880d1356026c1aa833f099217944f6853913460af4451827f1362042c0028bb50f7a1f1c52e80d10a6e152c49488a9065a013c03a82ad032a28a413583890bfe09dc2ba4bc782be092a5e2cd9f14892f0e6938cff10ea10c25dfc7c713d92ede4d884c90f8e27b20e7c6bf0a5624946168107021617846d68915135a18d45df81e51a1a07ec6a88d9f1b9626c467b89ad1c121cdc39c872b18ae306410c8c071066073c59c8945109a252c42b855d1a3e26bc6978df31a7e09fc3728bbb134e2f2417c82f7182a221438f8c1119c2358452241cf83ca34340e781fb1b9626c44d68bb713622c245da89aa976f37cc52e854b176e18140c9819f134e2f246708cf70e6e315c3958c190432301c3e48bdd06da30546128c3905f22f9c5fd8c1118421e2463183dd0f52340c68b8833106a0bec1fa88691a42349c43a8c351b3e38244d2888507d6189c3a38c4d18be0ea46748cff1786236c69f8d6108612f0e6b08431177234fa5e0c9b1088e151c4c94bbf936218d45df84c913552efe4d989b1088e14542388159136226cc2238bbf069208742a38502977f26c422389ec977b08645924bbb8a4a132c0b08b870f8e11c25dcc5fb11112ede4d8833f13552ed64d884c9088e27b25d9c193176313443f94baf833e24ba538c90114e2240a4aec7bf12b92eb618d83190cd12eae025802f06c52ea64d7831914692e9e32884831606011416581ae9553269c01a8aa89107101c4508882974b342c3588d0c97470ea46258c5e97430b3c4518338973f0ec411f4b9997321f525ceca830b5119a633489ae910f055c2354073879601cc1e943a9910e0ea2375c8870dd50f7644383dc907b221c41e42fb910e0bea185c88706150de64438378973725d439587d4973329ac3e948bd8c3222f2189c9af04d613c418983d09107220c1354b978eba26c218ec31d060d2e563e384c9098104ae4d688df02552e4e2a389c090a310f427f43b7876e21444d74a45910e309c41a8c3905f6274c5224b91899612ea5c7c2bb125d2e364b986bd0a552e2e4d9896310921f6a4dcc4e70c0921c66748d0503aa212c69388711a6e21e46a38b0d1ab2223c58c89b91055075668281d497130edc19c453b9366213429d4b8782c20aec4e3809104912e164d9898d10ae1f525c1c9a700822a6a5c0c7ab1a7d274e62787890f5a274a5bfc5250491113622689b096fb21344d749f1936213440c984b693832a044f889c08e432fc43908bf296f7342c4208d0c96f31884625499993321efc4d245118a220b6a5bbc8090b4215325bac7bf0d7e1dba422cdc11b3e2112346cdbb1b7a245c3464b7391462532240c481135d2dc6002826c96df26343978aae96d301bc5854b6785ca13245b2424f84c6093a5b2c0a708e52b860ca865289032b842404b638b3a2cda2d9c9ad086a16ca56ac98d15a92d86133826113791cc6398873304bd2d7e1c487b50a1d2bb62138aec96bb2be43dc826a96b71af43524b1184ca024c588491b93662ce43ea47d98a52144c3ec469593462794525891a8d1f1a3c34a85e0910f31b41658c6a85ef221c17b8a1117cd0bde17b8bfe94232fc45f98bdf14222f7254ecd211a3e0edc42889ae8d1b36ec54e8dbc8d0f1a1c346826c816b092405a824a9427284c1234b5989d2137c4814a1b8bf6286a5abc9ab09920c3c1af45658aca26ca5a9c26b0cca025c5a8c06f160a01a40634b4f9a6e370c6a38db31ab22c645744b4d979617e44d38bfb17fa278c5ee83ea8bd717ac1554b4b8576271c1544b499352168c59b492f841224ba5a3c38905b21da25a2c6170f312d0e2d48b3d9aaa355c3d58d3f1045224615e86990551165644885949677093c57c80ab0869018603089a496730edc42689ae93cb) (ReplayFast.packedGroup 6 0x273a166c2cd084e1442561c51515852f4e3d78cde8fbf1e5c3ef47278e4e1ca412f4a27944e1ef25e6c0e101be0d7a324c7e71799049e093864892db25b43e94acb842e2b2a30ec9a90b4618725e8c1590ff52f3e2c4867b0c991a9635c86a482df0ca44d4826d0b2e05ba5e6c91511f92f1e3f288370ffd2f1616982b5055d29c635a891714e12f0e1c482a6900b2454402481b97ba206c4d44bb791be22e2090c12109052eae10c873705760aa24f4ccf7135a26ac67087af13d12ea617586fc96ff23143254ad385d61be240dc415103528261048a80940f276c13584079a9e101c6a8481b8c4e28e42d24713940e2822363cd4f1aa2276c569866085db175c40d42eb8e261c64136417398821b1c621417185d605c40b982ec94af1a8c353859714ae19ba5bcc1550ff52cae146826c964f05843af4a039406120a08dc11b0c912c464868913137d293e4d6843b149e200a57ac72910352b8641b826c959f211c46b88b8954f178c69648459b5a36c44224827904e1702522c8c5108e291254ec4e313bd291630c88db117121c642388db16651d7e294846a8c2b2a743af88708bff2a743af8a448b4b18542ff85a494ff18542ff8a7e90571d7c41547df953a1f7a177c5ff0c2a0bba43bca9d10ed172e54e85ca834317fc0d047718bfe18543b8460b8bfe185430544158bfe105253ac5ff0c2a2a9a1f4c5ff0c2a0fa21edc5ff07b504462ff81108c4f185431343f18c2a17fc1f848338c2a20ca005c6150016305c61545918ebe16422e0c75f0b81299e54e8d2494a7185460a4a2d8c2a3042514ca9d1a4d289e1b38055018619924e5c9ab13960d9a50ec6bd11f528064d688e30b3e15320e9ca0108fa09b40e9880e94331fb448245059366141450c84fc9397108c4e549a18ee62682501c42306bd11be0ab87fa86f3058428a846a819b11ac066846e8617185454e85ff06161f7c3c4837892fb1d7c4148a52926318846164929808203ca48ccc4d18321d1a484c3b3123523be30a85ff082a189c52483e884e709cc4de47778eee0ea2461c9a7008222b21aeca2d06b922b64d381571103135c0d743d182b22dfa1dbc3b7109a0f4243ac6af09fd03064d288df11d101de03b805b01810eb621783ac907717d427f412b828604aa409c9ab09ae0d723e7c9b3109a2c9a3cac16116fd1e2667a882d19ed1d7e703897d1c1107ae61d878883d307a40f5810e8e3f24cc3dd87988e23144c4d9852911de29f43e846c784f609dc135468b842e20ea30acc07043230222f6c44d15c1179e2398a0308dd164e33287bc8ad3138c26c8b6086ab024c3de40a3807e0e445104029805226cc4d880a30a660d52280cae91b6513fe403880904bd0d564d985470ac90cb6021835e8423108451341e589e20f32096c4210f9d028618c82e48057065c4984029935600a426489b0805307940e381c3065a1cac0e180a3042207240f280290056098c050815f0a4a092c04889ab13620cfc1aa898f136215e413f812c865b26b449487d70af104b6372894481431b1c19689a301360af43de402b93621cac0f281c9014608440e180050056149450186c70c2a268c45182bd14ce059a015c02913621cac0f281c9014608440e18005025a0d5439d898f135626c419f8211000a00ac5a9826b09fe025c4d8821109d228743f881a705061f1c05083b50ff113fe35f852a825b1b1c30a89a311460af40964431918a22021aac9ab063200a44a38df31b96263c2808ce101460844603872b183220cc31081e51a42071c68681c90386382408581070bc236b43f088130fae02744568cf7122a35846cf846902c2269c5e486350f920be438f82f7182230546138c21106a30ec3c482fb18c620fc1ee88690f52340c3458d170c4e349c38d88751896317c1d48ce919fe10c469f875f11110d3e3ca86ea825b1c440b3402b93560c6419f805517560e442108a21134600fc4d3812d124a252c015412d8d7e14ac27482e680531cac0f281c9014608440e187d3005202743f289ad136213fc28a8211000a1b1c30a89a3114604b45888167935609ac01e8aee825b057c567402983ca1f4c4d589150052011422389b0805326c40f287d30146042c0e481c3065a04b4363872b06aa14cc2f385930bda26bc30a88c31146026c48a851513560844223880d08e205642a3859b077e11e40838515122a11c40ac8163121200a2015c52b02ce097a014c9cf096e10f4014827f069e26ac4d18037123212dc2b4802b059603d2022c3191451010e0218045134d021605683b50109291e2e9899308961a62514c51308e5207e11f8699087a207a0f2c72b03c9272e022864a936b136408748a986320d9a3e7c03d06d107964d880a303ca22a439c89a30aba252c59f87370bfe042c08385e1039235440e38d0d18ae33dc1088c07183220cc31a86cd05ee3054612883505f61f247048dad134a2d545428ce1034220fc5fd88691822308461d878918c60f743e7494b8c46202457a49458f8e2a7c25b47cf9b96252c6f98d6119c21ea46818d171b3e1f3a454c9a7135621344d780a30576269c26881610422001434e88a903260142494c9ad124a1f9440485a1087522a6332826b012e09420f2c9ab109a26bc2108ba8838f071c0f2809c901b111c28a8538839307240fd809c8de310845d4468b9ac2)))) (q (q (ReplayFast.packedGroup 6 0x23144c784b1159e0b3c3118bab09962c9c24387da886f10dc2b086231356201c25884d10af22c9c59844b1869a25a44d5445b931a1cdc4ba8a8b0fa2113459384cb13610fbe4d889a70586064c4d5816115a107764d389b1044e07741f784a91366263c62e43ef936207746e584a9096212ac1138df3136613a469f8bcb05f22f745f389a9185a0bdc4d38c570a96358422d89b103ba152c25484ab044e26cc4d384df135a0fbc4d188c50672187c3118b27090e297222dcdad0d7e25cc6cf8b2714ba2cc44788579057605842f3846b00a206d40578525140e34b422d89a314f218d408a8809022e0fac4d68cf71356338437e8a2d0f5e1c6437485fe88b7269c15d8ad113550fbe4d881dd0952269c4d58161170507764d882271366269c0ee84cb131a31720ffc9030a56265413641dd97960be45ee8be718b618d41f58a2d185a0bdc6138c3913a6002c41a8c5711060fd44d389b10326268c1f78dcb044e26cc4b98dad1be634fc6b088c51356338426887a91b3e0aec5558161036e077451889ad069a24cc4d241dd896e2d2c3e382190e562eac02f83d9185e1ef43ca824901ae07740558d2d0a46116c0ff86149697058415d84d1032626cc25b88ab08921f1c3ed8b4b138e017c2948963049131764d9873712e61f2c3e8844d164d316e4d889a7135613440b08b8287df269c4d883ef09be26b44d58969069a31744d58343068a269c26881930082316a62ec9a3118a24cc4d24c5b915e31664e38890927f24fc4eb43ef9362089c4d98737147e269c4c684cb164e297453e87d08007000c0b943c587de0f1262ac48715a9089e4d3844709960de2112c227044a2c72629c8c5126508a6115822898a3168c0a14c49822a045c59b43a9820a0ea2215cd550855311e1d9897e82a305540a8412b935a26a44d287bb11be04aa5a6c9a90f762d3261ec8ff1a0530ce6ab842a986310745b042f185e226a2114c22908f105c6059817096f3063c5bc4bb78a320ecc2cd49338c322eda178c93304be16843da82f094331afc295441392e228621f1c3e308252db627f89ac91fb1ad447e483b934a20ec4eb4b6b822a045c1784a5b94b62f6a343cb6d0d0e2daa062c0c51379303e08883ea980f345c5294bfd986634ca5c3c5190132093209fcb6d027e2daa2bdc9a50b461efc2bd49df831230f2379c82516851bae60c8c210e36303a1d1cd491ab10e7660c860b069e24c4375427196c20e8c1ce426f84e209bc4ef44818212040c24042739882310c379827295ef301c5f84a298d32269443889a2888b00540068b8682d71114109816a907b00440078af687eb20f41fa42fb85f60fd241fc83d107d164617d883e87df16441f743e38b220f8a43bca2910ed2f3e5148d3894a728a469b436d86da294a17bc2f714a50f7663283dc945b2ff451645ff801617fa0e9c1d3135d186e30d89a4939f083c4e7481f9392207a4a2c9451361141628289b297672f3c4d140a3814626aa108c2111355073e0e789b2971f2ecc4d84b7796ee26b25b7c63116dd2bd6226854b0979176642785d8954f175457a4919954e2a0a0eec1dd123118566dd8614826f2db45b58c31026d2c465888dbc94eb06245c746eb94ea1baa4e5c9cb1345311604b80c6967b2cf46dd4c3f921a36f24becb0d1ab225f25a7c7b50e4a1e624e5c9cb06c5295e6258776938735244e1439d873a1992415c88f1a2e20ac5148b4e875326940838a5685df0bbc1d445058a2610e42824c3d8576085c15749b7911e26da61bc6270e352d362ce865a81f71a1c07d49d192f617ec3df86bf14a11fd60da89d10fe9299e5a68a2c91873454533418d934e0b0c0c688c2986733a46094bef8f5a312a1b4c37106d127a64f48bee86ef2db45b58377026d234e45f88d31175295652a82de8dd336ec6de85e1094612843744c31800a1a1a57dcafb055130be59f89a31796269c4d28b55150a1692353c6a704d9018e03180f49857103c6d94c298086192a60fcce1135626b467b87af0fbd2b866858d0d16f62b8260ec7e9151d306e2cc8ab2982f242c50b41218242192a55dcbcb134e26a45ef89e318110e0e34c8382905b299c4168aba982b00d44d14c1399fe302a608c9c70565303e48c86211895100e6a78d510806102c4de4881934e0104440468b8d1626ca47acbdf039a2f7209cc1390275220e63183dc83ff269c0ff88f5140d103620688828c371c4c351861a97f72fec5164ab187162ac2606cb610499301e36b8bf28bb317646034c0b9a26299a3fbc0410fed0dde150868686e70dcc1bb877a873b0e745b04c0987d6189a603c729147507fe6a78d51140e102c20181fe914f229c3464b3d967a36f2602c627184518565ed8614980708244104c018c4e1d1a5ffcd4f1aa2276c44147c38d6e245c30345c18f8617024e7c533139d2fe66758cfe9107229c4414bf79a862fd66898bef94ce34ca5f6c5970df12fae08e817a97d3269c15d8189036d2f964d6831f07160e125f1c173000a2bca48ccc2312312aae4d382bb15552f8601c81ae923330b452d8c3512312f6e62f83a897b3189c6118c3492fb2c644478ae91b66370c2c5897c97af148c4de430786460c1a589c9e914cd273e58789ce82f705ec58949b7936e20aa59ec4a1094609aa553cd351a862cf45538d5497ab00dc0184511887a) (q (ReplayFast.packedGroup 6 0x2cb44d94c8d803a00640fa48cb8046007c0fa48af808222ba0dac471119606d23f7c38700961fba5aec16105762b2c5ae46ef936625cc3774c8b82c2135c31e4c85990a26ca644c4c900a9321e26489ec990b15e42bf4c83936213244a2413b827626ba62dcc5b1365206e40d8c088ceb19d44d94c81935e0c64316431d869a2e5c4cd430986120c7263fc52506220f023cac091041a0922313c1610a4a284c3ca41ed9682268c5aa89a50c4e29fc5f88bf3066e07b409b49f98576028c5a948cb80a227e21b0c04306c1123e4d78319119504ee18683ca827304ec09c8133091d09ee13d87bc8497025c1254c7d938e0f6263dc63118f3237c06e46af934e13443574b7396e6299a0cdc9b10336116425a4c7793621324223899a95472ce44268aa280f3263403c4313935e108401e8312915326ac26488a890830d3419f893313591a7610482bb0d3906661c98841135905a6104819902b205a263acbfb0f92299a639c195096d31c622b845909f20e0a604cbdd1352269c5e487c9181131be10b851901492ed62748bb494771cec51d4c6d8a7a097a635c9b30e5625cc24444758e7a11d25f7cbef17b531a66ab85a898cf228c19c4b6786322d9a4e5c53b135915ae46a89be874f04842b5439f8ef6272a138c26304ca09c41cf83a704d531964268b3295cb228c4d784f1094a0f4c3878ae4872b0e545b047d7890e097c2ae87d680f321343e6407180e201e2534c4e7067e29a2334c9af109a19a2631c4cb110d318603986a085af139c16b4ac78f6e2942248c339158e2b5a1e0c161092103ce1e083c701e527c64d8854713e124a646288c7125226aa58ac23f0aa62b8e0ce8b14894b26bc57183cc80f326bc03c8ae309492dce36689a917be2f9c5b94c3b984230ec4e9492993460b0c49445d19346177c4628482894b01e403883cc81b7036406d80af04d6129414685d083db1c340f689a887ab0c641ea4c5f8a8e2cc25f7c6350d9a2f9c5fd8c2307e22fbc1774b11962236ea62ec8e30be222223fac7f5134d2dee22684470fb528c60468ac4870b26c421f84e109790dfe4d6837f14620e123fcc00d087207f604887f883eb2fc45f981fd134e1f244d481f516f52ae64d987371571316e39b87d4970b26cc4b88b84989708545444ac184322a22515c9a7059228aa498cac113551d564b985ef0edd09e63aa82788eef0ce445d88070c6d0bbe31a86cd17ce2fec1f586270dd6306430582ef12621dda61fcad9026d03f604680fc985f147429f464191aa1902609ca6516a1255e3dd8956958b05845624b6582b2197a5adcc1f1045119e5b2846a84ef121c5ad40cf88ce033c32f424782be09dc123489b8126226a5d8c7b70e6e2d125d5c6a316051c0e1c587029707172c43c499f8bae2c0a2a0c38f0ef50b362a082cc84df0e2c1c8826e873319941cc8b6084eb0b4c4cf426f84ea09ba381c31f070d19be4fa87028aef026c2bb414d829a19ba57bc6bd0e5914ee57b89b3170611344c687ca8a6b26cc397898d0a750eb629a83ac975326cc3978b9192c619d25a8c66516a209aa3c9c20b0f252e0e0cf863913552d163d08b4496f707b4135497d84c609940b3487f8b522fdc6aa41d599d207546828a531096351c43b887f12f929be46f84ff01b90b5e0c58b9084f30b5c4df41a3834629ba13ac27904ea09aa5b9c4d514922fea5b5cdcb0b152d8e2fd847d0fce25ec4444b5181262d425a5c17702fa1d92267c18b17610b3626782cc89ab17e45fd84d51459214610785150f26214258fc7b705fd2146299885095ef111c2a384e7161213ca545c15f0cbe02c42384a6584c6299253ccc3f1b75014e029839105cd29be0cd823e94cb057c32f4855817e199233ac7d114fa19d241bccf5135a21a442a8d0b1a1a2dec68188370f522bcc51fcc4b07b924064828a651201035606a89b08ed32be413542278bf61da206ac227136226cc42689a713660354265898d18b920ee4d9898d0f9d13a627489b081ab035411389b0895f006c00c801d0075077668b887681ab26cc4b989a703ba062442689b109ce26b441d84a9095e12ac2a58b270fa62cc447888f304321cec2bc87f709fe29e40df89a314de2dcc06a4a07869e1eb41ce4771873a1dc43d6834e864316641908ab292d306fc153483b9362269c26581dd03120aec3fb8161037e06bc1ec85bb042a084c01387c7163e27f23fbc9a7099617fe4d382bb0bfd1abe3fb89a68c932d8c4d446158a8e21344d941ff8ec607fc3b541dd9362077430a8547109a111c345457d92e626a435f857d150e04740ffc14503fd18560ee884d136517fe0b081b489fb27342048af6825726b44d487b5134a18c42d186af107604aa240c9a70996058454d445b8a2a085c27e4437936211e44f843ef935a33dc3d78c1283bb07744d489a707de26c44bd86bf044e13a44d9845b0326132c4d58437131e12ac5938b310fa61cec24382bb02c2179c56881b50c7a19244d188c514f2120408a8117175110de4d38193086e269c2658193136626a435f897b069a06144fe844905762aac5a589c7055e15e41c48b6a886f10dc4d182c302c222022b0c9b30e562e2a21bca4513490fbe1f789b3044e26c21f7c3ef03ba10dc11389b0886f26c44d18975118a269c26f8a3f135a235c21b89ad134e064c4d1856312ea) (ReplayFast.packedGroup 6 0x56c4668be880e326bc582809700e2031a09dc9af0132146409d4043889a2e1200bc017008626cc22389b080cf0e2c1c88b528087010c319829d01a2019c02f89a3134a263442b88db10e222dc4d588a319010a8e6dd868d08be2be214ec9a50086215c4c680170c66236c59a88b7069a228c4d8844908961f1c5148027156e26ba021c0170086111c4d84287934e01460b080508087010c39b89b2849f057c12741e586360c6418a86690ed107564d38161110106de360872c805b269c26b802c808726ac15182a5002e26c4224844b0d3226945aa8abd167e1b344d18a85034231d417b8c27001620d40218447136626346b0843f1b5a37cc6e58d3f053a0a1c67081b712ae26a45ef83e11332308c4d681eb00f220fc4d7831903aa26c422389b3133226b403c89af063226342258a3d089a07944d88999135a0a14033805f040215cc57b84fe83cb1f1c23c827f004e0d7c5d08af70ab9075637583dd0f521294033805f088a09240f28bc908be32341778d9f1b760752252c3191362111c4d9898d12ae26a44cc89ad089628f43e38479004e0d7c5d0886110be24b45d8402d805a269a0dbc017147a111c22682a3053a0a1c4d388fd0bfe0584033805f00a2094c12480ab0a6a05064d784f10949010e4d8844713662634400403f8e2e11ca00bc9a51356281400b833f1361005e4d68503135628141a68633131a237c63d89bb116a2ce44518017136211e402f8c80805b239c46884f1007e050200bc9ad11be18cc502834d0a0626344dd885f005a0a94151829d050e26b41458aa1135626c400b8c7b135e20bc550892d0bd9005e4568043002e004c4d381df02ae06dc0dd84b48087010c4674503854a0a74281851513652b1e58b89a8940714a428a8674929313a425e482f8f3a20bc1e848cf929226a2220c5130881206e26488ce8983132427384c090230d9c211881083b3206c5014089815e02240ec481193560d8c021877b102129ae4ab89a894a3121c4e44a0585460a9447789aa94032e9c4d541e3807e078a4eecaf9036923be58d89b087c32f7c4d489a3167e2a144774143934a1eec318893e814726ac268833f014504a60a183e1025209b2352c6d10d4926e64d785290632282a4b5c33f12d626b24ccc33f137125ae1a689ba8aab13242aa477791461dda4a7c30f078123f64d384d10f8e05845f041d5935e34bc2f181d48de31bc44d748af961e08fc21e8531861e0c1a220c531088120c645789a6832f065c1a28a04828b1dac0a28762900314a42928515135e213433a47c59352165c384845c8e2f245c47e46e1958e2f0c52846438be62234444463b85ee1b3444241db81a600dc57141d9935207644ee81da818b13244d8405b80b6030c37080c48c030cdc59581f48bdb1cdc580459f8136282a1c2c8571391032e10187c51255031606580c4858f0b1c16d41e5814a07921b0c09918dd0cbe15d8c1085c7136c27289bc83bf08fc3e3846e82bb077c0ae81b883c318c44d241a9869a26ac26880410179049642b88d7101229ac45c8a6b135620243f688d711460cbc4c789b1024a13240d4832f1356049422689b1033e18e43f6898f096a13a44048a01134906a64d485a1124a153419f85ed06c105fe4658a94824b05fc4d382e311ae1fb4535812502260cbc4d8898d0352263c4d5880904fe26644d4894f19261fcc1a18c7c82ff0b8c46b87ed14d60494089832f136206a44c789ab101203b407486d11352253c3f9833f0a9a200448e8231131e26144c488d712e2215c1c287ed0c0226942fd8ab3111219ac38b81e102fe09b44df86b71222181a171c9b1099226aa092c9b1114629ac4d588090fda235c418832f131a26c44c78985131229ac4d5897110ae311419f8343136220243f688d704fe26942cf8a0105c62004300891d024a08c44d2819f0bf62acc444864303c2268c136896b0c7520c64d485a1124a0b8c2a6883100860cfc1c9892a992726941c485fb0cd53116197898f1012235c4d8819f0fda18144a7859f13490cbe53580eb01d20cba1b0c9ab0a9a20c4171839306c113e610c84f894d703b40758a25134927264b88b2d14d61f523b3c2bd138e0ac22cac5f30b2a22222e3c5c711b118ee4d286b70c7617ec335876707120864153496b93922702336c44d132518064d28c5d0be2053c33644f989f21f5222ac35908aa18044b54645889a121c18e8644815302a46224c91841229925f7c57109d212ea5e3c47918ed1a2e4d984470a8e1a2a53fc68f1621283e4d884e108a612f246ec53b1361142e4d485a3124a142a40dc47b0feb010c4d5449b84ce126a29fc9ab068a237224dc49b0a7d16964d3815d03be1fd226ec6351035092e292824a891729fc2d289a682a71374245414782a6051c3b246878216042434389a493f3269430c88db0b71252612f859d12910cb64d5833f0659199e2a386668d3b1a744fc436d86da2fc417b82f917962f245078bf290a321444d94a039406268a571c01115c509de075827687d30fa45f74bbd8a7626c216bc2d713611fe610e87f888cb1cac5de40cf88ca033a381c7031359255e30b8956963f2c7c4d244cf899e26c2029c0531359054610581508dbb2f1c4d644758dba11d251dc861147529a653489b08f27112c3c94c7598ea2dca26ac4d514cd323e04b84a4965b))) (q (q (ReplayFast.packedGroup 6 0x30640a8859118ae26c40c8825d060226cc18682bd060226cc1b887250cea26cc4b186f0839b30b448e83eb136106a661288350b2220fc61d8c570352315c0e68b54835326c44d9898d057a2d5408886cd09aa31d45b98b1717922c8c0cf804109a207845a089a50342237c51980170cd2198c4d78c7b0352058446681b8839b26c40f68c2d1872313c56c89ef1886151c08886cd09aa31d45b98b1717921ed44d28143033e267c26881370b461d4c3ab8759002e0684492866f14da2d040ff81cd15ea255a0f6c30103d91d8608886cc87d72d5408883eb131a1a2a1f5c79d16e61b4c0f08b4e861b213451b848e8603067c15e8547002e24ba12ec9a90da6269450289a883db2c5c44286cc82a330640c88a1f1072054415e81ed136626c42a38b550222005c3668baf162d05464d88209057a26945aa81110d9a13545b98b1717921efc2d189c111da2e4c2a582cf01a603444d988df13ae1f1c39586690ec205443e7830d135d07b6392879d131a18d45b981e1042106464d6830104ba0be417b819116aa044426a8a1f184e20fc61d81eb1832308c52081ed057a2d54088801713620cfc2a38baf181227c4349845708b2023440f41ed85f20bdc5aa811109aa287c41f8c27187630644d28a69136626344d28b550222135417c82f7184e287c41f8c3b18321c940f58c230c6206444d48bdf15760fac3ce81ed0bda26c40ca8a6b135e281c31c4a6993662dbc4d38041090226c2520cc2d0f5a1da2354c72501de1b64354827693a726343fcc79d0e4a084462e4565862a1dea180c25d05f20bdc62b8591143e13540888b5484bb2f2c18086cd05ee002c3fc825d135a2f242b28bcb135a1fe44d8853b135e2f240f0801706021b3417b8191099e29a44c88a0716e62c844e94565948226ca12ec9a9162e309c41a883f123a30ec6168c1904ba2dbc4d2425d802e26c44d98bc90326151c536825d0ac9299e17b8a1f8016309c41a4a078016309c41a883f123a1f1c0428c2c93a7198c5e4415d89ae057248ecc271872274a3fcc3010d9a0bdc0058bc9179626b40c88c570b2220e441a8c27162e26c40c4820905860b6415880d10f8e29a2180c11116a906461a0891d140e247436682f700160d043fc800d18ae0b0c0ed8191143e2f7403089a517ce31d46138835107e30ec60c81d513521eec3698b6f13660c0435f84e90cb5281e2c886cd05ee002c0068835184e299c0ed8b16923b04445aa4839985a002c41c88350f5a306461247f98d9a0bdc005800d179213546138835107e07ac0ed8c091845182e3058a068d77160c4d54177887e05dc2ab44938926179a209c0130ff105de0bb841286671aec199411b923a243420941198232046a637c28d167911462288ac298bb18c44d240b18162197a56fcadf135d311e4a48c4695bf0fe456f4c47920e23ec178c49308e5077e4d4892505e100ae01581de8dff26a43da86fe988b02fc2354c2f8042006415e8665012608243de49798e6225e24bfc9b3087225fa60eca05135130561a688b88cdf041c08187b50d7e19ba08fc11f0a9920b64f189a887df0fbc4168c0a815309941fe80a8971f151c1c04a37946e230e59c89b286e326344c78a091361065e4d889ab171e13440cb803906e22882352c25f0d521a923cbcc0b11861e243cb4c11869e32343908be2891f26bc210848e97731efc35c83ae927f269431585f5127d0bfe4d288db05fd2a4e11f803916290bb639d82ec94fb25ec5dc462d935e024431649839346026421082bd1525130619f819f098120ee3e389828a6b26cc29a8a7d10752fa6294851318d62d1624389b28e7b1cf43dd8b4497c3026428f4bc392ea2ec62bc87d4974f0f8c2a583c494d714ec5354117822e045422e4b7f99ee26b4425886917a61ea2571c4cb02c2092404d8a00806b08fc1a4803515c50e5e1cb839496ef11346454b49938e1b9a2e1c5970b85089e4ba822696371efc58d4b2b890e31aa2e2c5c512652c6e2d188df0ced2c5e4d48bdd0f922412587c7a50f42306462b8b059876220a3e6c6150f992c063ce879f182a269a57dc2bb15f50ba62d48b1305d12bde4468c5c8a93152445b4a419362133c5208a68959f0d345784abd803200845a94a2989e2323c13544dd89ba1d1a50bc33f00a5272e38286b5021a0424337845d124a272a472c9ad0fda24945bb4867935e0eec472484b9096219c3c48d0291d323a44d24a0f935a237c3f484ff0a9928164928b48939318d41f549bf8636203a4cfc9b109a2283a49dcc1d135924165f38bfa8f6726bc08789e0846f268c462861f133d08be11c822f046e26fa2d7c9a90f6616ba473c52514c908463da893a81ef26ac1a28210819703dc05e80ca919f2dfc4d148ad85a20b744de488189d22e3a072c0e516c230ba3c6cc8913551e2e3c5878d1161216e4628ace905f1c242e147699872313a17fc9a50f7e0bfa38ec98d15e119be369866e8e2f24b45d846018e421802186c9ab01a21a6423c830d12991bae2ea8a3a8cd310844d788a3109a22da267c4cf136118ce48e8a16899f139c19f84ce80db2134036447f889a13a423f89048ae710bc4de4503988e26ca252c98d16690a76423829d135d0f863e489a686ff01841bf42ef939226ca14ec85710b625fa08fc11f1005079e0f3871d134d056e011801f134e) (ReplayFast.packedGroup 6 0x53e38587070e7e26bc4d188c50906233c11685850b02121c0c189ef0d8a053c4fa41b781362c0a0cec02b0a96151c4d98025135e18545d489ab067e13241cf87371001065e3c8862510020e7c4d1416982c2132c42a875e804b00944d2407b935613244548a21114630a201ac85d135500964d5803509ce00ac25584a909d200942a389b3053e0a24506854b002e1cdc03d89a90c6226cc1458169155e269c0ab846f0caa1b0433a86df0ab905a65e8815904b207ca03dc0ad11b100d6012802b053e283400b89ab10ba02b43e34031847e1f1c63140258056151c4d9807b1346152c1a5829f006a005c4dc82890a4a093c5a9831f004a05a45218c65141a00c43fa8631135613240338aab09360b9c0fe88a3171105a603d89a30056283400b834b006a149414f89b90512093c5a9802500621fd4002863109d212a427389ab09362aac45187a10292275a012c34b004a26ac264836280f70d2c03d8025126101ee41e89aa806b09fc015854713660a5c506854b0e5e00d433a816900f600ac2a389b3141a2dbc51541699352139c02c82f50d8225cc3db857f060217d43a4876e80f7268c015854b0a8e26cc397803504fe18c403d85f5132d01ee4d9872f0afd00d6015854713661cbc007827f001a18c43728297141a152c00b886110be1574243807b04fe2184243855d001e003400b803504fe157442f88610e5e18c45b7871f08ea269c580816309962a6a01ac9a909ce016401a82f5036e269a03dc9a30f3e1c7c4d484e700b20bd4360872d134e2a4c4d5402b805601ec10c821f0442088c1a489b30a6a26bc37289a5032e2dbc0b489a6832f01ec110821f06920a644d484e70c0905a611f8017032d01ee03d833f135501ee015820f002e01ec0ce8013089606940b489a913a61cd44d3419d841e1cbc12a8535135e02b446c407b8056083c397898d002e067403d85110056083c397898d002e01ec4d186250aee1ed449e4511934626bc53589a4833b269c2658aab135501ee008800d033a26a45b789a48057005c104802b13460af403d89af0dca1494056809911ce2f8454f87bd07a20acc13083490b8e0b7430289b909b22d44278841b062e2a3212ac4470a66144203dc9a51356132419f820f109a00ac4d18c2f057a263410480170c6201ec39b820e80f7200464884350ef60c541878c1302ce26e401e88a3083a109c19c832f0f8e08fc54f8bd100f60acc12a865e8acb26ac1c58564873f26ac61782bd041232445a884350ac90cbe4d182bd0412023407e87bd008e15a417341e589d227b2015c02b135e0e7c0f2832e873f14ec4d441e5805626bc107898d134a189456782d905020a4430981e505220a044d584c90c520a1a0f2c629135613244c6862500da23145678209134e07543fb8161035e1fd40f288010f061e3c30b89a913ca19342b7809b0f7a164c13280050dae1a8c35a86fe83cb26ac0ea8625118a13244d38161035e1fd44f287f70f7608241278ae316762be412481e50cba1b5c04d839f0f0a1bea197c20f0412005c19782bb0c52269a197c2b3032618a44d3402b80560cfc4d5402b8dca005c10480ad153e269401588ab135500ae3728017041202b42bb8525041e263419789ab099200ac39e855d04fe2512197c99f041e263455c402b89922a7c10489a71556300c0158255065d15de3728017041202b454f89a909ce18120fec14115ca15da056c0ad076a07f242ac5291042215429c436393560e2c18a836293df26bc0eb89ef12be16f24f7c1c90386203a4ebc9a90f761b4c0b749b9834e00ca4cfc223171d266621f84df067e321a07ec9a3057a03f2262c1630a260282138c4c504e226aa107c9b3041e0d02497c51d17ad247621f85e685af113416b45f98bf22fec5168a11139106760ce82bd125d23fe1a781f5180123364b98bb0915f30dc5d18777110b18843074877934a2d54542841490a72fec52480e48d5f300452486cc813f1abc04f8ad08dbf26a436f8b4c8737005c1594395872a0e6c332439991062dfa1cac3950731183e6168c0088e30d3419f89ad11ae047a236c9bd16c2183a032c471144611b2031c06500c503960728bfb145a284460748338ec22f9c5168b171796303a416c635180a2f2c3e4882d17910646419819083431d840d0484b9a32294a41dcd19179d20e668c8876903f345c5e7481b91fe212a3e7c8ff1a091ea63d4884a8f9b1ea468243dd989a0f723bbcc4d17b50db61b68c248eb30db4613400b86da002a17bc2f718491d1e17b8c268e370bdc005448b89161c6a366c48b0e8d18d62458c228bf318d42fc41118c6a1b32072c1110bf1036606c80e48eaf28a44d741ed83da26c20bbc44d02ed1cf636c873c8ea72f0c4d9472794a226ca352c7270d491cd641d89b08cdf04045074669887e206a331cbc7136118ee4c887768aa7154c4574629931a2c8a199c8f3066514de30c8b1a8a6326443e644f9803e2af226ac9631371126e55889aa867b0cf42984441876611021f5c99913610e1628e849a868314dc4d941db8682076a1b8c385136509de39c8276861b2e644d942ed90a60bb2180c5f50e6a18a212ec44d09f107b60cf88aa839b33840a84191906a06420d4c7c71639064658282fa82a305444d889a7008212020a8c63b0322002c0d48c1902a2164441f8c57039a)) (q (ReplayFast.packedGroup 6 0x269227dc4c9135513be34589b088eb13244d544179b5a34fc48c88230b52368c6d889f30b1613341f185c10abe36fc4228dbb1b7a11d420b44a993421d52252c46f0dd1053e0a7834e89331a4c25a44718b520f4c2384357866e1c841ab44839a7e120a248c7790ed5120e44e80511a8d11fe69f887d10f2351c2f18d2d0291014640f8051107511d648b84a30d8d10366a78d5107a611bc206447198162a0a1f7cceb19fe0fba108cc430efe3102011c02300420842237c103020a0882236c10b021a08821e9c019003608421adcce102910d5e5b881f486a71154331430b8fda11c2162c8cb026d044e089899a839f073c61a42b78d0619c20cbc9a717920cdc0cb42a5936625c45c54297986e0bc2122cdad04421a3441542298f2e34ca112cbe710a5073e31a8a491809059622388ee822b2684236411388fe1fca045c9ab083a1e7c0308625136205944d9872f033e26343cc81130dda089414b82a50116045446f89a4822b05943cf841d13661cbc312898d0f32044c29a89af13560c644d88061033e1bb41128297054a022c1448115084608a459c855d039e1b64016422993662634397857f0baa28ec4d2408b93661cbc29a89af131a26b4273833f01060b9c029843512e61b9411489af16721574430828b0db22fa44d3814101162a4a114c7d5089a18e2112c79f083a05944d9872f0c4a26343cc85351362067c4d583eb135a089446f89a4844b26bc18c89b312e61bb4089898d033e189403086451572246c3ec855d0db2269c08a842307a60fdc1fd802d11a20a0416282b705c613ba08ac1151169073e2d8824507a505960b289b111ba26b403c868a82cb26c42a3835302ca16644d24165935e0ecc4d5822906ae089408981cf06a6189420e816511be26920b2c973131a1c9432281ff02ca15741854357936226ac0cf84e9088e12d2112c9af076610743cf87250c4a26ac3cc898d0451073e0e785471361073e4d589b1039e26bc0ca8224839f26c41ab89af0e5e08640e74357935e189420e879f0f32088c4c681ce86a726ac4d889ad067e139c030819f0a8e005c279819b0fe6115c173835706b60d4c4338b1488db176c136445d981620ea22ac9af0842023c1cf414999d20522229cc05186d08a64d88c770452169a0a4c7cf0291110e24387ca883b1edc4d243cd9362114c3ad43cb9362111c4fd403193560c6429f803087032e8c5fe4115822a206419c881510c225cc2ae848714390896223822507010eae4d783190a260f4a1cfc9af0632144c1e54379802e315a185c9b10a8e111c18e88b082ff1b341a78ce113561f7c0bf830a86c714941ea43598f7623a21a4c84d12b10cbe616872b13a90c1634785e10d2e2c4217acc0714b2212a178c62117450b9660c88ae85730fbc4d542b1889a2e12156c7ab1a7e350a0c7c3d313c20f344d1809b08461e7c325400f9362004c007818f0e6908e64d384cb0b4908c65208c19187508ae67487cc83470ecc333411f84562a7a080cceb0e8503164d680ed01e204043eb831b0aba0314000811f18ba263462a8339114621ac0d189ad01da03c408087d70636157408f8c5518ba263419c886b0a52228c50582ad12e623c43f485471356111c43582390a520c6c26482e5129211cc48086cb1226090422a41a390ce068a08fc9a5135a151c08f8447018a067c08080ed0aba03c44d584c912921f5c18d8807000219bc0308231088e13242a3883d060a2b0c448423198a6268a08fc9ab088e151c06282ad033e26bc28a8973135a03b407881010fae0c6c403855d11e21fa45b384c908e6311c4a487c30d961b0435f8901121a12644d2866f023e018427282e105e9047e4d783b3063626b446f8a4f023e0eac1ac87dd0a2e210c11889331172268c167842105720b1c3d942ad9356031427084530a8e067c25a40c585620ab44d488f112e626ac35f89ad124a1fa4483831b08a6145406282f0856326b407680f102021f5a156c9a9135a1fa44788925050d0a662658378850f25cc2c74259876a2e7a12ac8a3117108b61588a0d0559062e4d3818b09a2243a110cae113561ebc4d64211974a26aa107c1dd00a220e20fec19f1352255c0c989a683e717e458b8bca836f08fc22181590c7906763e48197981e30020b4cbdd1065053e3008c008293301c42580518f1233fa019c2d901a213ea015c631094900964d382bb00a100760158a0d051226ac2648149050e00ac506801713560cfc0a480330722007400d80190992151c01289af0c2a152c5d4829f052e0a242a185450a7626a4369814f004a26bc015853b1352151c31489b2829f268c4d2803d02ce1dec31887bb114610741878339065e1f1c11f8bd102b21b045f7806105ce13a426c86ff16c211b438689ea829326ac264833f0056151c01289af0c2a152c5d489b3053e065c0ce89a30a6229dc0b4802b004a26bc30a854b033a268c53b854713662ea44d5833f0992065c036871d118a14c414f8289141a150c2a287830f0e1e3c4cc8149135e268c462833f0a7626a40a78061134a2f9432e81b70b25053e4e5845d0e12053c04d85dd03e505264d387f702c206bc3fa88cf0292026c3de8593072e001418f8be5092201844d482eb08b905a633a8801041e05a460184ab03f9083e4d3853b0f4208444d441fd8e0619920f9cb710b25) (ReplayFast.packedGroup 6 0x162c30c88df096222e2198c5ad134e26944d188c50c321a544d688df0b1626a42d1843f109a1efc17689ab09922104639892510ea0cc230ac3890c390fb658c8d9f10f62a941f684cc84432bdc11042658bba3212125cdbb0d1a117c132824a8a4f269c2e38c8a8a2f269c28b8c7f0a4d162e2a588df18c90eee17684fe87730ee41dd8a9e89fb30044e6834e87df0fbc605834f08de11b4579429789fa162c14b8a3903b500fe4b887ed124a05dc01f45e98e7615e42eec7e9090e176e49282868bab33a46cf8d3f08fe120c2f18d43161a2c6455284cc8b9315bc1f8458b85e213f228bc525134e132c0b08c7f03260aec2228025035e009c3e38bbb138e11ac3dc8af914c513366cf8da30a2e27cc2c583f1099a2e9a2d6c9b1135626bc2d689a71916171e4d384c90a4a2aac22287c68b5b26b44d285a993521afc49285a30f7e15c22c9c975124a1fb435f8487120d149e2928209088a2bea289c5e306a513f66168c35174613f445741f3822207ca286c94b0d49130e4d988571735105e4d9897510921f4213ac2750b590b7e69f85e305bd0d264b1872b12e60d22201c08f09a904b61c8812c87ab17345a3432187e22e9a185cce908fe120c29a42df90f2164a03fc84700fd088e6dd8dbd14f21ba44898320833706fc25a413f935600ac4d88547027e06b419f89670d260344625413f9362151c63b802b13620c2c0cd884d039a33d44d2819f0a8e085c153838904461cac2f4813d044221a44d6897316aa0b4c17085271b9616a462b834d068a0d0c5178c531ac22d046cf8447096a252426181bf038a23d416f8bf1044a34fc67087471482220c2f281dd027e0ecc21085130472043c04c83d4827f34b460384af161a04fc2848bd1087904fe223854715da143469f8dad185a315c201813f138a105458c8c050a02296c44a8ce919fe302c20b87df0ee22f245bc83828a1b1434163419b805626c40cf8547042e0a9c16982e1135e0ecc4d885470336144c18c823909b61eca185c68b13610b7e46f88470bf601fc16f830b0fc5170646d8a1a85bf17ec4bd82de8b63236c4238b6280ff25ec03f44f38a8e13ca2d4c76116a9115622a85f8856f17bc15b42df8d6e0b7c10c86e08447088c5c945a797fe2712293c9b1097f067c1e6407f8fda235c321402b80fe00ac5de89ac805701fc00c8847005626cc4c68ba8805726c42a389ab00fe26c44d284bf088e0c7400c802b18ee0d1442844bf8032211c29d85471356111c18e819f003217ec3db872511b613244dd898b097e149a2c9cb0d0b25169628983d4897f261c4c88949097d01fe00c807f10ae26bc4c6872f0e2226ac18c842113620ac42648c5d068e2b2404a8a0a8a43178c43d83a307da14821a9c87b074614d20cdc19b06a501fe4d989af076626cc4d88547136626c44d785a700fe26aa22aca49120901fe4d78513014201fc22a86628b33350c2378bf480e7039452480728b272714290458f87e20f8a266c4cd0aef225428885ab1b5915be552858b1b4627ca277cda309dd15a667087a88abf12bc6a18b0d091614864478b19084a14041e28dc30a4114d65868b19111e14042128dc307c614862c583f0881f103c4494517881e36d2288cae9112513be5748db4898f35246ad44af9a8e21f2245cd471ab5110e38d88348017002c41a44259be6172220ecdf310510fc66f98826872f37d42e443959bea209a1acc98d13650d2e22189b281c723344d940d981c60362038c06900de01c2158c44705610c161ac89a485130e5c1ca427781e219ba122c12107e108e62a18424841b0d2c4dc40ad841a02b20f0c9991361076e090848a835b00340ed41a181de09da0c7c195127104862fc8634810f021c11f407383422fea01dc5cb10f500b653f86910609006620e89b1087e131c00c89af12c61074226884d15a9007e4d5831901ed006626380190d5210744d884470f3a11344c68ab910c2217c55f892d0bda269200cc9a700320b0c263872f09de14d44c689b1083a11340cf8c6b12e614a4484844915be005c51e8239095e00ec27889e108c62aa43e389c7010d00665e582f90e3617e43a388351346022c3cf84c70e5e13bc29a841d089a26346f989a703c2278c2f18c6b12e62ae42948d9f1212218442f8017134a1edc38f8dcb17be272460281eb13560c6400c84ef098e26344d5831913620784397841d089a25cc4848c6b0a5214d40cf8289005a063c3fa81ac8033133c4d688df0cee338441f8d6114ea33d43d689a31a5e36b469f8c2d027a30d41108a3f106e17942e58c0710f2351c6ac83ed048a2c6400c801f00e62ba40a08423136e026c09085e089df107422389b0898f26c420e8447136510ee4d687ff14e610ea261c4c309b612f21d5c10f075511d642688bc884b131c2908425058d107620e85110de226aa20ec55f1346145c2778511135e1cbc4d8898d0c4a0c7420e871108ea22cc4d588a3063211ac1208a0a8abf268c28b84ef0d5214444d7872f1362152c31284750abe26b44d583190ad20d3453988090aba1c4419c8aeb0d421c3c505456989de145c4d189b10abe26b42a5841d1376269220ec6250e5e218442f89530839157e4d8819f09ce21744d54517934e14444d78c8b13550eae20c83aa8a2313bc397853509de21344c689b10a8e0c7429d89ad1376))))) (q (q (q (ReplayFast.packedGroup 6 0x30b46b08dad1b3e30845ee86430c4a22bc6748b1300a2372c2eb85d51b7636f469a84a1183e0d3c00184fc80cf26a401389a50f7e268c30c8611000e26c44d5852709920c64132833f0d7e25cc2928aad18e6079423381630c92047419481a10c7e121c0bd825f0fc20a342f7852b159215d452588a308bd00fe128825e804f001c4d88265183207cc6108bdd1352268c28b8643004e1f24457862918ad009e4d189a904ca26c400389a500ce009c6e588db10ae044460c82f703e630ec2218ce1107e145c3e48c2117ba190c61b83dd0f5226ac19f8a3d088e18641048d611b5a14946cf8ce90f9e083c01f82cb0f421e9c27c824f18ae10d40e388a900a22bac4c480bf16aa268c54289a90f92099460c8bdd167e34cc69a8d2f07862f24305856e807f09944d8803f003a315a01fc9a304ca001c10489a50c32019c4d88a3d13560cfc0568b3f0222306417b81f31876110c670883f1352145c3e48c2117ba190c61b83dd0f5233a43e7820f004e372c18c8447150a35846d685251b3e071c02885131a6634d469788c5148a0f0c5d986951792092c46d885712e20ccc01f87e30bee13fa125cc1f073a2d5205fc513049600b42f889f8804f044460c82f703e630ec2218ce1107e26a44d182651362001c28b87c918422f74033844b0c8630dc1ee87a913560c6419f8a3d088e269430c82091ac236b46cf801d18ae22bc67487cf041e372c0e3830b017e02b4051878d07222f240138a20838f16a458940ad93560c646dd8dbd0496128c48a8917020614aa033c2651362001c104852513560cfc2648aad02b2019c16584f906062b2420c88ef13da069c27184d916c21ef404888d880cf001c4d889ab155a058c18c84c90bce149423389a904ca0cfc0f289a318e6322c5e489a50c32082434f80ad049a25c40e388ab13da0a0c27184d909f2019c1818ac900f6106404d8c0c849b2cfc0888c1905ee07cc61d844319c220fc4d489a304ca26c400385170f9230845ee89c9186e0f743d48379115e33a43e7820f13561ebc4d28a851ac2267c5aa860b0e86302c2b78ce119d21f3c69a8dcb0ba902b600389b104ca26ac26486e5015a2a7c329402799c233a43e789ab0832268c28b87a118ae0b2c18187af150a08246b085251b3e306459f899f16aa182c3a18c0b0ad6009c46c80910a3e0934130856d0d92183445683ac8adb372c18543ad89c60eb22b5c56d034e15aa2b7c5a9183d15ae05688d8838f29c429581c38392070c0e3452b935609b4351828d086a2042198c6230661145e00e851688bf268c351826d0296194205acdbb0c1a117c05a42998be216e20d5c649090d03560b0852500622adc0d58794817f31bc12540079362001c345405f888e269c14c880d017e132c0b08515042e064c15d89dc800f26ac13288991352017c4d789b11346001c4d280d5089a23c44388a4512820d342b784870da226ac26489ed09d2192206ac9a91346017c4d289af000e1eac69689b104ca30641768d61148a23143148619069a372c62b869513560354230c11105ee07cc0c885a91876220c5bf85cb19ee26a43df86bf12e236b43e48d9f18422f744d58ce10f5e13242f28287180e1f145f585e111020d4c5e48d33139222bc58943318c3e121a143c6d1031e09463f58286800f017c4d789b104ca268c46289a505da186434a80071356035619f8250800f26ac02f89a5135e268c46286190d2a16a417689a90f7e35846e586bf12e6213413289b101aa315c60c833f0992001c696811105ee07cc0c88c3b11062dfc2e58cf71a7e26a43e489af18422f740c98bc9139222bc1ad8c3d095e0cc2003c8ab0fe6184c5ac8009143215c45f585970da209b40c2891102fa242c40b88b9000e26142b54251888e26a43df86bf12e613245da8c73035f19242438bea81ab26a431489a280bf26c413289a700be10fc4c9405f84ca26c44d789a70996064c33687f702c20aec0d789a3134a186402f89730e6e263458486ad088e12da02fc9a900be231435f89730f7e264c06a833f135503564d384cb02c206bc3fa89e51352184c3f9852b1206193406a82eb03fe09b423086f904322d2c32b8ae280bf0aec0c98161041217ac1ec802704ae094402f87348c9b26a438c8bec838f1f9c0e388048c97256c4b646478b621a8a322c73917710bd660382f500460f4c0b98ba28c4b2cfc31289a28547178415182cb1765190e59f88771345126e25087568787082429282bb0c4e1a741e1849a8c7b149447544fd98321ba42f08c8d09f918d660c89db080e18d447f433199c22c4c67483308c6b084456c86c6866336b469f8d9f0661099613289b30c6a151c4d8463584ca26cc10b8341136118964d28b55150a1372310ccf5135a220c2f2835b180e2e8c1088a9487bb28fc44283dc8663120c6998d430661175e69f8483095e14d22d6c9a9124a1afc2b843bb909a0eec629456f8bae2162258c9a9124a27fa132c26513610cc65868b190a02225429a84251b7636f41f184a3122e0fc4363856e84cb16b44d689a91346213446283310962152c2a383390c3e188c13244b18962132c0c989a9135a0cc449285ad109a268c4d285a318a60d3432387bf0b5214dc4b986bf0fee286456946179a9e35444ed88a6896326b44d385a913490cc62d689a3118a21344d68331134a) (q (ReplayFast.packedGroup 6 0xb7c2668471012d05ee4d7831902f6083c433834d08461712126c9af1362132418c83470499025e4d78525167a093c04b83fd07922e22143c0910281093e4d785251b7a2cf42518097028109364d7852510ae0cd435080971415092e0ac82130ff506de4d884c9064e06dc270843f068a27b20e3c9af0a4a25cc2bc86ef1236126c3044189833e19a20bdc4c90a8e114433140b58cf6306a04ec11118320bdc5e485f9187630844d3824d147e0d5c51981da80cf26b44d581e11362372c4d58067000626b412589b30546058415d84d70312078c05a884d1346269430c8af1069a0b5c4388c650866139c381817b1a5a05cc5658d610f5e2a1467b8b3f0222306417b853b18ae2d540398c3b0322220c43485cb12e6071c3568ce1104217943328c07065e2e8c04e417b89ae058418c852502f502d60018067135626bc2928c8b088a062415d84d702c226b44d884cf067e139c4a7844b0f8e2a4c02c803905360b9c59d81b880db30645e485f91842269c0ed83db050d019e4d689ab0f5e33dc59f811118320bdc5e485f9187603bc4d3824b1366268c4d28003054601b4670883f10d235844b98c211b5a367c4d88dcb067e1324273819f0fe6014c4f685450a8611340e3811d0bca02d40ee884d0f963194325825d0fa6315c47088d5052e257c583806719ee2cfc0888c1905ee2f242fc8c3b01de338441f886903ba30844d182df103e093c58940679a5a301c03388af0d85093e36188ae816b11346cf89af1a5e172c60382df1b7636f405a84a10946086448d8756823b18644d9897311062c3c62b85ed18b61b6c36c885f0ddd02d64d78319167a025c5058419016901b600189ad1356092c4d982a31346269430c8973150a36b459f885711b601b459a88b7069a108c4d8811d0992139c39b82b113d904764d687af1a5e33dc670811118320bdc2fc8c3b18ae220c2f28c0701de20fc43485cb135e26cc15189b11b961324273819f11521fcc4f6838d0a8a150c12e811d1a662c4c1278b54823b14946b089b31b3e148408e809701690a8e59783eb033e26c2125c9ad1356092c001429793461864462869505450a1e5d18409183222bc5d189cd06ad0a0e60582b9004611b4300839c84e7350c128c3d317e9093660c824c849f30640728c2107b6076c4578ba303ee09ca126cc3707b906862a381a0849726c419f89b109ce111c279420f8a8e31da0ffc39d0fbd071e294852516fa29720d0c447098103564d8833f18ed000e00180d51366151c4d840d581aa26ac0f0826481ab000c4d280d5134626ac2d489a709ae26a43df85a3124a1afc37c8b37032a17fc4b989250c32263c46f853700da0bac4d78b77143105f64248b2c80cf367c69f84af161a36b46708ce91626120c6998b1900ce157a0bdcb5d08d103564d889ab04ca07840bd89a70006263c4d189a501aa319443888c51ac209944d4817d141a0aec4c789a30c320a7c00e81d10e6e19644008ae282fb315c6e589a31356269c0018ce1167e044460c80ef05ee07cc61d883f04ca1ebc67b88690a4e34b42e5854717ba2f2c4e48a85184226a444185e5180e027414b8b5482f7268c13289ab135218a462b81e11362372c6d689a51346186406a8003131e319447088d5118a1a540bd8d6104ca26ac3d78ce10222306407782f703e630ec41f8cf710d2220c2f281dd10e226a43e4817d1a5a301c2a38c2117ba0274457864282fb000c2a389ab04ca1ebc6708111183203bc17b81f3187620fc67b8869110617940ee898f1346269406a88711ac230845ee8d9f0c8622bc589881f1b960b7a0bdc9a30bc22ecc3d187a7162103564d589af02f6099406a81e11355035606a89b082f7149c4d840d59352268c06a862918ad03560018d6102f6263c4d189a50c3226bc2f18d3f04ca26ac3d78d2f19ee33840888c1905ee07cc61d88830bca301c4e280030a8615142a3833f1b5a26a43e480ef107e21a42e58c2117ba367c4d18dcb01aa0b7c1f68419084636ec6de86c90c1a350c1398917122a0ad469986a316262c0c4578ba30136272461a8bc90c4e30b20bdc9af134626a40bd817d0c52315a0bec9a3134a186442b8003131e236c5758b35069a358406a417b9356149c4d8411d93560c6402a898f1ac2367c5648b3d09ee148206ac9a90f9209944d587af1a5e33dc670811118320bdc0f98c3b1106179460380ef107e21a42e589af063230840018bdd1b3e268c4d88dcb03c213242a388a90f1a02b41968dad072605cc08e852513560c6460c88af1746272461a8bc9185a0f0406a411d962634cc29086e90cf61c242e140ef85ee110a05fc5a7163102b64d584c9067e0c541c58366813b36b469f8ce11b3e33a458984831a66350c2af861707d901be037826a80cf350c2808dbb1b7a22542518917084a1b1c2e483c480a310141c2402781de1ce42bf400384ca000c44c89aa800726c4001868a800f26a43df86bf0ae2165c0ff4003800e26c44d585271352009c4d287bf00ce1134132833f0c22132400182870f8a1afc2fd85751346111c6e5864511b618643148c5712e6358460c85e305fe27e44c0859d08c2097c69787eb0c8e05f404e40039362019c223826513561ebc0888c1905ee07cc61d844319c220fc4d180271352001c293862918ae220c3d489a50b5233dc2f281dd0f92) (ReplayFast.packedGroup 6 0x132422385150682213415f8c7312e61afc0f280030bbe1e9407c8963175a1cac08c88ef08d6078454f8163050a045450c81ab13490b6e4d884470a2a166c1df89ab09920cbc54f8652857f269c4d589b1067e111c4f8421b85b6086c15f89b105b60d0442689a31362111c18e8c5313490afe10e80190005087610d89af076626c422388c10a5e14244d584c90a2a067c15f8bc505c612f210dc9ab043a086c33142db85b616a44d242db9362111c16d89af1356322c4d342db842e268c46289a71362111c4d5834105b6064c47742db909a26c44d589a31082269215fc41f057e0b6a1d5c9210c650b8e4d884db13560eac17143ad934626b44a583ac8777140416543b598e60c9a1cbc9a30b120e5a1d6c9b1018a31b21cec9b1018a1cc2005c39d00150e9e1b6800a873b07cc3ac43978cf611ea178c45305e2183c3bb439380460f4c0b942979a7e178c14b87af05350e1669f8aa518d20d7631a8b5a82470c6426b835d1191046608c81230df90de635a86ce86a726b446b88e4824f188c093429799ea0a5c67089e686930444039874705062924090415d8cf60574408433594e2070c1364333934a19e414c4229820208a2197c44f077a0cf2196c9a30c322eaa15ac1eb17020ad211bc9a3135e23142ef884f1016075c4d187a50bbe1ca411b86ab0ee61d4211bc9a3118a187c1d38236865316ac6d689d8864f1b8c52683288617178c0f541cf80e6073a181c9a104da1acc3b7410382f62c62048c103012105762c4815c820f041c08685b0804f26cc075802685cb03b407885dc83e7044422a81f2844b05a43b0822485bf37145b542d79b861072165cdc316d50ae66e58396856f372c21241dd83ba12ba15ac839095d0ac62e584ae8537077443c4297907221e20f5c83910f5048609081ea850730140f542758f2e34d2127c2b7134902b6056897c82cf02b40b3417d82fa26ca126c5c11349039e35784dc81b3039c06c42239516000a0edc07317be105441681db1351083e1fa856883b730dc52481da83c726c447781a70a09049e0f189a28247048c09342018086067c1a388ee81f31cac3b980f883ff069447741e99366258c395841682bb165c0ae41e38b0a25da039c07303e5071e4d884e1033e10fc25a417792a205dc25b41b793660cc4635418993520fdc1fd81e904e905ee69f85e31389057633d8897105d00fe243803e827b26cc42689630fb62cc433640b5816a2692048c10b0e56024208ec02d0c0d03be2f9877514c10306395897314aa04f204bc3310691024635f87bf0951019e58c85e3074500e64d288db130100c660c8bc9185a1b344d38c11073900b635189110071000e001868b1361000e03389a3134a00c4001802d1356231442689b11082162c0c44031805a26ac4d289a300ce000c4d789b1087e1384264852513da06dc1a683b5012208042e2402d934600b446289a50006019c46f8c65041e26c40cf89ab109a21042648b2f12a223142e288071012237c6328989130a26c4426844d0c3225cc1dd8579006218245c68b7b11f6256c40a8ab30073305c35140318d7a0eea016c9b1041e111c01689af089a268c4d289ab00622ae442f88610e2e149a018c067134a268c30c820f005a26ac0018097033e112422384c9135e0c64292844d11be058415d8445006211a40f187c715d609fc01c885f02ba071a04bc0671356269446f89a30c32083c016844d088e03044d785c716aa372c59f8111183203bc6708c570b22178c69f89731a5e35846d68a851b3e0bdc5e485f9187604743d485cb10f22c340368ce902920b7c4e28dbb1b7a2c643e18097122a128c2668a950e2632345ce87bf18162f7c1ce874281832cd40928857100e1d4a016cd2f167e044460c80ef19c2263462b859105ee000c4d189a5150a26ac4d78b2f16aa01cc61d88830f52172c12685e31a7e21e461089b10992067c033817b1b960a8c4c489850a4a083c30c88df1ac236b46cf802d02c20aec22281e314121f1c1118c2d007214d461a815d049d00b66978b3f022230640778ce1131a315c2c882f70006268c4d28a85135626bc5978b5500e630ec44187a90b9609342f18d3f10f2083c4d885c7054633d4033817b1b9626244c2861911be35846d68d9f00da07fc0a48bdf138a1efc060802d0a69093e31089c4849b26bc2f18d2f167e044460c80ef19c2263462b859105ee000c4d189a5150a26ac4d78b2f16aa01cc61d88830f52172c610820f1362171c264819f054633d4033817b1b9626244c2861911be35846d68d9f0af62f7c20a81ff02c2278c15d82e503c628246748149044630b467f83530d5e0fbc69941ff9a5e044460c80ef0b221ea42e58b55135e36b46cf8bc900da33a40a48cff050634cc1d1851307da088c4128c8d07a607fa107c9a500ce237c4d580031346083c63288c5109a26c459788410ed9083e4d580671346269410789af1916269c18c85250c32237c4c687a10bda1b6c36c855d0dee2bac2cf8a3a841f268c0018067135626944d78c8b136205ec6e58ce1167e044460c80ef05ee2f242fc8c3b107e2ab40ac83190992179c29284671a5e18646b08dad150a367c62b819f110618e43d48cf50b962d540ed806d0c4233a467f820f0a4a2cbc53d8b1d063a24cc04883b50401083e1268d3f08fe178c58689c51632))) (q (q (ReplayFast.packedGroup 6 0x25c442389a30bbe26c415d807b0a962cc40be87410e66121c19888cf02c2161a087c9b10a8e00144d489a513a20b6c4d180051352269430c88db066626bc46289ab1362211c42085470bbe26b43f689250b4610ec08789a70f4a074c26484470769043e4d8854703260f2a06ac2bb03260e6c1ec40c18992079432440678616019a05ac9a3135a00144d288e30c3202d43f6885714fa15ec4d485fb135626c426489711336044c4a881770aae07ec30d86bd04da1ec427f8595046a200a033cb0d17ea019c08140a9800a268c0458b1e814700144d9897113461584339848680f726cc4b18005134626c44d5819300f60d3419f89ad036e216a044c9b102ca26aa03dc9b3000a26c44d588ab0e560a92029c44711dd00962bd8cf6801334b44d78cf719c2279c5fa8d4308560d746194005935626c400489ad067e03544d989a3134a009400184c90f4a028c2738053033e045429283190c320a8c08e8973029e1cac635830d121207841f589610e9e1d2c2a28543072e076433f867d0cf200144d189a5135626c42648003014600244d681150c320cfc18c80250f4a03544d984e7023a31ac3a781d90d0219e433e867f072e1d2c4b081e1033e149416c80a9011210d403d4005818209b4002875702be022423482d3093a125c08789bd08322a8a044c9730542057c1368469122a022450c81c91246247c13c411d889a27b208ac0a3000600944d289ab001226b406a89b3134626bc4b185df024e23144268619054619d43cd8730814726ac4d180d5004a26944d48009135a000c08e811503c236b46b08d9f0bc634fc3e48b3f16aa2a1403981110e8e2f74321828314ce315c44183f516fe04f46978b83161a18643d287af19ee26c467085e5180e020c0bd89e716320fa42808bc90aee028c64582b7089a2e9c63583f10e9e0eec165413d9346269406a89b3004a000c4b1812705da2caa08ec0d5136600944d28b6f000504560128003135e035409380f8812f2a7c2f54025936226ac4d384d1001226b406a89b312e6025c0018c8b02c2149418c872b089611a409e819315561fdc012828711b1040e280851105ad025e4d789a501aa26cc4d389b10326053c00140838bc634fc22e817b163210b45fa8320803318d4011887e8013002406a89b31356025c00c82a31362139c0cf8525067e268c4d286190006058c0ad87a512e61cac37581e107d618e42a28543089a31ac48482e50e9e1d2c03d836b06ea0e441c7838b06de06243ab83f307aa020a00cc9a50b52006404b852513560c644d884c9134e2aac0c981610fee00941754097801203544d989ab134626bc08182a30016025c0014103935e006606a89b3134a30740ca814f0005002e462884d0671002600489a90006006462b80d513661cac6cf8973167e2f7c00589b1033e33d469f89ab134626945aa8643150a0d24441820f0c32237c0a789af1a5e178c5c1815b0f4a04746b08dad161a33842f28337022a2cbc0818bc9191611342758c6b12c21d3c29289ab063226c426489a302c2322c23484b30f86076435183ab0d95040e69789af000633d459f824507d2040a08ac009135203544d989b1033e000c4d2814f02b626bc6cf8d2f1a7e2cfc5ef800b16aa268c54286430692006462b8883041e178c5c18d61161a186446f811d1b5a33d467085e5066e1eb408a8245039e2f2461682bb1411056e4d78525135626c4264819f134e062c0ad8aab0576322c225823711f9053e3958973136226ac4d18963118a21344208c5f078504764d589af063226c4264819f09c2071c21f816b09762cbc1a6834508f222d412c88a30c59008e011846d0726053a004c003001203544d9853d1346252c2ae8925134a168c13b8aa704bd00264d3800901aa26ac4d189a50b46186446f8ab3191618f4226811c85d7322c234844b0f8e0a1e057823784b20a1a0ebcb0d070106ae44781aa801300244d240f9935e26cc4b18c6b046e121a004c003135e249406a89b31346177c4b188c5109a058c30c800903ae261417580f906590bae4d589b10992268c4d38193057605843fb8a9914021d343a286790d4600b4175837882330ac46a189c5161a2a94215811887872dec477411989de046219bc0d5136226ac64688cb066e1c8454a86e9180e0e06447817b03570adc58c81ab174d0b96172850c822b006462b89ab038e36b408a43219a862a94190412793462314093432185c62cbc15f42d785960b5c190411985c604642d58dac823b26cc1e186bf124a25cc6358961134619fc33e85b70239040e1c0835b0205045667a85e301aa34fc5d1835b02f62c6408a43819b3e26bc2f18d2f01aa34fc1c043c38f8213b21c0c501057e225455282b71a860f141c08340822b0b8c2808aa5112a350c15b8115070326ac6dd8dbd0946245c54a87ad07010afe6158895056e0afc1e243bb872e1ba21a0c2cb07e100264b780088233103c08c42e39856225415b83e3057f0fc410dc2df1b3e27620d5c3bb07e1058e4d989631346213423a86751012201c3984119856e0456165858e81ab26c42a389ab043626b406a82171362111c08a89af176e26a41d989ab043626b419f84c90a2a0d042208c73134a079430887bf0c92121c2be8465000504564d589b1043626b40d082171352268c46289ab043626b419789b1067e) (ReplayFast.packedGroup 6 0x1f41cf4073936226a401281a11355010e0218bc10049019e00289a511b626c44d580a9033e0f32022c9b11356111c02983b90105010e0218025042e268c4d387a5165e26ac4d8833f000a068422384c900a622644bd89a900f6011463981dd034e069426281c314e21a7c03e897f04da23044a3853301dd010e0128b2f135626c419f844d1286259c281807a804b00144d989b11356268c4d280250e5e26340fe8043000a26c400e89d0808726a40218638804b269400289b11356019c00289a5136604344d48bdd01020092033c9d11352067c0b140259366268c4d5800510ae2eb44d884c903c2082408280d51b5a00144d189a50c32236c19989b310ae04144d589b1067e1ebc4d38bc90f4a14f43e48ce102ba17846cf80251a5e258c2ef847d148a049c218818303f5009659f89a3134a2a145aa8c5707d2044403987470242220c115844307ea206c6b0800513620d6c033802513cd035629289b3134626ac0028857175a26c4264816101aa2cbc177844d1915035600289a3134a186446d8333136625c44d589b1067e19b444080d507120ea419a8468821b00144d989ab10ae26c419f84e70546132408e82ee820b26bc4d589b1067e01ec00289b312e226ac0f48561165e07b2079c9a70592010449a40db85960ca416f40cd97ba06744d4407d8a9e01f421c406382f6018a064c2b7068202de1f18b2f0789018e4f38d3f00c50256463833881232fe41148bd317e9023e4d584d30a81020e22d89b2810325d439585fb0219014e02989b0803f26c44d5801f1352076402b898d0ff2269c020848080c704cc082817680af26ac0d7806300ae0ecc4d88547067e10842648447065e12dc08f8a9f0346034404782f307be169202bc9ab1362018c19f87af00ae06bc62b83190992078409680b7010606bc03189ab03b21cac040815b0de1020e00f8bdd17920be44d489a70f9224143ac8a41110630b46d689ab1362132411c8d9f03b225cc39587ad039a35844d28b550f7e16a404881650b1a04fc67b8b7f19c21de42e68ba30bca279c041818b1a5e1ba404a8963109a1f142a28b7b18e502de00f8057035e018c4d489a703b214f44d288db003e26a44e881d910ae26ac4d884c9063225cc3958421010204f4261844d0311020659789b109920c6419f8421010a1b944a28081006e0da441e40af935a237c4d485a312762a3c3f28a250251018e00f8057134e26942d489ac80b713a44f64057835e015c4d58319084228d202bc1d9135601040d78421003e2694091884d008210844d889ad11be015c5978c6511922cbc02082c308420d3425981c9043e03d202bc9ad1362064c02082c3084223241a6818d135a26a449289b104720c640c984d100820b0c210834d18a62bf4031844b02ae318c25a85670372033407980c9015e1c3402b80b7040a081c40984a7074206641d2805b02a6036a0c6cc53031a018a10fc31909a2023c1e3888708f1018e1a1804108f2018c1c141af935606bc4d382c31362064c0ea41a99362034406981a8805734b4603802b135d07fe69689af104a131c58c848d16860b8a015c2b517ea062c01587ab138507ee4bc825e825326b425684b1025107be36e877a835f269400f89a90f7e26bc2ec81d90e5621344b189b1135613240f7833f03c225cc35f809118be2dec63981dd035d07be4d2801f13521efc4d685a30b59079667a85e51a5a26bc1ad89e7017d078e2b1803e826b26c44d98447026906764d38bc9033907764928add03c9076634589b083af0efc34d41779a7e34b44d789c5091609cc5ff41359366151c0ff81e280bb11e402e40bf817e11bc0c541339a5a05244f38d2d135e271424585990cc1031e60782f08107178c69f8b830bca279c0bb84a5010502566dd8dbd0d921a3424f809507fa04d40638133137904d604a84110269074e4d288df18a1073e4f3818a8357269417f8645144904360868109020a1efc18140bf856a34fc0c5802b07a602fa09ac135018d062e69f845d03ba00ac58c817b091634b45fb416b96220b04306413f82d22f744d489a717921f246078bd8822b26cc426815b024a0452015c9b1161a040a00fc13f1366007c4d7884d13561cac4b189b1033e00ac26481ab12e631ac0ad8b3111562bd41a28343138e0a9c44881c517a104e64d884c9057a067c27081c702d6062c2a585450a860d3423c81c9011a269462988170b06228c09c80f506a224720e4c2cf18f226920dbc3a3055a131a087cdad13621784330810e835711346354197824a121a0c5c5551361039e5aa8bc9181e065c07341779a7e26c45c1814903ad007e00f89b1027e26cc015872b010a26ac18c84c901ee1f1c0bb854b02b61bc20c4c9b3061a07bc4788ac9144a05f61a688b082ef26c40cf89c1043e2c7200fc13f13661cac4d8801f0a96056c37889aa82cb1efc543401f827e26c40cf89ab099226cc4b9872b003e1bc4426816511de0d0c09f89b30e5626c40cf802b057a026429289c7055e22441c4844b02b22f4412986c10921039e5aa89a518020b140734165884226c409f89b30f8e100c5bd41639362139c42e82a3089a130a0adc9b3109a2e420a7c639135504f621089b3012a0ff426a83b70fa1043e4e281aa81f32894537407b821e26bc03d89a7024e03e208ac7330e4d01ee4d98963000a)) (q (ReplayFast.packedGroup 6 0x6fc2fe400b81ba01fc4d5800b134a085c2a3884d033e2fc42238c77096a25ac4b4407f9366085c2238b24806b085c2a3819f054e2a240df80d301a21262005c0dd01160af45f888cb00fe00d4005853b134a3194053800b09ce067c06180d301a226ac3e3885c814f01b411681bd13560cfc5b485b3063e07d2036c19f01a603443e3814e801704446cf8035109a278c4d3872117922fcc5f881e7011628444658c8d135a33d40918dad0dd235844d58ce1152a054443480c3059e005c4d28b55001622dc62b8137181e2d04437806d0692220c05340c393c6269c04582bd00fe00d4088895f12b603745f880d5100e20241a6884d135613245f987230e2a232c09480790b022da40fa8357062a1dec35880c308e611343ea85bd117e207434289a4825308b40df811d01c5035642681c911a62c1c06a84ec824721344d58138822321344b98a5d0fa21ce44d28111109a067c4d58a5d089a18e2088c9ad015323c40544035934a048c42688df135a067c2738111089a00d208fc973023d048e4f189a712be256c09089a480ff21340cf897304ba01fc273885d135504865f98bf111c2190203fcc8d0116278c4d3872104122f8c5088c1906da30b43b4871517e22fcc391811b18ae220c10c884d12e6367c3e8895b12be097410a821303ce19841d381f103ee232c4d68cf5041e193c09085430a8a3584091834d172e26ac67089ed152a04e42f281c1107a271c18481f5051a024c2008129097201fa094cd3f05362c340878c071a5a10841b141239ac228440458c1906da1da462b88831b3e278c4d3872117922fcc5f881e7119632342fc88bb133a21bc5d189ab19c208ac4f38a95027236b4374802a8243067c58e89aa823721344b9825d042a084c0cf829f163a26aa06ec52901ba086410b89b3109a048a06ec0dd033e139c345884d1612046c2948a5d089a00d206ec0dd025214544d940dd935a14a44d285151366213406e862b0c5e121c52e40dd833e269446f80dd069a2fc429481210a8e25a408d4129857a067c5f881290a8e13d40934129909a14a40924127802e26ac0cd82b2824b1cdc091c9730fa104864268807101215e433a411f8af21f4208dc54709ea17f208ac4290ae5044e4d989730faa02d45604111936625cc3e9410d837a08b2040c69904b20202082c1950da60aa2011cc19004500e601c86a681df11244fe400d801a005462c40e5818a02c430a8a2481ab0e243c5822c818f0e243db82a6818b0b3c3188a8881230094132407f92f6211c03f87e280472fd40118090805b00b40af8064816b26cc4b98c5a81630b3c318822c815326cc4b9884d0fa21cec07c40a799ea17944d689af1366279c0f2802b12e21fb411040a389fe02ba050c9a709a220c2045c01f004902264e38acd047d021e07289a917ba1f2406340839306013c4e38b6904d502064e3808680f710844d54073841223b2033cb55134a30641788ba3082a01761088c3e80a7084c1e84045906211e2021c9a7059226ac02084d110622ad402e81b0807f151c2e9402d814e02c2001c003004b00fc002802d135e00944d68043000a00b44d78847004a26b446b89ab134623142a48c1518ee01ea021c9b3024a028a016c9a3005a18644d2402d935626c401684d1004a26b400288d700862cbc02280430a8e26c2022c9b3022a0dc442b8125068e11344788aeb0e6214fc18c8711110e09646304043805a001401289ad0fda26ac0218053008a00b2029c9b30c7a322c22685da808b26c44d584471915010e01689b11352010c01689b1135200944d68005134601140628125073a0aec033821713be2a041c489a5075e16d428d40458d1626c2021c04305762824040402d805a00fe4d18619134900b64d189a7004a26b400289b11356014c0168353124a01144d9853d09920c6435f86730b26155c249803e808b268c4d38053005a009400289b11356111c26483190ce60eb42288045068a25fa029c025135a001446b89b113562cbc2a3811506e226cc2268857155a2bac12182410632282a016c053136226a40cf89a3134e1e9401289ad000a235c3f689ab00e626cc4b8885709920c6429280811412020c11d8115118a17442348989130a305408989a5122a00b2041c52513560c644d8800500e626cc42b80531352067c01289ad11ae268c504823b047a2ab422689a505de16d44c48985016a0d3412a8a0a810326ac00281c70a4a0c644d884c9004a26b44d9812510ae25c40cf88d70fda268c339872b0e4e065c2448989130a1d2c04089b1033e26ac10a821308f202d2040c07d047611a408d89a5016a29f41138c150f6208ba03ec2af134a17ec5a3407380a626c44d4819f004a26b400288d71346111c14e8073118a30540444073843a26a2029c9b1004a26b400288d71356268c0298b2f0a8e14c44d983710e56215c22688f30cea18ec55685290632090450540539352010c4d889a9033e00944d6800511ae1fb44d589a3088e132418e89490a9a12fc0454043800a26c44d589b3131a1cbc1004025804a2f044d180430c322692021c025136226ac02980251346010c4d3812700e626c42a389ab067e001402281e1176a14f40f14053834201ea021c025135e146403989b10a8e010c4d5833f000a269446d89d1026a028422384c900a6215c12081a715d6) (ReplayFast.packedGroup 6 0x26ca086ca87136503fe2c689b2819318444d940c78af226ca062c8f1136503064a089b2814f24dc4d9409d8e7226ca045c73b136501f642689b280f326244d94071930a26ca034c8250de606dc21582bf09de36b42bb85ab019101964d88069002e00744d64017934a18c40108003003e01a4617820900ca213400b898d057a26ac2648095137601e456d88090b02200453280cb007a304c18a86a1089a1f2a034c9a5131a00843e5844d00ca2134092806900421f2c47880270c6e14ec4d68a6f067221b4180406993521b4c30889ab01820d2a032c069134900b64e384c9003e08fc3e3815900ca00b4622826a80d326341a68c7b014d017e001801f042a28c2010c0211361015e15e808d01a203d201fc03d072224ac3bd88c7137d00862a380570042000c0cf801714da01c44d540218a8e015c10b8021000a2a2406980d10d26067c15389ab096a07141258b1c8043269402f8947007e015c0458217033e151c00180c702ea031412688db12e60af403e892704da17ec3388181054e0b8442b8bc5020e1f9c4d78a7d01322e1c1ff823304fa008404e82d50835017e02b8217134a151c0018447063a031459a405781fe085c2a38003057a043415481a7034a015c02f89a9020a143c01f8b5f134a184404889ab087a145422389a90992154c0ee8068821b03fc28a800300ae017c15e8217088e26a401f80d301a226943df86110122043404980e1135600b40b3410d8a2a022419789aa81ff26ac01f89a9088e000c2a384c9057a03fc10b801700e20acc0d381a503a2077421e85cd0dce154c09540ff832a1b4c0ea40a1944a22da01fc0030a8e26ac01f845708b21a6407f8a9f012e01c4536403f935600fc08689af0142151c00a8011077a273a050c0ff0a8e2a7c0508096821b151c5db403f802e26ac01f80d101a6151c1de89ce807f0af410b8547172600fa07fc0d103ad035e00f802481ab26a44d285a30f7e24fc2b886b909fd02ce4d58c3104e1028e4d288db053100fe01f81108143044c5364069857a085c00f808d014a00544d489a507122d242838069086a1afc1f383e5158e0dfc32d4091935a269430e80a2807f26a44d2803f0712151c10b828f01a603443498091135a168c05085710d822f440d440a189d212d2048c4c901a60344349828f0a8e194a01fc0710a8e085c4d3803f032631c406880a1086d01c60018091135a0cfc08989af0a320a0414a8217003e0b341b0842101322e1c05983b3004205040388313072203fc02382e701ae26d2048c0910006007c08989af0132108414083610a32085c1d9807106261324344409182260a0414a80030122269446f8631131a151c223848f063a2bfa048c9a511be18c44d78519135202440a18305003e108404c85cd021a035420980370111044e4268291131a151c22388ef12d62692088c22d054e069434c410d877a04ea04bc2bd012d04061058b6481bb18644d2402393ce008a06ac0ff0d0203d2061c4cb02c2311429c401998320062054c9ad09ce285a005c9ab00060af40058b2f17e2030c4d8868b03aa26343e480d51352037400180c3057a07543e489a9001626c4345898d068a02a206ec7c7096a2c740dd824a81ab000c0058b2f00260032061c9b10326067c1f089a88153000c0058b2f17e2034c5ea81bd0b75027642b89851312180c53e400b8006002c4d84075803e01d43e985291589002e00589a90f92269c0c982bb03aa26aa03fc6bf0f7e17bc3b2400b801626c203ac9b3043225cc356406d90ae26ca005c00b135500d61678631055500864d7851907660f3a005c00b0de2000a005c00300ea0084465807f135a14ec5f8800b006a28dc15e819f00da26ac18f80c3067e04342d9407f93c6269c03a802106ae2fc44d2800b006a26cc51b82bd00fe257c4ad88df136625cc013809d04321cec27f80d4813b1f544788a250b9e03e203fc9a500fe2fc40058035136628dc4b98a5d18be05b4054407593c62f245088b55181e2fcc5f881e71196269409b89a7006a26cc3e487210116306464681f502e61804146807511be31945a081db013a26cc67089ab02a21ea446f8c65168211b41468d61011630646cf8123185e17846d68c2d020e1b3452b822b0316279c0808cf5069e14ec62b4075935a01b403a40a9815226ca03ac9e3134e26b429d81f501262fc44d2807f001600d44d98a37057a25cc03a80dd135a002c51b89a501160af45f889e3134e00d45aa81f5191a05cc0498cf70c0211b4508822518320db429d8c57032221a403980751612236c2198c3b110630b44ce8ba3187a0a346b08721037a0c946d685e11b3e33840e740dd845a086462f895f12b6048203ac9ad1366067c63280c31356022c58580750f79030e4d9897304ba18e44d5407f934a2fc40058035146e01fc226811301a603443e3407f97e200d44d982bd033e01fc08d812680ff067c03f84e7096a26aa03fcc57191a022c4f189a70e420af45048be3142230641b68c2d0ed2220c5aa8225133a2e8c67a8c3d00162fcc5f881e7006a26cc4d688df0322206c46581370cc2067c5e48d6118ca26ac6708b41152a12d44f3803102fe13840df81c108ba07ac13a8dad054e20f40ff83b1138d00d62238035134a151c0cf853b135a005c63d8a6d069a01fa01ac0351355029e58489ac80ff)))) (q (q (ReplayFast.packedGroup 6 0x1bc4e389a5016a205c0278d2d02c233846cf8bdd185a007c60c8b5502d2267400b8c570ec20bdc118888300ca26a46b082bd01122b145e480cd010e00240a487ab025a21c401d8b41161a00c414284ff00ba307c034403d8006269405a88171356017c04d8093011a048c4d8806f007a000c02f808d134a02d440b809b00de26c454f89ab0992024c1a6804f02c226a43df827f01a62a4401b883d06be02f4030804b063609ac40782a10106000c00f815f135626a44d28a5f0156197c10c80c4810700242fd88db10e2222c07d8550807b00b411f801b007a0a2c5778b6c80bf000c4d280b502c226ac15e813500be09fc069803701ea04a4438800902ee01d202fc00300de0af404480d10006269405a881702c226ac4d482bd003e02244e3828500be04f44d88009025a21c427f8b6902b501be4d48001003226ac18789b107820022010c9a5019226a200cc9a5016a04b446d80a0801335846cf816117ba007c60c8b5502d2005c62b876105ee08c44418065009e34b46708087029200ec5868bc9181e269c4d280b5102e002446f880702c5002669f8d2d19c226ac00b8c57003e30645aa876105ee05a411888831ac2002c61689ad19ee1ebc0f08019024a0024010404f800605844d589a5016a0af404c842106321494029808300021a640458003057a007c04c80530a4a108409a88c5029e1aec0278983043201bc12c83f906c5022e4d88817099203dc1a6880706ce020404489ad027a10d2041c00302c20af400f809900a614944d58421134a02d409a8175118a21bc0a7817f023e086404e808b089a09fc05280f904b226b41b1833d07f21a640414175800626a40b082bd0132014c29289ab063210844d287bf016a205c1a6816311be26b41b2817504fe09641b180c309e105d64d280b5023e04ac439812282c7269405a88b70c5618bc095416180061bc44d5415b82ce26b20a9c0031362005c52341438006005c15e809900a6224434c85bf153d01760018b55134a007c0058c2d00ce01741144007934a04d44d48191000d04f6001801f057a085409e40c380060af400f80a5048e030a09ec08d014904be0018427033103ce09a844d087e03cc0bd412b816a031c0be410d8006007c15e815281e726a409585a10b59015e00182bd00ad031605a80c481cf279c01540d78006007c04982bd026a056c13d8764818b03240be40c38432043205ac07d00da26aa032c01718ae007c60c83a705f633843d4405d80060d3c02e8770803b03b44d2859d0315005e0b1819700fa02d40ba80031362065c03e819d02c626ac22680d7002e132c0c0813d164e04bc046806501e5005e001801d01ae06740b082c91362065c03e81431352058c09a8175016a009c37a813d018a18dc0ef889b0326319c06180e7002d030e1428042803b000c06b819d02c20b244d884cb032e01f40a189a902c6007409a8175016a1bd409e844d1136030c0c980650369007600e89ac833b269c03281968337000c2a181998a460b1a010cdad0041065e00186f113550646064817680df029403741439356000c4d88a9702861bc400141438a76050a00ec01d1361053e073814e831b039c242406d81ce01b2032c0e700c90466073811880d3039c034407581ce01d208fc0e7023d04d607381348057039c015418b81ce06ac4d9410381ce040a087c0e7021d02fe07380be8313039c0c5402781ce009a096c0e7025904ae073812a81c7039c071412981ce04a2093c0e7024d02d607380b48307039c642412381ce048a090c0e70241060607386748237039c08d417f81ce29720bec0e70afd044e0738112821b039c08640ff81ce03fa0bdc0e70d59032607380c8818f039c06340c581ce03120bbc0e71689030607380c0814f039c053409d81ce02720bac0e70ab1022e073808a80fb039c03e416d81ce1f5203cc0e700f101c6073807082cb039c53d89b282c7039c1ac415d81ce1f420adc21904121d8a002c6f10009055e4638166804330ac44a821b004105565e48c1917ba0db461d88831a7e021c6078c3d08a60a5c69682f5056104962f28c1908a60bc417a806281cf04944d84031985a30640738030810f021c4d3403196aa26941a7805d006104c64d584c90ac9036e1048b2f150226c200bc0171361008e6cf84ef0aee036c01040199a7e008c4f38d430de60064552840d0fbd008e60c82f1004504be0b082c914262b12047c131025e19aa02ac56500aa1dec0478c13071a24ba0a9c43504de0d5201dc2b1170200ea0a7c86310de1f420a1c9b1024a26b400b89b080db01b4461848f000904ce4d382c902aa2b9a02bc9a703260752009c05713450036009800c8043008409982b6826f12f4597817d0975020e00f8082801304dc0044141826e0e12033c1f300cd02be05789a48113007c0444045945e0112081c103136103be07789b0827f0c9c4d4409f857a027a09ec515100226ca02cc44d00b1014e00f80528277007c617413986862d5a05bcc3b03220e62043cbc9010d008601080b680b313a43f8402580b2229200fc01f004904de00f802480430fc4010839480cb01944d94017802e26ca08fc11f136504d64b989b28267008415c412d8c8a26ca095c5e9136504a617689b2824f09744d9412580421a2a091ca3b136504863eb89b282372cd44d941139542) (q (ReplayFast.packedGroup 6 0x26a435f80271892061412f80c70bea2dd413487bc80330dcc0f7400d9ac20622004c009100e20241a68b9713da11340714009800a000c00489b1003e08245328529069a05fc3ae811c801326c40028003001226bc09d89ad069a007c10482bd02ae0034133852d0a3a1ef4080809b011a0064135801d047e1f1c19187ef0042102c407831b07ae0c1a010c0d9019e27b2006c003000a26b409d800d086a26aa00ec00301a6083200cc0050a5a0142006c003000a0d3417389ad027600244d7815700320b4400e8047005e0134006401d800a000c1a689ad027604c41354019800600141a682e7002e26b44d2813b001226bc0ab8209057a02c411680d315ae0c7c1358047005e0124006826105f900360018019069a003406880071355006600489af135a0d341c3842f085229dc56b89f7059e03f45df400d8006001400b89ad0646007c10482bd045a003404682570f79003600287c7047e2a7c12d824a8013000c0028017027626b41a6801f04120af404c8be1010a014c47387bd04c226c446c823901a6083411684f104d60b7418f831705120e1c19d84950229001e4d884c9177d00164d880030012269405a81351356001c00288df067222c44048807018e05b40bb801d0de10016001800d0a8615144d589ad067e00140d68007033e02d400f82bd026a132431c844d0f8e049c0bf808d0a521ef4124826f08c61dea006c003135626b419f8005035a139c0cf8017001a2e52003c003165e26ac002819f0012005c4d280b509920a8c4d688df000e084c2258bd1054e071409b40078006005c002819f165e00344d58b1d08921a6444880070b7500260018005002e0b3c15e800903662cbc4d286190c5e18ac05a801f004e060c0bb800102fe14a44d58b6900320d3427f89b1135a02a40128131005a04f413540198006001400b82cf057a00240d98b2f134a18bc05a862b0306007c4d586f10c3205dc0bf852916d20004013881710d604844d88003000a26b40d686f10152055c09e802c80132694317862b016a08640be8003134a001415e8b2f1362067c01a89ab000f000c10989b1042a11e4002819f0c0a2c740e5883d0f8d00164d289a90f7e00144d6893f136226ac0488056800b000c00489b1165e26ac4d48017134a0cfc26480571132032400281950daa1b44639818f0002112c0038219112100160048b2f135626c4264833f1352008430981dd034e11244e38005000626944d487bf026a002459789ab113226c402b80190b521afc264812f067e0a844ca87050e0205e4195806100b2077441e82e706fa11244e3842f021900164d489a500122cbc4d58899003203fc2e6801f12ba001469f87bf026a26c402b87c50d7e05142d48cf71b3e2f7460c8b5502d2005c62b876105ee08c444180651ac2002c0a98143010e05546968b0d06b6043a010c01900122cbc4d588991362015c4d28649000d00660018009165e26ac44c89a513521efc4d880570f8a16a467b86bf1b5a367c19f87af17ba30b400f8c1916aa05a44ce801718ae1d8417b8231110601946b0813504320304053802915e61bc45d18c3d003200040a980cd069e2fe401080031352002459789ab11321afc6d689b10992367c19f87af17ba007c60c8b5502d2005c62b876105ee08c44418065134a1efc6b080b5057a04d403f81470f02052c3de8099005600fc374402197d61784136861300560a840d281a7084222a40408434803300240538b2f1356226409a89a9018200a404e89a50f7e26c402b87c50192289412f859d0e0209b42f7814d00fd00260018bdd185a007c60c8b5502d2267400b8c57016a002c0b0804f1a5a00244628b4100ce006469f8021004603b40788176804705fc4328d511ac2338400b8c57003e30645aa876105ee05a411888830292271458c8d9f02c22f74032803b161a26ac4d289b10046015c2d482e88043000c00c8d3f1ac2367c0b08bdd185a007c60c8b5502d2267400b8c570ec20bdc118888300ca013c6968ce1001600244628b4100ce052401d8b0d134a007401080eb01f233dc4f480631a862c640188d4f1aa2101c4508377082a050401140318006358400c801718ae007c60c8b550ec20bdc0b48231110633840278d2d001630b44ce8bdd02c200244628b4100ce05244d2801d00ca00ec69f802101d603e467b8063163227a46a18d9f161a2a940114021825600764d280b501d2048c436811e803300240b089a9134a02d4096801d003226a400e8161001203c40bb89a511b617ec05a813502fe21943f588888033047c12f886d0245002600189a5016a205c4d589a90f7e04d4010852902fe05740c38019018e26c400480570326297c38681168043000c4d280b5102e0d340278ce11b3e26ac5ee8c2d003e30645aa8169133a005c62b876105ee08c444180651ac226c401880d3004226ac4d8805709920d340b089a513521efc079805b01a900864d68cf70f5e08340f08131004217946d6817301262e8c59e80e68043000c010803101a609fc4d889a5016a205c1a6816113521efc09a820d02621afc0bb80c300ea09ac00485fb01ad00c6001803d134a02d440b834d135626c4037803101260234025801b0059012e00189c7135626c42648017003e02340708c83153e1f1c11f87670a8a27b45e8815908ee05c432f40318006) (ReplayFast.packedGroup 5 0x26c45978209002a004407789a7000226ac264830f000e24943bd8bcd06e61ef413186b101aa1ff2000c0050006002400b8b2f002603bc4d389b10892000415e80db135226942d188df041208b40828389124a03940e984fb02de27b44d5830f0031004e4d58003000a0d3400489b1002e0af406d8b2f0412015c1a1833f02220e240098699051602ba009c003000a005c15e8009165e08244d8834302220e2419f805701b6025c1428090801b00140018017057a0264029800913622cbc10480850dca2a7c44840099362000c4d2801d135e01f400482bd102e26ac45188c5001a000c0028017003a26bc00482bd00e6067c01980d3039226b419f84e7000d00360098005000600744d7807d0012005c4d28817135633840a888a3003e30645aa876105ee082462b81691876220c3d4802311b6237c4d68cf7067e17946cf813b03c213240b38dad0336006c5328b3d0a521474006808702fe064c52f889f023a07e454e4013934e04cc0c98041013e004c02180450126080c4a6889f12520b3c010869900ee01ac08d8433017202ec1f9402380060014011801704120af400e89af00fa008411682dd05a20e244d28009116218bc0898817114626ac00f80910c3a0cfc090831b09920152011c0050006082400e89af00fa269400488b10c5e044c00f8817114626b40bb813b02ce2994294817e8043002416788b0803b000c002801f0132082415e87bd04ae26c40028003002e0af404c80530012082411680d301a21a643e383110efa26b403d81c914690026004807d00da26aa004c009136100364d58ce10f5e279c0064009801200844d684df09ce26a44d284e9026a007435f80271892008a012c0d300060344149828f1651008e04d81850246097a010c005000626ac4038017134a00844d78209057a008c04a8ba10162289403983890a1618740ca81d48047001400189ab001213a401181330f260352011c0090046001400189ab06f620f400f8209057a02b45cb87bd06e602344aa4023800a000c00b89a5069a002401089af004626a42d189ab14e6007c10482bd004a000c00289ab069a007c10482bd01a6034434c87c7172e04e418785e701be289a012c22d07122e5c02b8025000a000c0088015134a26a42d189ab14e60d3409d87c7172e015c1878091011e280c350402581220a14047823f012e280c59980370956088c0654023800a000c4d5801f04120af40398a0909ca136c34c8543027202cc06f87bc804326c40028003134a0264004834d026a00744d68809100e26ac08f80c7084214a40b6813b172e1134564401d8006001409a84e9003e082415e84e709be))) (q (q (ReplayFast.packedGroup 4 0x65400b82bd01b6007c4d28001135a015c4d48c1918ae2d545ee833f001e2f2400580130f7e1f143d78cf706da089461d8883010e30f40068d2d180e26bc084810b0d0e198430589c51682005469f401982de043c0838d3e800f000c0028017003e002415e80db000226b44d889ab067e132400881a713522cbc10484e903ba001c224808d0222095c3de40138006001400089ad13561ebc67b801718ae007c60c82bd0012036c5ee836d16aa089461d888313620cfc0078087187a00346968c07135e1324008819503c236b4597812f00ae04ec6cf80b7134a26a4038807902ca08245fc8d61005636ec6de8a790d1a245c25189130d8e1a0c00980a311b606342f8888d059e02c4444896505ba23dc47c85af02d50036000800d135900560028003002e00244d288db057a036c4d480dd0071004e0018005002e04ec00f8c19057a002406d8bdd06da2d541128c57000202dc5978d3f017e04641288b3c802300140018001135a00244d88b2f002e082415e82a9004a0aba007c005000600044d6800913622cbc00b8209032603bc0078382800326ac0028003002e007c00482bd165e26c400882090002044404b808d04ae1ef2008c0030002004c0048b2f01a603446414001800a000c009801702760af400480db1352007c4d285a311be) (ReplayFast.packedGroup 2 0x26943df8135001a26bc09d807100f236ec6de8a79167a1a3448983910d0e182c5a080dd0252285412780610b3a10cc0bb855a802b26a460c8c5716aa2f7419f800f0f7e1f1400689af06da089405b8d2d0f5e33dc61d8883010e30f4603803b1b5a367c5868103163200640028003001226c44d584c90022)) (q (ReplayFast.packedGroup 1 0xaf406d89b1099200440ca8057000e04fc00a80050006005c15e800901b626a44d58001135a007c60c8c5716aa2f744d8833f001e2f2400580130d7e) (ReplayFast.packedGroup 0 0x6b08003000a26ac0048001135a005c0f0801f134a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x49008001000008000000000000000000020048000000820000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x49008001000008000000000000000000020048000000820000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x49008001000008000000000000000000020048000000820000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 59, 87, 90, 101, 183, 204, 219, 228, 231, 234] 0x49008001000008000000000000000000020048000000820000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
