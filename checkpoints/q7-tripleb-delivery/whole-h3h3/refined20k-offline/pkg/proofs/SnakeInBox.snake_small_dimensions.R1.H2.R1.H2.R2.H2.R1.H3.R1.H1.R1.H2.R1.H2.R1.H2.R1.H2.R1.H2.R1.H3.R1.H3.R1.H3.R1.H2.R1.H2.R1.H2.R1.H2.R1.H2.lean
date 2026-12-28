import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x126e46274))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbcd722e2)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e27c4788b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12c828)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239454869)) (.fork (leaf 0xf21dc39857) (leaf 0x142854))) (.fork (.fork (leaf 0xba13425845) (leaf 0x12589a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10d613266)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61d439853) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x103145) (leaf 0xcbd9031e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12620c09803)) (.fork (leaf 0x16e27c4b893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x130830)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x128820)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de39c678c7)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11762744c)) (leaf 0x1ea3746a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xc4581300)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x4f01e)) (.fork (leaf 0x16626c49883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfb5ef25c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021e42c839) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdfdb836e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1422744c821) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x111e1c436)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb212422809) (leaf 0x123816)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762744d893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106e06262)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13623445883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xeadce252)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x11a804)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11f637270)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21bc35867) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc0d7a2f2)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023f478881)) (.fork (leaf 0x1a224446889) (leaf 0x14b866))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x12d8aa)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3945686d)) (.fork (leaf 0xee1cc2b837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xdd5b324a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf61cc35863)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10fe18268)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee39c71867)) (.fork (leaf 0xf61cc29833) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x122814)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b22644b889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1035ff3fc)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x18628c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe75c738c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc728e3)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11b62f26e)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da39471865)) (.fork (leaf 0x1021c437851) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc7d8830e)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x79072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xfe5f525e)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x10a17b) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe2dbe24e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x17a2ec568ab)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x114e2226a)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1d439835) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x124818)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xde1ac1782b)) (.fork (leaf 0x17627c4d88b) (leaf 0x153876))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2744888d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xeedd63aa)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xb7d68236)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12363f272)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba36c6689d)) (.fork (leaf 0xda1ac3284d) (leaf 0x128649276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11d88a)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19e27c4780f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xf4de2258)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdc5b124a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x20238440861)) (.fork (leaf 0x13e26c4b88f) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x10e615266)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3a473867)) (.fork (leaf 0x1e61dc39853) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcdd94242)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1322240c809)) (.fork (leaf 0x16e27c4b817) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1025fd3f8)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14622c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe65c5388)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba36c6a8d3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13783e)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc658523e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x6a054)) (.fork (leaf 0x1aa2744a893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xfc5f13e0)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x146685508))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe0dba372)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1da394568a5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x113e2026a)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd55a3246)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x152874))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10960b264)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xecdd2254)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb5d64234)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x12163b272)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1bc35867) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x85)) (.fork (leaf 0x1a625449883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf8dea25a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ee1dc33857) (leaf 0x144681286))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xdedb624c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e899) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x110e1a432)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61cc31853) (leaf 0x140850))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd1d9c244)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x13a2540e815)) (.fork (leaf 0x1b22e44c889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x105603262)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15226444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1298a2)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb1d5c2b6)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1388c0)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3a472865)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc9d8c240)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x640a813024043084)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1e638c59873)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe3dc024e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x17e2ec5b8b3)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13683c)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21d432835) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd8daa248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x20230440841)) (.fork (leaf 0x1b62ec4d893) (leaf 0x154878))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x133836)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2b44680d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xf0dda256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb9d6c236)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x125643274)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21b43584d) (leaf 0x13b846))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbdd742e6)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf3de0258)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf21dc33857) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdbdb024a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xda19422825) (leaf 0x10de14266)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61dc39833) (leaf 0x13f84e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x121892)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2022043c861) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe5dc4250)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba36c668cb)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11862926c)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ce394718a3)) (.fork (leaf 0xde1ac2782f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x11f80e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x5d03a)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfbdf025c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023c4768e9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1101a1) (leaf 0x2bb))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x1358ba)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd45a1246)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762744d88b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1328b4)) (leaf 0x1de37c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19623c45883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12a824)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb4d62234)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x139842)) (leaf 0x3b03e0700d91ac3204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10413f) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023c460881)) (.fork (leaf 0x1a22c448889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf7de825a)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3345686d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x12681c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e440879)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x110619430)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1e61ec39833) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd0d9a244)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722644a889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x131832)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15224444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe7dc838e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xb0d5a2b2)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11c63126e)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 30 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021c434851) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x120810)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x104159) (leaf 0xfedf63ea)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021f43d83d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe35bf24e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1722dc5a8b3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11562326a)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239c64869)) (.fork (leaf 0x1ea1d439865) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10ae0e264)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12b8a6)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb8d6a236)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13a8c4)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1b43584d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbfd782ee)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023fc78881)) (.fork (leaf 0x14224447889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xf5de4258)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da394668ad)) (.fork (leaf 0xee1cc33857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdcdb224a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xda1ac32863)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x134838)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c53867)) (.fork (leaf 0xf61cc31833) (leaf 0x13766727e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xced96242)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x19222424809)) (.fork (leaf 0x1422644b889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x102dfe3fa)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14624c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe6dc638a)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be36c6b8d3)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11a62d26e)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0x108a0f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc758723e)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x73066)) (.fork (leaf 0x1aa25449815) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12f82e)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10317b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12789e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1de39c578a7)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11462126a)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf21d439835) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd5da4346)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xde19c17827)) (.fork (leaf 0x17627c4d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x109e0c264)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2744688b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xeddd4254)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb6d66234)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x12263d272)) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc357f2fc)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x87)) (.fork (leaf 0x16625c49883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12e82c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de39c678af)) (.fork (leaf 0x1021e434859) (leaf 0x144e82502))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xdf5b736c)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1de33c5788f)) (.fork (leaf 0x14227c4c821) (leaf 0x2b3))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x11161b434)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd259d338)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xbe15c0f817)) (.fork (leaf 0x17627c4e89b) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04406)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1922a444809) (leaf 0x1478de))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe9dcc252)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb2d5e2ba)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11e635270)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 0 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xcad8e240)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2644b893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021fc3785f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe45c124e)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ba354668c5)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x116e2626c)) (leaf 0x1ea3746a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23a472869)) (.fork (leaf 0x1ea1d432835) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa213425845) (leaf 0xd9dac248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xbe15c27847)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x10ce12266)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e27c4888f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xf1ddc256)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xbbd702de)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x125e44274)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b435865) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x110a1f)) (.fork (leaf 0x19e27c4788b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12c8a8)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e23b4728cd)) (.fork (leaf 0xf21dc39837) (leaf 0x1428d4))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdb5af24a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xda1ac2684b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x10d613424)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61dc39853) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x121812)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14620c11803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2022043e841) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1288a0)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1a233c668cb)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xc4d82302)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x5702e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c868))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfb5ef3dc)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de33c5786f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe05b924c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x13583a)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd212422809) (leaf 0x123896)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62744d893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x107607262)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15623c45883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeb5cf252)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb4561234)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x11fe38270)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x13c848))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xc157b2f4)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023e478881)) (.fork (leaf 0x1a228448889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf75e725a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xdd5b3364)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c440871)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15787e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110619268)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e61ec39853) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x122894)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1422644a889) (leaf 0x150870))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e003fe)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13224444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe7dc8250)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3cc738e3)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11be3026e)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea39471865)) (.fork (leaf 0x1021c436851) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xc8589310)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2644a815) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xfedf625e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021f43d85d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x17e2ec578ab)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114e22442)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23a473869)) (.fork (leaf 0xea1cc32835) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x124898)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10a60d418)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19a2b44888d) (leaf 0x149862))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12b826)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb8569236)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x13a844)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1da1b435865) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xf55e3258)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdc5b1360)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xd219c32863)) (.fork (leaf 0x13e25c4781f) (leaf 0x15687c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10e615428)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf61cc31853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xce595242)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x15222414809)) (.fork (leaf 0x13225c4a889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x102dfe260)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x18622c41803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1378be)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e6394718a3)) (.fork (leaf 0xde19c2782f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc6d8623e)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x72064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xfcdf225c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x144858))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12781e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x17e2dc578a7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x63e))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x113e2043e)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d439865) (leaf 0x13be70280))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd5da4246)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xea1941a825)) (.fork (leaf 0x1762744d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10960b414)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15a2444688b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xed5d3254)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xb6565234)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x121e3c272)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac3384f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc357f23c)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x7)) (.fork (leaf 0x13625c49883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf95eb25a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e43a859) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdf5b724c)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3345688d)) (.fork (leaf 0x14227c4e821) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11161b268)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61cc29833) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd1d9c336)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13e2744d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x105e04262)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19226444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe95cb252)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb255d2b8)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11de34270)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61d439853) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xca58d240)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10f195) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xffdf825e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e634c59873)) (.fork (leaf 0x1021fc3d83f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe3dc037e)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc5b8b3)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1368bc)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a472869)) (.fork (leaf 0xfa1d432835) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda19426845)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x10c611266)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2023e47b8b9)) (.fork (leaf 0x19e2444788b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xf15db256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xba56d236)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x125643484)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1b435865) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xf45e1258)) (leaf 0x19231c61847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfe1dc39867) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdbdb035e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xee1cc2b853)) (.fork (leaf 0x14227c4d897) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x10de14426)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13666527e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xcd593242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12222408809)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1025fd260)) (leaf 0x1a233c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12622c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe65c5250)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c678cb)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x118e2a26c)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 97, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11f88e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x6604c)) (.fork (leaf 0x16a2744a893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfbdf03de)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1ec3986b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c4f89b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11361f26a)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c728c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd4da2246)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1422741081d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe619431823) (leaf 0x108e0a264)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1962ac45883) (leaf 0x148860))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12a8a4)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb5563234)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x1398c2)) (leaf 0x1101d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 32 1 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21bc3382f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10813f) (leaf 0x11e88c)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5)) (.fork (leaf 0x12e25449883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf85e925a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23bc738cf)) (.fork (leaf 0xee19c2b837) (leaf 0x1438d6))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12689c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110e1a268)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe618c29833) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b22644a889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1318b2)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19224444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x129822)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb155b2b4)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x138840)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca38c52865)) (.fork (leaf 0x1021c434831) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xca13422843) (leaf 0x120890)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2744a815) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xff5f725e)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1e638c69873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe35bf37c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x115623444)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239c54869)) (.fork (leaf 0x1ea1d439835) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b627c4d81b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10ae0e41a)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15a2744680d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf05d9256)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb956b236)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124e42274)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 33 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1da1b43584d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc05792f0)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023fc60881)) (.fork (leaf 0x16224447889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12d82a)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3946686d)) (.fork (leaf 0xee1cc33837) (leaf 0x14267d284))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xdcdb2362)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xea1cc32863)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1348b8)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de39c71867)) (.fork (leaf 0x1e61ec39863) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcf597242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0xba1340e80d)) (.fork (leaf 0x1722644b889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1035ff260)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x18624c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe75c7250)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c728e3)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11ae2e26e)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c437869) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc758730c)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12f8ae)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x104a07) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe25bd24e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1622bc568ab)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x114621440)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d439865) (leaf 0x141852))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd65a5348)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xee19c1b827)) (.fork (leaf 0x1b627c4d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x109e0c416)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19a2b44688b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xee5d53a8)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x11b806)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x122e3e272)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023846f8dd)) (.fork (leaf 0x1de1bc35867) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc3d802fe)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x4e01c)) (.fork (leaf 0x1a625c49883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfadee25c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021e434839) (leaf 0x145683286))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xdfdb824c)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c48821) (leaf 0x2b5))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x111e1c268)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd2d9e33a)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x106605262)) (leaf 0x1de37c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x11e23445883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xea5cd252)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb355f2bc)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11ee36270)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xea1cc31853) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xcb58f240)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x11620c05803)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14e86c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1005f93f0)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3783f) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe45c1380)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3946a8c5)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11762726c)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d239464869)) (.fork (leaf 0xf21dc39867) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x12581a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xde19c27847)) (.fork (leaf 0x1422744d895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10ce12422)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14a864))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf25dd256)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbc5712e0)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x126645274)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9a2256c64b1261128e15984a288c3118449844ab86aa0fea137c26f04d6099a254c38d072a02ac1e082748943248c098841d066910fe139843e893f04c41d7449d91ae22fa24dc9230b8e1842249c1791245120e004889b11d2242a23fc82d105e09a223dc7810ef609f223cc8ed126111de49384f30f021cfa22bc35708d1110e3eb8442889708bc3e484438fb209f221fc27104cd10ee2e3882f0b4d10e607480eb04e910de22e843585ca0b8c133422f92521f1411787c888670af416182748863366c6d54347868e2fc2217c34717dd10b61a38bec88530d1c5f54427868e2fa215cc2b91619105615c8b0a88270ae4584440f85722c1a1f9c2b916090b1e1638afe87d70b1c57e43d5858e2bea1e9c2c715f10f461638af685930b2457143cb85922b821d8c2c915bd0eb61648adc87570b2456d43a980162b4a1d3c33d14f50e8e19e8a7887430cf453b439d867a29d21cdc1d714b10c961928a48872f0c945234333866628ea1a4c33314710b3e5158349059e28721c4c34914310e1e48c853886f32484045833f01b90dbe13683fe86a3248c30d899d0c310d3e0708920869b301438a8c06868f2f940008be6866b05d449140359242037401a80e2861f1e744944059924e0a9402c82ac860b294452982fb8a6e24a2164cad705122b62163caf315ea04ce2e689230266173c49642b996020a5458142b78ad6249206ccac315822a544b38a9681ab2aac06a8aac8017002c55e8aab155a076400582fd067a2af406c8a6b14f62a34005833d03ae2af406c8abf15462a9454a8a97151229e41a68a6883b329fc4b240d9955a2aac530895f14c5002e1a780d9067a29f417e8a6f066a297c1928a4f03b20ae416382c905f60adc0058da91b4e277a005c00b13d90ade15b89fa85f70c1450242c985f6284a163c2c914450ae615c8a3283b30c3c52040d9867a0bf40eb832506662a445498a7f14f629ac5368a6114c6296c5248a3b01b20b3c1638a1b143a285c50581d9141103665158a25144e03641a3434f867a0bf40eb8aa715522a5454b834b151a29ec536834d94b229444ac8a5286972a5c54a8a7f12c50d261a48a0704fe28221a4c2c714150d1e2c48920867b29c41468a7285fb075c19a8a5c83af0cf41a382fd059e0b1c5168a2f144e286c50e8a171416075c5044347866628f219ec32514950cd619a8333061e28fa19ac32514990cce51a8003146d0c96521828714890c3e15c82fd14610ae616482b914410b2617d82c914210bee18282fb14050c16182830f1b4e36944ee430f801627aa182c2b713f10bf615c82cf143d0ae616482b9141d0b2617d82c914010bee17d82fd1b4a368c4ed42fd801627a217dc2b713ed0b3e15c82c714190ae616482b913fd0b2616482cf1b4636844ec42cf8016279a164c2b713e90b1e15c89fd058e0b246cf8d9d13a90b2600589e2858f0adc4f842b985720b1c6d08d9f13ad0b1e00589e4857327cc15bc91b13dd002e48b89e0801300244cc800a856b00244cb800a856700244ca800a854700244c9800a853b00244c4800a800f00244bc800a800b00144a68006852b00144a58006851b00144a48006800700144a38006800300044a28002851300044a18002850f00044a0800284ff000449f800284fb247448c893884eb246c48b893684d3246448e893484cf245c48d893284cb002c48a800884c7002c489800884c3002c488800884bf002c487800884bb002c486800884b723fc005425991fa002a12bc8fb0015093e47c800a847b1c84003422f8e3a001a116c71b000d08ae38c800684531b8c00142258dc2000a111c5db000d08862ec8006843f174c003421d8ba2001a10dc559000d08662ab8006842f1554003420b8a9e001a102c515000d080e288800683d7143c00341d989c2000a0ebc4df0005074e00384dd0009071e00384db0009071600384d9000906fe00384d7000906ce00384d50009063e00384d30009062e00184d10001061600184cf0001056600184cd0001054e00184cb0001054600184c90001053e00484c50015051e2508008828b127c0044143893a00220a0c437001104fe21a8008827b10c4004413b885e002209cc351001104de1a78008826b0d3400441258692002208ac2690009044e133800482230994002410f84c60012086c261000903fe12f800481fb097400240fb84b60012079c2570009036e1158000818f08a400040c1844a002205ec221001102ee10f80088173087400440b784360022059c219001102c60a38004815b051400240ab8282001204fc13f0009027609e8004813704ec00240998272001204bc1370009025609a800481270454000409182260002047c1110001021604f800480df026c002406d81320012034c0970009019e04a800480cb024c002406381220012030c08f0009017e034800480bb019c002405b80ca001202cc0630009015e0308004807b017c002403b80ba001201ac059000900ce02b8004806300d4000402f80660002016c031000100ae0178000805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xfde1fb892e87f70fec49745a78512169a113c007044d0ab6156892685570aac49342a7854e249a1ffc3ff125d17a639d89268bbb0ad448245c38e7e249a004c009121513e645e893089831aa4492445f918a24c21e6c8c112610f1e45f893081bf037c49040dd81ba24821d8c45f12610e8600484c086670f1c1e6893a8087010c27c892683b30ec40ec8acb159a2b0c56080d90742076456580d915822b0c566859b155a2ac454d833314fe0ada1d0c91f01e224845558ab115360ccc53f857683b3170c1d08aad155607641d08aab0bd2170c2ee8333153a2a0c1ce8573060a0e5c1a48591071228544a88a168bd30e8455585c3123e2a5c54d85dd0665076654a8a9b03b20cca2eeca7f014d176e13b827904cd176649888ef0c96156a2ebc92d092e24b409881d68bab2484104804f01b9174e5a08627168517461b0826681c7038c49045cf80ba09d22c8c59114510e861d08ab488eb11d46b745cd88ea35b22e1c3a1156d0c161828a548ae715cc532454d83ca078c49382750472153415645b78e7a249a0e8c1cd12d607422d9c6fb0f990b1662c82c518b516be5c68685171d167e65587db195916765c6868b171d166649382a501fe0a9a27ec9230d9e13f430d4597979608445e4459597362e344bb8b8e8b2731643c18c5a8b0f1f7449e42a98552249a20fc89f083e24b22bfc2530771155609883b68a13249c22ec2ad129e0aa2215c091011e0cd202ac0550a1224821fac41d07510f6623d83d904f905f60be8922876704b4363892287530ff44c183f4874708e41e083908737247c068894f01990d2e460879712510cf6277873a8423249419e82110da6248a19ec6d512410c5e22e893085fb248c2e5852e8593047c29842c786ba10241c642b9876624b20ebc42b0aa9039e18b8c9681ab1e7c3cd826881a724841a7895d01cd02be62c82d118b5002e2c9859505720b1c1928af105920e8c1cd800b03ae0bf419e8ad315822b5453f834b01a629fc5618ac114a2294c057857f123d034e52c8a6d01aa29fc5618ac114c2298c06985871241035653d8a6914f22a3c55180d515710e6e1cd8a890752036454f43a3875203641d18aa31576002c56a45958b062c6a2c9cb1d16550f2e2c18b18864b0f2c2c983a115760c941d18aa48b272b441d08ab515562ab45678ac312d22b021d0c32515422a7c1a58333859e2a12192c2cf07362a2a167c3a10b26165419283330b220b3a2cac30514ad164e2b98a668b2316444908a250a12289a2c8ca2500aa289a2c7cbd7000e2f622c6cc13000a30522c5cc210e6e308a2c4c589124233741a18cda8b13336c40e8cdc8a3b34fc2058d4088eb14746b584751ad1147628e89308b0b362c15a8d8c874f364c0048d9487470e6c54783a70ae60bf4535439b87461614182839a8b0b15cc534430594a20c1448f807b14a5160e58789250bd22c421a6cc07069a24b412a8c048b030d5425441fb971a07ec5c7457394c20234531417998a6319c6348c5918b631344c28c4482eb172c36384b2812f248c0ba809702f115be13e856d851a09d22b5c24d04ee08c21ecc6f50e850b7e69183d91a49087616f8783124d08164918615043a081413e4567925215944e587ca8acb1f0c494421d924614bc10e86148ac70b8416b82748ac332ac65687e11251156e49888bd1396230a2acc08500da072a1b7c92f08360dba231c4631261155e18c80fb063d155612983ae8aa717a4492454d924e07840f181e704ea0b4c2a6893a8a9f06440c9826680b3249c1568059072a0e34089854e8aa30104065454f815609d22a6c927080a0b5415640558a160154491454b87820f0c13a437586ee0dd4133454992521bec3ff879d11a215022a3c9290f9226fc3e5454388660a9a2a0c7c5125114f60f282748a73227429745379a4621ac692453588860c6c299c7df0fc609f2298c1cb12ae073a205c40b125d09ee13d83fa8a5f184449140a99242022405480e28a5b24b412583c10a530ee44b683b28a4f204440b893c8a4b092c195831a8a4718dc31d893c89631ebc25840398072247c49285688a431924323851f8e5e09a228ecd691ad6236449445158836145228dc691127914665a38b5a83d32e340f48b8e8a2f177c24d451584a60aea287c92d0b92143a289c6ef0f95039607289208a231f3449444cd91ca1332287c92d11de11fc286c85b1382217a283c5e50a0716b42d343f9925e0fd44c683f88a030fd449744fb9aa60a8c6aa44f19a46349443a887704f913b6073892089d71b5c36d834e89d3239447584c481c324844ad80e0811b02342a4892089cf31f464944e599ce0a7467444e19aea1382271c70904f90ace1598d7e89c30acc6be445d88ce25d422e44d989b2249a267c8f5099d137e2f086c50c42186226ec6210c4a24f226dcd23078a349226cc74d0eba1cf226bc9270e76270c39c42b39af20acc6bd44d58e5e1eb437486e689a7194c328826889a311fc45e44cf8b9619ba264c9270efe221c39e4257899219bc12b84cd91d624f2265c72b097105fe0bf8922899319e44dd8670898f18444d78612898b1df43bf893c89871c3442b44bf8e2a24b225ec931032a12f2255c8950955112e2258928897b11cc23244bb876a26041db44b98f4e204c3fc44b58be617ec1a844b38c9623bc33744b18f5a) (ReplayFast.packedGroup 6 0x178e2ef85e304d11d765b68b808ba3174449745c38b6e26f42e14417877a105c1db47578df6080e2f482030c0d1d363c7878b12791a3611d89288d0f11ec34686868e93248c44e82fc8bdb17b42f582688e8f248c44c86250c291436286892c8bcf179c2f2826886b30d6c1ac82668e8704b41a942ab854e25ec15547418bca140a39fc9290df61c6239ec823104a09a2378c6f10c6d0f661ec89268e731bbc143405b90461ce202bc05700b6033a39dc86710d209f217dc2fb123d1ce637982868ba30fdc4b883fe86bf0d7c2e8472784a218421b8c37306e2099a294c52912591c9601f814b0be11c8e40789288e431ffc494471f905220ac1344687898a1a1c23d471d8e1618da37ec805125108ee11d86fd124d1c6e65c8c9f1902322a38cc9290ffe150238bc9250bc21acc2604715924a15ea388c409125e0d541b74485925a0efc24283b88e13102413683fa8e0f24b424b812f075d1bfe6818d14885333dc66984288df332bc6604427884e328234dcc8719411a466438c9a8d17317c63a4685869a312233dcc351891163e61a8c4e8b17163c2c5467997262ea2335cb93175d199628e8b7c8cc72da45be466196d22e0a287c50f16b516965908b3887570eac599459796422cca2c6c5850d3632c22c2c4270d223272213c4270d163222213c3d30d0a31da1e9c3970b2e31821cbc34d0b1a312a1a6c34d072e0f4c2138bfa869b0d3461b43978b0a0e5c33d8bc08b0b160c33c8baa8b0715bc3358b948adf14743328b7e8a3b14743318b6a8a3b143c3308b5c8a1f0fcc2c18b4887e70eac1f98b3487570f441d58b22806f003c006827f00a209bc01b44ab895624ba170c2e10f121e4416b856e8a0f05640a8850e89f70a2441586510a0d12be48187e6882b240c2d24215895e0852167c2cf08290d261678ab10692161456443d1859e0f4428e8ab288eb13ec23a46a18d4211d2352c4fb0d491bde35086a48ddb348469846e99a3e34c2373cd211a5d1b9668f8d2e8dc733f468746e199fa343236fcccb085d1b766548cbc8db7329c65e46d7995232ea36acca719751b4e63e8c948da3315463546cf98ae31aa366cc5718d91b162098c40868f2ed41a346bf976e0d1a35acb8b173d1ab65c48b9e8d572e2c5d046a996c62dd2005c00b16a5105655883d0859f10541678a86882b2a0c54e43a79b060e9a1f5cd81074d0f2e6c18d86871336046c341d983b22cf2005c1d900162cfa192c3891649076635483cb082a0fac0ec832515dd1aa61c48b288d4f0e2459343a79b0a0e9a159cd77056511d66b384748d4b359423a45cd9ac61732351cd610b9913ee69e84fa8d4334ec27d45919a7216422c4cd370b2115ce69a8572885f3364217442d99ae10b2272ccd509ca162467044e589ca33b234dcc990d233214345cc730d0b31742cbcc470b1b0d3461944139802104a207cbff081d0f565fe83d48b172fe41e9434d884e162c2c68bf7069a30222c6c58d182d162e2c58c24868f2f1c1a343ad978a0eb21cecbc30739163e5df8396884f19ec213858f177a165c5e6458f8b1e2f6a33dcba70cf32e44335cb7b0ccb2d9c331cb590cc32d142c1cb3107e70eac58f43d1958e0d221d5c5850b060fcc1e88ae9158a0eaa2c1c58316251616557851d95062a62182ca17060910c650a8304874f10c41d385851b210e9e1d38d98886310c428e85851b1d14761d38d9689f713ec6a8851d1a8d13ee27d8d5a8b2316446a7851d1a89164627d8d588ae715cc6a6851d1a8515ce27d8d56885f10bc2c48ce4885f1394678442d885a1624671442d89ca33ba214c4290b12337a214c4e519d5104e2098429069a3042214c58d183d104e2c58c2c881f103c209834d181d104e2c68c1c881f162c61543d587aa103c1a68c0c881f163460d43d58b1630a21e9c3d307aa0d3460543d58b1a30621e9c58b184d0d1e1a383d30b2e2f521e9c58f17c50eb621783ad0b2e2f4a1d6c58f17c10e76216839d0b2e2f421cec58f17bd0e5e21483970b2e2f3a1cbc58f17b90e261c4841303b22bb41ea43898b062c5a1a4c349081e0f4c1d68aea8693160c58a4305873a15cc182839706920e242c844f789ee010c48f465d9a92107c6a5443799a2333c4028928868720741a18920869711cc23e834a825724c42468436822f0a240a4812b022d161e6558cad0ac2161a143c0010e661c343734071850e01dc038465b924a15d232cc92d091a15fa2b5c0010ad5021e14380a3010e01c229cc5751249142e02789230a1614e2281c2890a0508c6000823706b208c228bc5171245135600084d48427084410946559262234c41488be88770a2421d43a9875224ba321c32312ba0c7231fc9a70ff1038607080e489bf137c49140a1851a028230ac61512451196232893088cf119c49843af875e24b231dc0070dbd185e30b89228c331864491463780021b9a151c2a3115118ce42c892c8c43215c49644b790be24b215ac2b5096d0336066891e8c371f2c49446138f8e24a2241c8170905184600082308c1b1f2449446078e86249a300c741124d0d4e1448116853b0a741a945f3850e01c2068c0d1123d0326064891e8197032c48f40cf819e247a152c2a5124d17c613f803682f705ec49143b9877224b21dbc3b712590ed61da892c82ef05dc491406b800601aa1fec3fd125d))) (q (ReplayFast.packedGroup 6 0x1c05d89290f3a24942bd82890af209a439787ff0ff21bbc2ba8921112a107c2b4891f0afa1dcc496841d082204ec49287670d8e046c1a98133098d04ee4488637115a22e4288832f0652218c1cd886d039502ee49285790af624a43ce80bb110a191446b817d125a11fc47788c6817724942b4891f08ba15ec144857904d215d4490857d12521e7413a843900820e6c06781350dfa02ec197813b027a1044496847f050e1a34154413b83fa24ea05dc9250ad2247c020857b051215e41348575124224a43ce86bd0396235c28882250d1a0e541c682a9028604ec047805f127602ec0bf4007924e1cbc3ff86ef0ff21dcc4968411102e204444d832f06521f8449d800711521f3c3a588830c0d22a608d839891371af444d451392521ffc28948a7811a022c0ba48a58076034a441c889110624f244fc11b0391226e08d839986a60e641c9488f800609f23e0c92d02460d4c05582b88ee71e7423f873882fb10740be8922839707f40e546bd92521bcc46885108397046c0e58393028e1dca22ec10d0222117205dc9250ad2247c32586bd10ae02ec0fe817d03991af649285690afa1f0435e85e1111d02ee30685750afa02ec05b887300660d3a44ac28904d21cbc491841d125a11fc421892882ff248c024820702fd224641486f0911f2494363864b098105f649286c70e2d05ee491817b12a605f2442c11906a602640e5487f82360e32378c72f0de121f62a983fa90f700cc06948798402072202bc5690afa015a436c86d124921ce2b4857d0c1a0342438c575124118362b485750c1a247a26ac70109a921b6363871690d715ec258457790d200d42ab8274814f029c2bb8920847b31146318c650b2630c433d42038c0e080c11e827c90d32484074808301c5032606480670195219e19f808b0631027e0e4809f0399219609985cb0571218e07680ef1275217e08a827490bb0f0411c838a89a324c447784d090b703641e884b715551f5e23987d690b3038441388578dfa0d0c3fc4855817a02cc2494815852a09f23e7c71f0de11a0e4928568886310c43e74437886210dc40a8c6918f6318c341479988621e621c4c43107111a8621886a08dbf10dc36f4429902a10dc2144573886215ca272c43709c91a9e32e86a68b171dc42c5434d8cba1dc4182834d189d0f563b883d48b0719741828583175d103e3b8840e8d8b1dc436243258cba0c920ecc65d03b10e5e32e8771060a0e5a342c3050cba1dc434246658cba0c14332456f8cba0c142b74585860a1dc432e858487a70c1432e877107a631d21d5c3050cba0eaa429c3050cba160c5d4450f8cba0c1428743f38cba0c141f943d18cba0c141e840d98cba0c1406c451d8cba0c1428e8b828d53002c35444278cba1dc418284268def10c437b4475886211d2352c4310d49164621885908b1310c42c446e3902a1b8a370c8150dc110b621b842c885f10dc666842e90a3205467c484f902a33ea426c23b1251212e09783529093094418c484584ea152c11c838e8f4b0d544964699925209a43d286ef0a811a5e34c869704f912fe41a829d1275095612a84be90871c343d547a58f461e9413442e198b20b8462d4841925e10940a58500907f2e340fc8b8e907b24c432588f109f120ee47785cb0ced166e561859b158120de182865d07e6146428785d3165d20d615f82c1127520c603d8540904f247c0658957019d207e1628c4d185e30e240ec4311a3a1f3437686a50b12206e15986a309c2203a404c671136a19ba396c7290e5a09a2005c65d163a20240054815925e33cc1b18cf48cbb2b9408f8ae6886319744974305860a13dc21847718ee224a2407cd89074d202619281d88ff724b412987f788360eba023c047007217c20ebc1d7125912de56180f1158108ae11584b68feb16ac30247f3883a1002116c5b7045a17a2263c4c7124512ee2a584ba845708ac31047f19246187c2df83508c03249c23d86008d0731e46488ca30d051fbe09983508217042c30347e9924e1f9e3c087a885970b2c13a47d7891e11a203fc07f00e51f4e201893a8fa3187c13e47cf9a3a1bb41c487cd9a5634b426d8d111a2d1bae37586368f97345c693418d968206345a147c9925a049c1e184ba8f8f2e343478b8e8f8b174c59785968693049c1db42cf993e32ca06cc2cf01b20d223e1cc39189918d65a0863516851f06066803d01911efe65583311959088e49185c1096e088c30c47bb925a0ae44bf83b68f73341468b423f925208ec48b823e83d7248c17e85cb03d51ede5b28b6c8443248c2df8677044218623dac47308d119d607285570871183607589208a672e343498b8e843732ac2998cac842f086c10b860c843f19d410f866e8f67144410c85408f6309441d747ab8dde18da040c08101411ea649384f3112a170a3ccc92d1a26136c3728d1b1a560e223b8cbf304762fd23b2c3bf0ec916ee2dd85a98b52169a0f5c1eb0c311a0e36e871b0dbe331c370842d0ee119f633e86828f1b1e34496460184fa0f6437a810b93361802082cac31582041408582748f1f169c134478d84a214a2341c68312791dde6518cb680e701cc2f94775996e331a3b9c13b127511de44684768ee31b9467d838907d7342468d8d2a87131bdc2c482b30d460e2427083ea8ecb0ef449d475f8d0209f220bc4171259) (q (ReplayFast.packedGroup 6 0x200a10ac215125d015e37980568f4b24bc451889d0f4a0ffa394c729108522a649888d1104222fa384c709125d1c9613987248aab24b4247855488bb117449348918f12158c3c888148f5b1eb444842fb87c20bea09dc36d0275170e2e189268c8319042d585e50b4d0aae155892680b71e6c02d47118e2224ba1c3c07b070d169635385a4914b235c1e6489b91e20f3244ac36b06da099a447c645078d22261ba8610910b0da449648038ffe200c067892691071bec493486b925e10fc42ec40907ed216e663842c819f247c01f80ce908b1e5c498422b845609f230bc6230c2d16e62dc85a88fd70d941b38266856f13dc2f440a7814e0adc48f47e19242038c4a980e48fa71b7c37042db8a6e24b210ec2db043a24ea276c92101c6255427647d180c2018c0e647cf923e01e41cd47c799661f064288cc309c9148e5a0852316850c261848c9680df01b404281cc80cf019c03781cc8eeb188c3e847738c92191c13440818042007c00c853d010103de010801f15862b0408280f7123e166c490474391ba177239ccca30eea10b238cc4db09e224b210ecc59043a316a16dcc5b18b20b6c387c593124d1be662c898518b510a637c84288e170c0464b470392420cfc02980e48d7b24942f086c709811ade3d089288a3f1cc428f469792620ec44c384648b4324944d084c0821303c42d0891e82071d9408181090a95073e088827480d3072403481ce8d2b2de42d78b81172d1a36496841d076a2604049459d923e2a5c42d43eb8b12213c1f54595934612e22bec7ff124d020621c80808a7b078c29e4567875e03f41db454d971a2e3c2ce86951279150e4938409047209cc01f82a48a8324941348578866703b407783330871144e20387d2889f2e742ca8b7917010fb61b5872687671f1c299827c873f15d44924399971a1a5c5c74033924e102401940bb81760df62048926865f02242f9431d8146029413342fb878a0f7c496827510ea223a154c33712750a9e65b8d2b198e346c2168241909e342211fc2530c8508ee35b88890bb90856212870882ff24b420e83ae812724b420e83b6800f08540038093023605fc4934215924a247c2b442138af615e4134417f917222dc4568925087a113c22a817f124a15e4091847f125a04ec436892282ff08540bf82250d8e084a10ac289124a248c09d892d105a0854134857a844b01ec38c4215924a15e206fc0dd12c2037a09dc1490e85048e492857a8127046c492857b000e0a24492843d089e111c22a81230292024c1f483ef124617bc2bc88b90cb6248445b88ad04d211fc38f8229125a0edc42e83c30872152c49286c7124a15f42b48717098221e403d813a8247001c492843d089e11541a98123124a15e2091c47f0e3e24b41638123081221142b4857d0c1a08541f78398842b01041fd8281104d001e0038289124a10f4223845310d615d42bd8579124209a40bf818883e323c446341cb84aa190a0c4c7330c6e1c2c387864282ff15ec144857904d224a4379811b00ad04f618f897d063902ee05d8926826b022c18f412f8096038203dc07b05f502ee15580410a9902de32288d7118d024632588ef118d023e001832b04e900ce493826d0a85001e494879d0512249421e857b0af209a4003847f0065015e377823b058e249a019c05b050e1ce411d892702360b1a003c007124a1294253843d089e111c22a8453125a00cc1f48057076604b404789230c8a1c5a047c9250af60a242bc82690ad2247c099808f076604bc09685311246192c109807b12521e742058409124e1cbc3ff86ef0a261c643f182031156085202bc3b706a60df2019c92d124a15ec144857904d215d44908569123e15f4494879d00661c7c37988d102fe023c09183b3025a015c4928645125a0ecc09687171245015e491864b0396045413a8439027601ec0f84033925a24942ba8569123e15f405b807b0066191402b83b3025a1c5c4914057924a15a42be8575006624b449083b70286152c1de80bb0122015c49286c70e2d015e491817b00ae062409a40bb924a0d4c0a489230d8e1c5a05bc92d124a15ec144857904d215d44908569123e15f4494879d02360e4c1c681150286152c1de823b027a0f0c21c8093075e04ec46b8531016e144c05d8566827b050c08a89250af60a242bc82690aea24842b4891f0afa0d4c425813302460ecc1cf864b08720fec39b8003123e24a43ce813b11ae22b44558531027a18da10ac68f0ced084e49281f190f21784260417f92521bcc3ce817f075d072e1dc817f84aa1ccc31b4135826a24ea019c92d1242247c00b811b07260e340e481150286152c1e183bd03fa10e449d8125026a209c0208033047e03941a780e10482085410982f502fb04b41d740b78fb60ca417a82ef127602dc2bb413d8cde19dc046820b0d1e07c413e893b0e06049418c413b923e150438c80bb8dfa249c059c041104d001e4928569123e1294253843d089e111c22a83ef07da0f8c003807b017615ec144857904d215d42b4891f0afa24a43ce85490e3e1bcc468892708ba150430986fd0fd618dc12a832f06520a1c4938921123e24b43e0841104ea10e449d804101960a9c05988a4817702ec494879d0af60a242bc826908fe0a1c346811b071902ee496811b0731001e492857b051215e413489290f3a) (ReplayFast.packedGroup 6 0x14645b749a98a32198a4d3ccab195a1efc3ef49a38b9a1382115c4910455268633d865d0d15267e61d8c4c8fbf1f8c3ef499d98c6258c645422383d6088a4a7c959000a0eca21bcc4d086d0e265b7894e854f0a9c1c449958482357c4ca494f96f21a545c0894e9337234446345f3975a0e7203ac0750be5217e191890310bd266665186dd0e361f4c4cbc85b0dca09044cacd1b1a56264e2c4881a931b022c2ea444d83321134133824d849a18424c5c13912752626481843284571fac3da4223844608aa4c2c3df07c209d24c0c9230d8e1fc21f6c2e307d9235646a892292ff13fc30a497d991a327c64087f4835b06a40d6838c92f3020c3f04977809e02943924975840e0d3a2b5c56b04cd00de01f803692e7022c06f4339807e17c215ac1ff06720ad243fc47310fd0b161628c2e92e319ec345496d81be2482447c93111ae223a380c9250c961af2193c11b06a503d604180f5064e0282375c7010dd51d3662c874d18b51c1638286ea92d717142d3471d8de61c724b4c7bf04ea0cae655832b1959023e6558cad0f7e023c10d496782220c6a4b2c6f30e1a18da4accb8d03f22e3a49cc28d04f908be2e48502842f08bc10b827c926700e44ac49158d0a1a2a3c3ccab065232b2340c87504f919fe3c4827c8cfb1a0433f867d0f0e09f22b5c4350ad51a8e35184e088df11ac237893a914711f4468838c901f24e440747999272104c3cc4305914624cc48a8304886324e4218481d9272207221bc8a3127210da41bc933122a20da421c9390f310e2649c83888d17228c345434d92662454421834c8b07245449985828da7228c36944e79146139a1cbc91512660e5a342c91512661a12332c915126619922b7c915126615ba2c2c8a3126624544218584875724541d54853922a24cc429450f922a24cc28743f3922a0fca06cc91501b1146649985188a3b24cc48a851c8d5324cc354400b9266002c5b18b76884f228c49989151086109a159c9390565138649c84e092c7228c63c496192662d824afc93316bd25764518c7a92b711f423983c692b301142f8475f8cfe1d7a1e9c933114624541cb868b127e0f4a40dc9390d4a206a4aac1e916f125464988317032e10d24a7cb9916ca198a4a6c8d11251252e24b88be929324cc48a8b1d0a1d19ae335839c928f2064471494591c6249a4a1c115016209d2488c6fb12212506498879d114924fe37c8c44927324e44968d7111ee35ca49ccd71093235ca49bcb87089d07e60fc893583ea09d2499cb5516ae193632689248b37166c35a492b872a25ac1c847238e46249a48ecd170b1b32cc2c643eb996e0faa48dc2411a352466399873504d1168e498847308c20e4c08d843481e303c42d146798cf2162a019c92704ea010401949178d2210a22cec91512422ab425b83f2822f046c08b43d1922a0f442ce491594fe029a489c62f18a10fae42d83ea8c270d7435a459b8c9a24920f7c43303de20d22b2c9290aca272430943d187a203642cd8aac922324a43ff8510902b24b41b8825302f90e8e11c83a312d60e523efc32b0fbe2052433c253092e219a448cc590ac6316a3b8c39d172e2eb232ecc591122316a2c6c7c11a09139648f882701a21bf441843059086139432e8771060a1634662439d90860e722c5c8430b150eb642183ac8d7f210c35f434790860d1a1cbc843072d1a16421868487a7210c1e94815902a09d21bec72b06fa24ba121c2430c21243e1af84090801243649682530cb2026c1d7490b86a6242621a8460920f24bc1b483fa8a431cc429041f18f4e07c2482c5c9026617140bf892292070c8c0328318893b24c43ce849c920324c43d384f880e30664172808900e123fe08e83c30725203e6458ca50dba1f4c37286f70566203c27086a30b1234ac68d824110b632dc38d88fd8b3e325a3dbcb9b089e16bc3db48fb9242014c06948f98f7e086c001854a8f2324c432588eb07990f66493847b07b213cc2e1436386c624ba30bc92309fe185a31ccb410c722d0a238cc590f22316a15ac47105691dbe39a85050edd23a64968621139e18ca471c7ff0e561fe217dc63d10d90b2e6918d2510ee0bea057cc5918b602bc16548d98d621aec49e48d589fe188c30a48cf800a09f2465c92d0fee106c04d83b891870b1c20480ab0729020603c80808fef1fdc49648c182a205642ef85ad0b8a1f4245fc92d026205fa45ec1e703c224ea45dc6c70402130245cc345106922de48f80e90f9d0aa619c82a8916b17242d34843977608045dc41d9908607644578b3683b307645a748af96822d0c59789731659228e6388c6f0f4224a217dcd2305f634923e8c71f0f1d1c8649387210c0d09161228610893f24b4247849e80cf019c03787d101411b6665b885b0481002636c881711e60022428c6ef01aa18da427c7c10feb32cc65a859f192e1a42305c61f0b62182a371cb8d03ea2e3a35ac93108e61a5a355c6b50d562e345c78b8512ee2de228bc923113a145a22fc931078e26ec22f46e184fe17c413480430fe91b7e36f86e2885f10bc37143d5885e1b821cec39d07a9210e0ec8b508dc7213c3714413909e342a207c40f0ee2104c62146c1881e30fa317c40f187913962728850885b3324216462d9252086c317862d0b0d080610086c1123d088e111892c816f1e7405b48038dfa)))) (q (q (ReplayFast.packedGroup 6 0x17a427b85f102bd2736493897702bd24d62b4891e90a7248404b8852902b1ffc28f89b483af248407f885280c7018c2b480a703ae249c48f85751242014c392826d084a01c448747bb823a14c4058839283af075c2ba8569123e24843ce842500e2176c14482130e5207e2255c149032e04b419341f9925a123440a41d78ad2247c031857503ae1ffc3ce884d084a238c39583ff0eaa273207fc0f301fe0aea0ebc92112ee1094038890e80c715d44908569014e247c0eb864b0f3a07e410884c104021acc35d86b113d2018a0ebc92712ee08dc0afc92100e2099c00380e901061c0a037c7bb1259018e2b4891f08aa10f422384530aea24840388063000e176c0af406380c601e4074808300de02820afc569123e15d44908071067e07e410482110ffe115421e844700a621342128007126a24b432c890d03ae094c087827502be1cac15d82d109560a4430349358c9615e42bd879d084a11fc4778091119228ac0798569123e15ec0538255018e214413382130296172445a80470cee24d41644a2b8ffe1e7442682bb11c61cac24184c50522149c443860683f315a448f85790af6029c2ba879d13d207e23ddc12707861eea4fcc64b0e3e27e211fc1e3145507e622a843d088e114c25284a71242014c21284f1067e23ec4b680eb011a28d4325879d08fe23bc05b88e30e521dac3b482130b9222d43108673059208fc08681f8946b24b432c890d066516f62de85a8946725dc1334a31863a04ba517c921067e25ca420c425108228b428044e1992e25f438d87c1085a1382487c237121e28b60a48266945704742984a2986ba0ffa394c82d0e5127561e689d3078d26964d284c083732e5c1d6419f833e06e423041ab838606ac23045df81b20f4455685df152d11b623689d493eb18bc4fa4a2780d209d2512c6c30ced210e64f8c3b1085107e20f892e8b3b247c54b859c9447319c3694a2199021a4250fc6790b5e0b6250ec93106ae12342304a1985b2199450c4a1b8b2630c250cc5af0cf1220e44185e8942f1bec3a24a1586ba21aa3a7c9270e561d3c3034785988a164c4b8467d8f0a19f2509c9210ae928460c7821a941f086c65946d99a021b5c65287d30db1210e626899c88bf1c7c22f43a78766000c4ac42b385660e9a36cc6d91085283604180e49417124421a8468805f11fc048402b805600bc0704a098b5e19aa101c7b304061442503ccb3085928163608c50917b0cdc45e40878336021a501c435065d0bf617e89228f1f17b43c74a018e7a1bc413449eb91a227aa4ffc9230b9607ac30c862904f927362058606826b124409a471d88fa234434b42fd8bda0bf413445058af615e438f871d04d10bf628286c705f9028e49080a3139927f60538575116e24824fdc8d1012123a649685cb11d117062e0863293f323440f8412b891a2544095462b8d2a17ca314c6290c5624f24fbc0d90b2d27d662889f398ce25821ccc9c312c611c433d83990cf127c66838d171a5a162423a82b3074e268c2b98d2709b527be617858293db01c42b5484f8d36213a4f5c821012127a640988e2939b022407248e9925a23d438988e89333012c035499393ce26624aecb6516da19844e64835994a32da2c5c08b0fc1160e2c7859313850b665b2856f0cf225542c541ef917a0b642c141ed83de07b441a491d923a349a460c4131a36136c69586ed13252056009800f10292146397818b10a11afe0c5864f1181103e35f840e868f0d1c20746c58d7e1b121e5c3470d890ace15983ca8da7257436949e792ba32424b0c95d191d07660ec8960875b2ecc1d6495f969a257a47bc49911ee24b2485c90b126108ae0ca822a92cb15d449247959046259238ec7950e39252e4a5892c8013228400445df8aba249201bc0a5006d01c605180708b73177c2dc42fb85f624924f2c647104a17243a0497d92fa24a24a1c085128525d61ed83dd08711516490886312ea24ea267c6490a8a1b1c267412f924203ac09749e3833201dc0e449e184220d3a429c439069d01d603e80748b17214c2c549af935e348a4cbc7d3196e265a4dccba30be5160e4dc853c873b160c1ce49df8a321982270c2411a0a346c68b8d2b1a4e16242704173924221a42bb80d304ea0224022826682e305cc0b880d2844f081c11349dd808a09d24b1cc6512c5276e10884c0938310e43f049898482210a3fec48d0a590c8e2d78b96839f073c19145cd84a62622270c4750ae60acc2e683cb09c20e9a2b6c7fd10221fe2278c9c112410f866918d2509e20f841ef856c81bf037c490497392e6248206fc08b0412037a4eccc451899275e42d82411039263e2098d1a8f1731643c58c5a8723203c645871b1a46349464f885b07c221dc120808f0b1a20721c5c391131e0e2a33fcc5918b611c433f49d58902118211ec9630df208f24e7cc4d138527361c481e9172d10de6228593086d041e08381029207218c41347df97620eb2198c3310fbd21262468267086a21220e7c90300bf017c0e749cb9696257a4e2c08306620c6a4e1cc6312c527061048378937f01e421949bd9242120418888630fc126e616988bc936f165c28c413d832e0664133406380c6021409e49b586861fe24d9c7ff0c7d11360cb8451089926be4c28d24854f325c170808f18ce1b544ae87d3191e1b9465182a6935b) (q (ReplayFast.packedGroup 6 0x21e400586ab12422e8c65f80531a02057c02387250be226bc6178b1d09ee0f2c3e285b7045a2db43db87830f021d541d98b810fbe0aec4d387f9172e18bc129879d0be634446af8c811a661282226c927081225dc43f89ec864321bc151407580ea099a0afc35d049a28bc25284a708e6248402989ed089a057c3b4887f064e11b447b84030266218c4f0866e822324840298425014e13d4123832102220aea3b4c24d02be113423044f5924225b43f0820701de03ac21c811d071a0e3c27a851287f310942d383f88e831e4c4f446f18aea0cfc49040ad815a026c0c044f587ba05140a183db087213d413a45a78aea24841ae8063029605244f6456b88fe22d22a9c921116e080419e4075827a0c7403a437f905e169a19ec92100a6276c1a74335866a1794212835d10fa0dfc19e86591046084a19ec575066a10941ae8553042a249c43e840b06790cd61ae84250ed21d04212856b0d662694490805309821da419a857902460d74378873d07f60dfc32c47418e12249a378c5790e82035437882128ed315ac2b4891f0d662694490835d00c605240a589ec8ad71da42b5835d084a15e42bd873d07f60dfc32c47698ad2259448f892100c60d740a4814b13d915ae1ae8063084a15ac20583fb029605242b4891f12ca27b4490456b92ca2484029835d084a20343b4856b094a129c4b2892108e6018c10086b9123e202c406835d084a1c244b2833c9017249c2048977089a202a3b4c4c10af215ec19a8741042603543788709124d1bc63ff851f0de21da43fc433584220cd219ec6fb0ffe0cf449084250eae1d3c1298851125a2794109480d80c60d744b28921029605242b489ed123d202e493850903da14c40e8811d137d15ae239835d00c61094405879d07f2234446388f7029605242b5843508d115ae0cc856a901710941fc835d0296052435a806306ba06642b545f1814a17c2404c79d13d51f2e27386d4858310141608508856b129415a41ed857a0b0c0f6475780a60cfc51a440d8d7610320f6c1f303d9122e245834507411cc63ba861c8afb1cdc136857d0ff11c663ab89268c83157454b40ff8b921902031c84d00c624c407f873704da249c3ce87ff0ff21d5408540ff80c603fc1b183550bb224b224ec9310c8a1272381c9270ffe223419e8a008ce324c432288d713a9019e29e806704e9045e0c8811689eb01e405044d784ce153c08b445f901a13d426b427b9262234422f40ff80c624c44b280ff0bb220bc416821281ff1094490833f00a603fc426892d04a615a448f87c9087209ec0268083014e1c0a307c9310c96226a2f4c92d0262024a0c3c18704e917762bd871e881b202c20644a39262191445244a1987205e462989610d9a328c36986dd132d103646685dc867b249c398833c870b049c21c437b93b60372168c43903ed0a6649084c1121e0844044896c809b09d4219804d057509ee49387ff1081075e10484a081cf24b468984db0f95036e2a983f8815f144c1c940638ad2029c2ba8921123e2e8c0388a9708e60d74031884d03ae1cdc06d826d081a176c48789270d6a0a24255832702361ffc1f38121021634cc057810f07261d5444689350ff102be49387ff021604cc6888aad01b21a9c49084b7148228bc5bc81d916e62e143db87df185e18bc65f800b0d56103c0298d5f08721c0c47d8083042205ac0ab8275015e2cbc5a0800305a201ac367894909ee0e242f48b1d0be622343328c391a02287c0bc85830da609ec04688f701ce202433889930a621a4c38c427b88c21e843aa87f883af15d4490891f00e20cfc1ae8053084a03fc13d823712ee243c09e8267064e04840eb843902ae1c0c0fb828b010600cc13a829900d509ee03185751242247c30784a5094e1094029833f01fe01c4239835d109a249c3ff8841018e09ec212884d1242014c19f89270ffe2104063835d027a052c2f884f710f2135a13dc90f070a09ec1bd8403137a118417483030e0603ac2518862870b10941ae89270aea2484038884d00a60cfc031860f0ffe2104063890f08e60fec212884d1242014c19f8841094a129c07f835d07d2102c20183850bd226f427b84610be20c0c21a890b0e06048421c44a383e6128a487c14b145921e620583fa9083249c15d872b0f06042a307c071067e0d7402984250c1e25dc487460f924e1ffc426842507fe210420580c71469151617d809b015a05ea085c10b124d0cd6099860f06690a862d38741023e0e4a147c6b310f10a2e145828f104d07de14d82a1104d04de48f89210a8a218c09b882683e707dc0f9827494872484431893b040e13b2520cb1d0f892436496848d121928be4908053041228ba51aca35124d28fe36184c0947b03bc14e4a3b9a66162251cc127012528de4f28268946b0aec39587830c0d28ae03c80d080cf01e403349cd891224ea4e4c92d091a1fea49ac92713921e7c06a851f067924260ca849108c110360cb81990bb50ad620682b48f8b16944e587c512bd14060ca8473022e0a7e248890880c70d7449a879d0aea018c2f28553109a10940538213053e1cdc13689270ffe1fe428082790002057a280c3fd08161d54303429f8aea248403185e5042600040538553084a14044e685751242109402980630aa6179405385790a0221f42058213000221343ff851f053e) (ReplayFast.packedGroup 6 0x1c451940618f3a0184498433d924e1cac1ec433596da2e1c3db4323925a227447442cd8266192c4908279087209d43f08049011a034c10884c10cde239447588d885830f443538b3713962dbc28e832300a50ade496825106d6252a158cd2b0b12206a14cc9310f3a0f1a13dc56f141109e649080e912f1092664b8436848f248455684b7075508561af84d6841f1a2434341f9925e0d5420e83fc83db30bc3c241cf8d6e1e742468466831b0da40bf418796822d0c2e98923031a061a0c1c93111da24020c0ca15125d05de45588ad0a1903e6490854b0eca012410380f9069d057e3fc81138e66084a06eca97123e248455684b705b1028e68988c1125901be400874280c7193435e405387a21a9c59b89cb0b2e14644ae8b650ade0e744aa866a809b249c4468882808f01341b18355125a17640238569123e15d4490827900e20dd2026c0470aea24842b4891f0af615e413c8063009a1e74029847f0c9617644ad89ed0512046c1098057050d014e023804d0f3a15f41a185751242014c2b4891f0af615e413689270ffe09e439b8063084a24b4325806f04a6027424281130ad2247c2ba8921014e028c044860d01d203b407780dd0a96083c27b41138bb60a2410986ef0eaa042a026c0470aea24842b4891f0af609dc13c873700c624c409e804d02261ad44f683e7051221fc3ca82128227011c03182790aea24842b4891f126201be21281f913d9013606a828913d9011e023804d00de0d8c24e406f808e24c4026806f0f3a19c2088c54b04920ee2037c06f0ad2247a037c0a7125a011c498804d0c8a1acc21289410aea1264490806f0a5a014c19f825308720aec1dc8485069e0cf43f08207041e21f40418513059a152a06dc11d07860e3a026c047009a0d8c1aa85d91259013621280db081221f42b4891f0af615e405385751242011c498879d00c6192c13d84d1125624b41e083bf078610e40888569123e15d449080470af624c43ce85790c96134449680db0812018c13d892b07860f0421c842510fa029c471834304a60132088c509086622dc2a981fd03fe22e206dc0a70aea248402984f101b5027649888d10139036e5b28575155a036435381d916e224842b4891f096e2a5c5208b6d170e113c35486ab185e1b1449387ff0af615e4029804712621e7465f8d5d00c610945bc864b04f61344680892d1a26136c19f825310820aec37c87410e561e0c37a8c971a662c7441b895d0cc6036c1d6866b0c5e30e436781790da6264c2c18ba30cf1036e41f83b300061ea42a5892a81af08fc033404d8aa60132056c44300f6186a04ec71f078d01863d0879d1211011e023891f0ad1011e023863d0aea24842398061008e19341ae8063084a0274023864700c20d7421287ff0a4202b43d087f904261bbc3848755021502b6030835d084a1c24023864d0c9611cc50e892d0aea0d741d884a708c2109403088790c92191c490833f0ffe014c0318425014e15ec10980d50dde1d5c3a78703048e0c4427a409d924e10244bb82b50a12100425381ed0a62046c4f6409b823614c2030c14b0aea24840a4835d00c627b2023c0ad014e01843d0835d084a026c02385e510fa085420589270ffe15e4109851f0dde1fe43aa8606808f026c1ae842501b6026c03080470d6615d4490805306ba109443c809d0aea0cfc490409d86f60cf406b809d02bd036e3848926815b247c2b4409d8af21ffc029842506060aec15e87570dde084c37082890869026e030814b029210d204ac3d707b6218a030c0a701b6249c03184090a120b0c15e842506ba21f416080470d6615d44908053066a018406d892700c61024284842506ba21f416080470d6615d419a84c10422044415f82c3057a1024490805306ba10941a282b10c22243c0c088c308de060c17d809502ed018620084a7094a13042b4821100c2027404d84390c220ac419e4061857e2484029846b08de290c4318061086602b40c1811307150186030839b05f6215204dc92112ee014c212809d058e060413382fb0855025604d809507150606490843904ea01f4276415f9242014c21282fb10a50276056838f013a044e04a818082232484029824d0531036e05383dd008e15d449086b300a60cd41ae8063084a0fe425082fb022610941ae83dd066a15d402386b308e624840918111011a0fe443c85790ffe014c03185e501b6179c10a851f056e057a089c4c1067a084407680ef10a6025c24982470576073c0898481091213de289892a856f1bbc15b85f089431e4c4f4444d81da03bc116843887f315d4490835d00c6052c0a489ec82232484029806312da0dec10785e5022203544f443dd8aea0cfc490422d823a0e341c783dd0a25011e2ba8921066a0d74031842508e608b425080a707f210942d3835d10f208b402385751242014c19a806306060aec3958783089a1ffc1ae8425051221fc10984090dde1d5a226c9ed0e4a11342f844a1924e1024461887d0a1210cc2b480e9014e154a226c4f70b850fe611680470aea24842398053066a0d74031842512da083c05384f50e82261c1238967057508b62ba833f1241011e2ba8921066a0d74031844d0b4e15d4490847316ca0cd41ae80630de20fe42538741192e04440468083014e2ab406c86a703b22dc45178b79170a1cac3ff842506ba))) (q (q (ReplayFast.packedGroup 6 0x32dc645885b193e10bc65987c10826346c3768d3313e210a4348868b01fe19ec5bc8867188903fe49185d3165a2c7434583d30cf61534622876d0e8d03ee170868b015d02fe35f80be818f247c02080eb019502f61008569123e006c04f807b017e1a7c34e86b10d7615e42bd89230bc2234438f86bf118e084c26686f3113215940c488d5066102e644c88d481271bcc1094089925a017c49189250ad2247c25b8575014e178416e8453087a111c22a84a5094e26443ff872b0e8215b44da82fb012601c432587010d8e080435d86b113fa001c21f80bd011a022c0448201013e01ec06340898112248c21c83330496219407d8256811307dc1cd872700f602242a4803f104e102419b8293095224ac00e80450eca05cc05c806a817b15a410089fd123e01c42ba80a7109202d404f807b018d024e58e832503b2248c2e98b2d166e272c5b989250ad22a5c2ba8aad106e2dbc5c3844f00161aac5d187df081e164c617862f0d9e01cc61c81790da634cc3a08c97088e32fc4c880dd0b06279c65186dd0e36216c2178093111a02bc3c287fb0e021b1c09984b4812732fc3ff872b124a1d0416e88e3124615ec2bc8d330aea15a45d18b2d0ba62c7406e8c2f152e2ab441b80731872160c64b832503b22cdc4e58b7316de2e1c22787df0c5e05e44f38ca30e36002c355840f0b261b3c36986dd10b610bc0498c2f1a2624b43a8876b02161e1437d8d0109b602f2049c447132203fc6178925124617843c2876d0eaa1fec38086c70b8604cc04940ff815e1c7c16e892511c61cac3ff857b11a21bec085874b10a2084c26985b9040503ee3128350818f152405fc4090f7502d62ab89dd07b102be64b871b10b6344c4968d010482346c37684db09c1024e2fc861c80e70b042f9405f85ba2c7419281d90016114c21e844708aa2e8c4928cbf094a129c4c889291902011c6228569123e2a5c25b83d10f8a2dcc355805f124e30bc4718593128e1d041e580a706861b445568c9704f2139c41b800716de2e1c22787df0c5e3144633896119461b7405f80c70126192c1a18579014e15ec4938809005e11fc39488d70426179c45a811f059201cc2e489270e52179c046808b016901ce03987e101da02ba049c92d1a261074125818709b61f241fc8439009210043f0817301c232ac0448b79071232dc01c85f310b630e42178d33189a1b944e18c8b193e32cc3e084131a3627c421486910f0a2864597816b02ba024c20b806b077e04da063c991094e129422a8447087a114c16e892900be02fc4928927014e1d044a38569123e238c1a18279000e15e42bd8319011a022404580c70e52084c2f389050169031e0278643125a05fc2948127022a050c199885f02e600e4103815700d604fc4c540bf924a249c0538741128e15a448f88e3068609e440885790af61cac3ff80010426179c07f80bf128e03ec0638251080224b407780ed0872202411640bf86322414046808b016a24b40bf85290a5a0fe407c81270666012409c834f059a055c05f84c881ff192c4088817068601cc0e58643026a0234128892d005e11fc2e488ef119a19bc3618258817f010c03540b58c96249c3ff802f08fe03fc477856b0b7a12cc46488cd0ce60b2436185270d26221c19e40738686204c18f406d824a099a02fc9251322114c21e805f000209c432580731252017c4928991088e01b2039c1250af2179c00082130af215ec11b811f0ad61c9c496406d8002084c27d8133101224b4128817e80bf24a403689250ad2247c4bb805f00e2099c00380e900f20224050839c80db24942b4891f12ee10f40398925132215a448f897708a601b405a89250ad2247c036884d12ee114c03a8289050d02d649684ab00e901ce163811b00e2099a036c007124a15a448f897700e2099a02fc9250ad2247c4bb807300da001c21282371322114c138861100e601b449289290ad2247c16e843d094a129c4ab842b066e02fc05a8575065e04944618409036e0e540a184010a1204fc02f8227127510ae0398925125226442b4891f12ae114c138861101f601b416e843d094e029c19788c3089a154413a442580ee099a200c8e306860bd2197c27111a210020bdc11f024b08dc16340bd8dca1382039c9250c961154229892913222494053832f0ad2247c4bb843d00e622b446888d7017a15e40008271046e179c10982c7023e22d4393892c817b099c003811b0ab101ce22a845305ba264449280a7065e15a448f8977088e12942538425124a15e42ba80a70af6247c4bb80e900e601941cd87e1040204940178701125a02f40bd8266884b001c133843f080315e42bd823707da00bc496417b880208da05ec92d083a0524096809302f6050c0a080bd12751006133843f07d90fe649682750a9628e20a3ccb50f8102be0a380eb01de250c05743dd807221ca12cc92d0a1a188412c889712790bd617a87e085bb1e7449441ef92420c740f742d58982029c10880d283df099c02780d283c7078c0f281ef05aa0b7413a42878af615e403ec47f04d212c4143407380fa01ca1c5c8d30e3e231a044c08301120e2a1ecc67512410ec649080e914190eae2bd89f8873b24942bd85790e3e15d4490879d08a6111c14480070426021437981888717001c133437b8d96120a1b5c5c70f1d01be445806e868b) (ReplayFast.packedGroup 6 0x248429683f9087210ee02480d2886f172c398442b86c61742212c9310f3a027220bc62706a1103649683550975100639687aa840f081c170439993860e643c48c5887fb15ec49243eb8dba1f4c3728c811252203c37b89c3056611c4351821b07d50f9e09981310cdd0f8e21f80fe873b1bd43a24389925e10741b483fc86ff12044e64373925a094c38340bd87a202f21b5c91f063a22da1b0c8ff12f6036a1a7c41b125d0d2e239834b12610cc62d88881108d09ee0ec8b1d064903c649080f1123d014e13d8052865f05441b543218a0224c218fc1950fad0b0628782c085bb05442b540738a1e01ca14fc29f1261097e3ce89fa825704ac498420f84be083a049c6510125075e0eb8922831b063449642d5921224c2166c46d12610a862ae892485330dcc25542838ad227f212cc91112510916462893080eb17ac03a42339126103208bc361022d08c63d18728845b054c4284227803a00640c342078046007c0c341f5931a24820efcd011311072e2c58920836f0824438418986621f920bcc9ef124d05ce46d88dd127905763ba83508287275449841078e6e0df42e84103925a0ee44b783b48203040c08381010a95021649185c512d617d430c4065810a01940ef4135826a24c209fc251046104e62f0860a826f24c43d381358c1e274441e411191a20a62087c92f02920ddc1d440ff925e10241ae85d081f7222413340bf8bde249205ecb2d12462c742e989b6816b0bbc6554007924a001c4908574812717941bf4089912e0c8202fc92d022209d202bc92d04a6232a003c92500be248c00388a712520b742f0805700ea084c394892700b610244c8843d050e213446180010af224642b4891f0aea029c2298447017e01c443f843f04ce016437e8857097202d203ac6510875015e494805f1246001c492857b0af211fc2f082dd08a610f422384551322047c03a80570ca216b42e382c712f60a844928455088e10f422982dd00be001c49480750ad2047c02b85ab0b5a0b1c053810f123e0b2405884390516049449185c70ca20a242ba85e1017e01c413a82670082011403582d50c4e1a741a840578426015c14340758ad2247c2ba80a70af6248c49387ff0e561d0439489b50426134c45385ab059201d411f81f50d8e20ea03ac57707b2084402a8516800f24a404489270126001c5d18b1d064a076402f89230ba62cb459b89cb16e624942b4891f096e2a5c2ba8aad106e2dbc5c3844f0fbe01cc3608c31187205e400586ab081e314c36686d3087a264403a40b984660912056c275047212a203ac59f1862249c689892d124a15a42bc85750af6248c2f085d3165a2e8c65f870105f626044fc820101ba34042c7840909b623fc17080750812247c3c980a70aea27f449084330a12213411c8033087209d437e839b000602b203ac9c3188a279c33d86d70d161f4c64686e5194a32dc42d82411a3634ac640869b19661f0468280e70b2211d415989a31a6615ca003c73709721bf4138827307ce24942b4891f014e114c4c8800701d201d441382890506141443f4007924a15a448f800700e210fa049cba3163a017c59689230ba624942b48a970aea2ab448f84b7106e01cc0448c311872024c19f8c45189a264422a8447087a114c16e8927017e02f44e18c97064a076459b89cb16e62dbc5c3844f0fbe1b040bc89e719461c6c00586ab081e314c36686d30dba32fc42d842f01fe04d406e867b0d1603ec4c88455088e10f422982dd00be02244938093017e02f4618833f188a24942ba856917462cb449185d3163a03fc09a80dd0cf61a2c54b8aad123e12dc41b8073187231344e18c97064a076459b89cb16e62dbc5c3844f0fbe1b040bc89e719461c6c00586ab081e314c36686d30dba32fc42d842f190232fc64b89250af215ec49185e10d22192c38089810d7e1aec48c856d0d6234cc64b871b10b625f43e084131a26346c376892d124602bc4f888d10e3e10a4463821b0172133209ac9250c8a1c5a05ec923124a316462d878b0ac61c0417d80bc81ff249402f86c7124503ee65f8d33015d02fe49280a70ad2017c49188b704021c02049c05f12461c045d18b1d00be2cb449185d3124a15a454b8575155a247c25b883700e602246188c3908aa111c22982fb01ba163c0388c97064a076459b89cb16e62dbc5c3844f0fbe1b040bc800b0d56103c62986cd0da6249c2bc85e1087a32fc4c8820113fa001c21f8093123234cc05f80fb125a094c20d85cd0cb20aec025885e81f7320462289610cf6328c4b186dd0e36216c21789810d7e03ea049c089124e24942b4891f08aa111c229805f124624b417d8071040227f4003843f1862029c16e843d174626442b680930dfa02f406382750496190c42f845d07c60ee2049c56d0ad2080434e86bb163a2cb449185d3152e15d4556891f096e20dc0398c3901ba163c5b28c97064a076459b89cb16e62dbc5c3844f0fbe1b040bc800b0d56103c62986cd0da632fc3fc80ff0dc6027c6998c8112c2328c36e823f16f20f4c1cb89630e36216c21780af11a21afc049883081ff205c2b4891f096e15d45568a9719022c7419281d91246174c5968b3713962dcc41b8b6f170e113c3ef80730d8230e40bc896100161aac2078c530d9a1b4c64b8ca30dba163c689892d0bc22604170808f1386)) (q (ReplayFast.packedGroup 6 0x257c45789f68abb0d9c2a4453f963a0f421b8c6a906e1146663489608a0f31a44f344e398d21b4a261cc6713cd12ee3428962872f0e5c34544898d821462237c6c118a511a6317851888cb18bc62943ad97320eb2231cb990be509ee13d8b70801709ec00541d983b22dc2227c1d916e5110e0ec800a886f20dc3304423906e198a1e8c83716dd09961e885a484c30f4435340d981b216920bbc5e102ed09760a684c08447098412e8265124e1314395810a802b00541114407888624c2200c35509750bf6324864705f90f8e1f1892e8583062c200426f84de11ba029c2c100a504660a481188807158c49143c988ca24c2088c11112610e261c4892e84d706441e4424d84d6093211dc8df04750f1630989308743113c496409d830a02721bfc48912610c7e1ab831e86a724c4248819b05ca118a1a3c463126101a60078068851b15a454b8575050f2e8c1e886a703b2290414683470c7a1f7c1a9886d050d0dee3208aac850f2cbc4908aad096e252212fcba304f62de412f85df068e290414343718d5614fc1a34287850e1f7a1b3c0d90d4d0d4e5b98b6f126d0cbe5d183cb04f60a342408aad01b2290216ecb790b5e13ba164c63d02b217942d582dc851b002c5b986aa850f2dcc5c287b684bf2de400586ad0d5616bc5b28b7084470dc439341ed925a123421e417b83da249a0bacd010dae1f4c39c81de819b0e6c39180cc81df248c44e861681db0d0c3f040b1832a08fa049c36710fd0226044857512410226044892e812302c42984089925202440448569123e1e74077808900e21e744bb88090af215ec017837508fa102407682890b92024c0bd826681df23bc32589230b961b1c236880908120d742bd8579005e2324466847d08fe0dec44e80ef0426044c382856d0bc227fa077c923113a192c2e586c708da062c19785eb023e05d411183c5072503b610982870002213443f826681130244003864b11de029c49387ff0466097c038835d01121e742ba88090af215ec017847f08fa2324118837b0e56084c2f385c9012616f42be811f02162134451838f0816101c201833d051a11b410886c712460b2407680ef088e0dfc1a942c9851207bc06983ed00920b221a9c42306820e82164c9850a0d022639b892706ba1ffc11980910c9623bc164815102b2279441785c9012617942de811f08e61e74017837b11c623242be810b109a228c1c7840b067a170c23685f70d86022429342c9924e08c4109425f8ad2247a0eac69b0fe905de44e86c7086d02de491889d05f90246048882d105e084a048c79d016e11f404840b786ba029c0038195092211a417182e50aea097c2b4891f06a6248c2e586c711de02dc2bd85790c9622742ae8923113a172c36381950ad2247c11f857b0af215d4045864b11de029c20484c3123e001c0ca849108d20b9417182e70102102448f8195047e024449185cb03aa007411c8581072a0f7c0bb41d59246172c3638343123e192c21c82750082209c37e885702be1ccc144832f0bd6099c164850b03aa034a261c4e3098e01544b980e503aa183416480ad09861e3a2aec9270462238c10985ed0f1e0d0c24d82c900aa07544b944e387620154263435386a60852022c92104ea10e402280e086a724840fa897706a5135e0ca87b486ef1314293877886a70d0c4a24121800e19c208cc11902420ddc1a9423d837e063c36385cb09ad088602186048417102c204860683d724942ae405d847a270a01dc03b00ba038201ec03d10f505d644e8175107623bc2e581eb0416088427188608b4f118c003836908d116664e18963127e19ea2cbc679044f089c31c894e8b2324c42398a1c8b171a4434d81468927124c304457d841e2894262456f924a15a22b5c1330b9622144e4449d926212744e989408acb24b409483c30571158e46a89ab0c2d04265618ac101ee042432e455f99561f74656455992621e5c2514557847209d2158c2410561154e23982d48aa308341d044b1896213422a4c923165a174c287453f866a1f7a282c2090a09118e231899108c114a620884191275147e1a1881912d902f605e86628a3b217c1dc451b8e2622743b7446588e60d5c23245198d9a1b3c49f8c508a2f0f442cb420f8efe1df4107851b0d0d144e21c8333049614a2287cb371395143606a88e28a132e8c3ef45058d2a26e2280c55f152d13ee138861089ef15d449240c98196166406444f580f6152220fc41f083a248c2f0861489e32ab42af8a9689df2e145cd44e1988a164c4e744d78bc21cc2155c6390555133639d8860830724c43288182897710243f94235846a090a25cc85d125d0f3e239889e8793046c42540a390b61f0421780a286670ccc1e483cf10c512ce04589210ae912ae3d8892c8943178c4b54389800e0e2224cc18312590e664e1839918b50ac668d86e70561124e4d8860289131e7445444858dfa057a0ebc9230296013c0eb4481924a15d2034c11b002e04f4239806888e324b420d83690cb111be3f58267086a093611b824c88af123422b446d8cee082c337446b86ae1d941c9445f88be249a233c4ef0099117649784091451115623e847312521e740a1444f90ee1702226c53f0fb21f52155c6351272061a064c0c90b9e0aaa223c97510c5110e23f8182813b24c43d1809c887b24b41aa841d0f92) (ReplayFast.packedGroup 6 0x216c1208d1b1a5634cc2c484750566268c2b980e71a0a1f046598c9f191605e44e1871113b10e5e3a984c68193052c491892500ea00b40138031017e1c044b28921125a03243a08928819311cc1008129000e0d74493840906c2032405686fd00060f7403d89230d8e192c3d388130f4a26040af844b115a0212148c91f104e150c21c40758296248c49880750e01050e1ea82b080eb2494498864b04fe01d44948925084a15e2081c7670e8d01d6494827f005a01d40a186210052040c5d18b1d064a052c2a4844f124a1acc5b283350fbe0dc45b689230ba62cb435c8a970a2e176c244865b01ba30ec23785f304fe15e41da42319a02075434d87c1197234144eb41df8686238a081c9250cb61ae448f8103124a24c43ce857909a1040e49683550205050e5d189250d662d940a58b1d064a15245b689230ba62cb435c8a970a2e176c498865b01ba30ec2048c2f0b1e113c19a87df08de166428380750f3a0dc424485f304fe15e4268803b190208c203ac29112621e7413f89250296248c2bc84d1017e26043638b791a02009c01682010d721acc32d8921025218845d18b1d064a15242278b65066a1f7c1b88b6d0ba62cb454b85170bb6122406e8c3b08de17cc48f84b7155a357403a840b06fa10241f487e91a66249c617894f04361ffc2c9858f0b320e5c19e8507191a1b5c652840d196e04cc1ea846d03be23c4301842c80eb009c0168201124a1ae435989310296248c05f865b124204a43ce827f0af2134449684db06aa344c4c086c71a0218845d18b1d064a15242278b65066a1f7c1b88b6d0ba62cb454b85170bb6122406e8c3b08de17cc35886bb1aba050c23e83cd0c1e1e44640807511ca325c3a68c451a6627cc6268ca3197e0faa1dac34312621e74268892d09b634046ae8d33197e238c618858f0b32141c2f5429192621e7413f89250296248c2bc84d1125a136c6808027005a080435c86b30cb624840948ba3163a0c942a4844f16ca0cd43ef837116da174c5968a970a2e176c24480dd187611bc2f98d5d003617dc640807513e6311462689c31a6632fc2f542319a6634046ae840907d230bc0bd8599191a075434d8ca519721b741ea842d048210c46828cbf0f81050e496854b1256213447f80ad04ea249c07987ff0e560ee41da810b11ee04cc236847a8253247c0748a2a820724b449080e101d603a42a5892b020603cc21c8129092e0eda03ac93112521e746408ba3163a0c940a58549089e24943598b65066a1f7c1b88b6d1246174c59686b9152e145c2ed84890cb6037461d846f0be6247c4908d5d005a00a4018827f0df227cc19f83b10af201d40a183f11a66134419f8c811a0224b426d8515046224b4161862f0a960a444954231924e30bc65f8582828701d4310803102862494498857912521e7413f84d0828724b41aa83fe80eb249405f89310296248c20386c70af22e8c3598b65163a0c942a48b6d0ba62cb435c8a970a2e176c22783350fbe196c06e8c3b08de320437c89f306e212242f98c9719461b74494879d1a021ac435d8d5d04fe102c1be840907d21fa46998927185e1ffc2c7859919161c6c64f83d50c66050c24182311192131413485b70bfa01d2319c1df085a26045074407924a2e8c3598b6502962c74192854916da248c2e98b2d0d722a5c28b85db089e0cd43ef865b01ba30ec2378c810df227cc1b884890be609fc6998633080e05640c285408c6724c44948d5d0c5e1ffc265462f925a136c6808c310b1e166465f85ea89330d8c1aa84988c432e8c58e814b124a196c13f89290c4224a449284250af11886310841b125a24c43ce89250af21342310c6b316ca0c942a48b6d1246174c59686b9152e145c2ed844f066a1f7c06e8c3b08de32046228c4d0a3224c4494879d1a660dc424485f300ba32fc2bc86211a0224c43ce8d5d09b613442f5462189a224b230cc59f192e327a022c921014a011230bc92d083a1032309c92d06ae14b2068c91f0736034406680431105124e16e8b650669119661c846484fb1dd413e84f30925144e289892c8c1717844c0460588e61812304cc3b0b1d181e50c817a8c0b04f421a8456880310fc20041d583aa24a205fc14d017e248a301cc9712f917de448870e8be7288c0f184e28b8f2c7421145838b1e160c28c85ea86f301742f54373855626a213bc9f30a32078e49f8c4c80a32484028837880772494496825306aa171c0f1854b08360dcc29c8921067e012c01d892104ee15a4518891e80770aec01d80a683c7078c492857483c724b41aa849712420cfc3fd892503b615a40538869123d02ee05d81e3124d17be4988195078910ee49080eb0875151e1aa892a81ab24a406a85468bdb1d843ac8606874324b431983a10d01099613289cb12be22bc28b45eb990224a4689880e8bc718f443645df8cf2061c4d445db93be1dc423185d183d216aa2e7cb1d01b1173658e84228b8f24b420d81028b87209449288230425119e23389268b83011c49745518a2e26a21a0c3410aa116f649882990b7310d42c845b18cfa1d7a2d6c6fb0ffe181a2d5cb7913510e4e4928574871f0e4c4bd838e8b4b249404442f985d60be423044a9935e1b9c37b82b30d4616246958d1b1a220d5c2544581970206e22bec13d0789158e3ce893108e6018206cc0d91396))))) (q (q (q (ReplayFast.packedGroup 6 0x2c741928549089e0924596800b0d562e8c3ef840f001230c4234803100ea340449280bf05f62d9415d856902f2247c54b8c3908de17cc64085751242039c25b858f0a3201746458ca50dba009c0ca806316f208040168575155a248c3638c310ba62cb41e9889d11aa03ca016c69b19720f542d28d5f197e34cc11840278296248c58e83250a9202fc5968027005a01d4018800912520aec0bc8ba3089e09243ef8c31187211bc49286c70ad2247c640857501ce163c28c800b0d56103c23485f3124e01746458ca50dba24842d28d5f05f611cc204835d1a021eec14886fd197e1f4c6998231113a26043a488d504360b8465b897110b63114120876d0ec620743fc8d050f261f0464b82ce801324a40a58923165a00242b780e70cb5002632d8c810296248c0188925001201d41bc8195017e16946af8b79021a1ae454b891f004e00b4490820102522e8c58e83250a92113c12487df165a002c355840f057605e42448c3b08de17cc5b2827d0296248c0188925001201d41bc81951a6602fc2d28d5f16f232fc490810d0d72247c25b8a97004e00b41008129155a2e8c58e83250a92113c12487df165a002c355840f057605e42448c3b08de17cc2398b6506ba34042e983e90526006c37188ff135e0d34688851900ba203a13ec2931246249436385a50b961aec3ff82950e5612d41a882a70bea17e423d827c8527248c69986c7197e248425b8aad187634042e98b2d0bee27cc44e87411302235464b808f0daa328c3e98cb710b6090440e8d050f8232cc64f8c8b00ba0d34079cb8d129e06841ee4009924a043435c8a97123e009c01683791242080409486bb1746052c4918b1d064a152422782490fbe2cb400586ab081e02fc15d8179091230ec23785f30ffe01d42398b6500620d74004803100ea249464080f3011100265bc86c70b9616946af83c507d21eec69985f719020a4c395889d096a00244c083510d6e1e6c2fa85f9068e0bf447b867708da083c13e42939246172c3638cbf124212dc5568c3b1a02174c59689f30e561d04471856d001226043a483510eda325c0478625188a1b54651854d189a12ec3e98915052509f61ce827c8527322c118410d8ade320448f80750296248c1bc806317462c741928549089e09243ef8b2d00161aac20780bf057605e42448c3b08de17cc3ff847316ca00c41ae8d01124a00b4014802704fe32fc08680750296248c0318031124a03cc044410d96f2169435e87730c8e357c1e285790a421e6c37783e9102a1fe43dd8d33076217dc4f9810d12461b1c65f8921123e12dc54b8aad0ffe34042e98b2d0c1a10e44d78005113a1d044c0874911aa0ecc64b8753069a328c08583eb015a3442086c0e5104e0be465586d70fa6248c2e586c7197e34043a0874906a2325c3a986271946042c65b829b0526216c0358241095103ce48f807506f211cc11f892101160d742b18491197e2e8c0a58923163a0c942a4844f04921f7c596800b0d56103c15d8179091211bc2f987ff1a0224940168029004e357c1e283e91a661cac2c9874110b226d44f98c9701d2183421c8ca312d21b7465b87d310b60904254810d01e60c6a1bcc14b05f6248a06bc47301ad0aee4fb839f15590a9e491889d06ba249436385cb06a2137c2cd862508da23dc47383170a4e1e844714249866a0bec5b241cf93e6207c28c41798ba626b40bc4031806224a20bcc5d317460bec1da40c983d21dc2018cb1d064a052c2a4844f1246174c596856f152e145c4d6893700161aac5d187df081e247c0648d5f125a136c03a835d1a0200b40148031039e0fbc65f8d3304920edc4908aad01ce12dc0398489187611bc2f9859307ca05e44e18c4d188a094c486833f05760ec42194249997e249449684db1a0230c42348c8109ce15d46408a97123e174c5d18b1d12422ab407384b700e630e4237858f0a320de20e7cb1d029615bc0648075017e0a9c0a58075124a073c12442a7872e0a9a1f2c4c30bd50ac642d82b0876f24942ba43b596ca176a1cbc59f064a152422789230ba62cb454b8517135a24dc00586ab17461f7c2078c3108d2320427389271abe24b41ae8925072e31144898cbf05f626045b284730bb60d8461c82e1189a27cc4e18c8b1a661b620eac1d50f810a9e640892718620d741cb8c451abe32fc5d18b1d064a152422789230ba62cb454b8517135a24dc3ef891300161aac207846909ce24b426d8d131a0224944c0847306c234cc1534397924e1c4449641cf925a0d7423981cf0ffe1cac49186c70ad61fe43b5876d098d09265d18b1d064a052c2a4844f1246174c596856f152e145c4d689370fbe002c355840f05f62d942ed8489019224b426d8d1300ea34046228593140a288c1cb80e718761d046998d5f197e09221cbc35d08e6073c4a340c981921a0a073c5d317462c7417d80dc81932494496807506ba052c491802d004e24a43ce86c70e0225941008921025211cc064801b11fe036c1b0840b06fa0f944268927081a1c8447181330ea20e5a064cba30296248c17d8b1d165a2a5c28b85d3064a15244d68b650bb6113c49b87df124a02fc4b280dd187611bc640800b0d56103c24484e7125a03244908981004e00b43808201025201d44948cbf192e001c26d8d131a0217dc04789f30daa328c3e98cb70dca) (q (ReplayFast.packedGroup 6 0x48c3ce872b11c615e411a80af111a0e2c1cb84e90e960fa43d685e6815f30bc5d184a9124212dc2f18b2f014603e42b48a97155a0d9c2e7827d0c5630e44978047188a113c16e87df1226249c270847d04be11a42c98a2308ae32fc42d842f192e078c651879d11c60d0c053827906aa05a45bc852d030e34cc057423591ee12344a040af815e2c743034121872624bc05180070c8a1e7444781210caa20ac109412197462ab41b385e3165e173c22782dd0fbe028c4978007095224843ce84a311ca048468988d70f2203e425b825f1aba011c6228b791a02136c58e8cbf0ad22a5c69983d10c56122450281c311c620440a141c3988a28146188c390be6313422b81090fa611f415841438466050c2918292837709d4125851c81f3028c49680f9011105a632288ef11ae00b441682c9042503e64778645128224a2051c4811242028c49781691262178c0eb83690641028e2ba80f9014624bc498816906d21234254892112ee04ac4a88697038604ea07ccc9701f23204493892f1252011c2c98c45174630bc2d78b7905f62cbc00586ad07961b4427386b711c6206455683670b9e113c16e87df122627cc65186db0952248425b8817138e1ffc65f80a31abe34cc58e8569152e0b3c61c84e108fa322c42d8c9f037625f4659817b0f7e0cac0c384ba837710bc3e084130f3210c46828d0104760c6a07cc0a3125e24c40b48369091a0c5a068c9270ffe0cf2051c92f126203440b484811242114425480a312ee16f2051cc97126203446408ba3125e120455683670b9e113c16e87df04be12a449084b71252011c2b48a9704fa18ac24484e707ea328c36d8c45140a1adc65f84a5094e05a41b4848d083a357c4938c2f0e561ffc61c80a7136a138423e8c8b10b6327c21780f919661f041428d01037634cc05140f984f22484655878706560ba417580f90fc20e141dd40d1925e12a40b48481124203444bb89310b220a64038813d087e04fa0d5c93108e606aa068c169095208d44948927111a24bc4988481124212942538369091a107427e86fb0f92144c22f872b0b2206bc0d380d1014d08d64948d0102d224c42f1825f174624bc2408aad06ce2cbc2e7844f05ba1f7c6178469124e12a449084b7197e0da46af8c97008e31142c989130ad2288c54b827d0c5630e422b84e10fa611f442d82850f8225f40bd8c811916327c65987bf065608d2142c2411a0a34cc40e4235830e2c7425a4169890224bc25e8931095224844bb835d064224a4497892d095224840dd816918622e8c55683670b9e113c16e87df008e311448984b70ad22a5c13e862b16f20a342348c3919020e742f98c4d1a020bec5978cbf02d234444968d5f174634cc08483908377016c4f2821282d31acc31e8169125215c4364881909821794286416d924212dc55685cc82d312a425e8931125e05a4490897701fe09c406241698aea24c4497816906ba12a425e892112ee0c820b4c931125e32fc25e840906ba12a41468d11125a357c5d18b790b5e0bec2408b2f12422ab425b897706ce173c22782dd0fbe164c69984c3188a1b444948c810ad213f42738a971a0209f431583f50722017433c816908a210d408c887f014e08e41684169926224845568473125e25dc204835d035611140dd8149023221fc193828504720fec21c80a702d205b406941bb80e211cc25b835d087e099c11a8237024a184458e88c30376070417983110cca10e40508186835724c423081ab024a04f2261c047125112f6261852112621244497835d097914862ba8929098624bc493872b09521ffc490808b126226441908563014a26d42ea44c3898612021b9c3730cf1130e494892f197e2e8c61785af16f22c7419284430d5a0f2c55680d9089e0b743ef84690952248425b89271a2224b46af804709fa31146808593122634cc5118569152e0f443158c3909c2130c1c8431b8c7a249c35985b5111a23844f2805b0e32119c1cb82690b620c6a27ec9e500b6084a26fc33b147912ee50c85ef16f1050e2c984e1192e288c261847d1946216c36d8142896b28640798b788953247c2b444838eaa042a1bcc6350c720de223ecc970e36078c6514457992e1b6c6518c81040d078e26181e30a0d10b62b0855f0859112e2bd850c8723325c65186db0fa632041c88928885b18a4316440788e60fbc0564175891205d41facc45140a0e721acc3590955017661d8c4d00b90fc6239836082eb139c0ba43ef88e623fa1f5ca1b12290fa63578a3e87cb2e3c3478b8c8047008c01085f683a7063c0d9867e838f071c0e9867e878f006400d85f6876f24c44698645078e19544158212876b24b41e6835511ee159a1cec9f31436081a1ccc9db01a50e5e2d6892686f3233c0c3434d82f61a4211dc80704750c6e295865685af256c22b42cf952e099448f84b707a22e8c31542bb91ee11b2153cc4d04ed0a4e50c8c3a85231664645427d963a0f4213bc9c30a0d073e50281ce840f30e41034231935a277a103c46f04ed074623f85d8821330c44938aad12422c744e1839918b2316c084866505ae1e241554179925e0da41fa410d934634cc2b9406580ca0202079c553126103162be89308187108c33c8c31124e25c410383d280eb030c06281d08063152c2a3402d8f3a231a013c9230c4613f2004c14b1246) (ReplayFast.packedGroup 6 0x24a215fcb650f7e0cac2ef82b787ca1b8c04742b1837217441d642af963a174c2a8405d80ba322a146c923113a172c26342878e3e00b2135c9270df6223422f4263988a0fac1e9425d89b60b6a11ac91f0add078e004818083871f1c0a387bf13421a420dac2610a9106ae496835904cd063664080f882c3098427883668213248455684b7025502e6017892480e71e4c03940af824e0f0c1dd407391ea01ca051cb1d04c9021e15f8337055d01ce3898813089900be240807312521e4c05c867100e6204c4948793005e238c49340839a02070a017c083125e24844bb892900e602e4017835d0641020e03989290f26204c04188e3124d020e5568367124212dc03989290f26028c2b48a9704fa113c16e8741186232fc4978977051a011c62286b302c2344405c802f0e26204c47a844d0c7a2de4699859f1a022c740878287010e281461c84890be631340c684a5094e2e8c35e8b2f015e1b5c3e980a7021220d442d891b0dd205d415981650b1234ac69182df0596111c04182790f9e01e417881b501410636039802f01fe09c4062416180e624a405c802f124201cc49480a3125e18f43a0892712ee08d41ae8299086a06aa017c5790f26235c1fe802e8213311454b8b790212320464540b982c224bc4948073125a0d5420e89210172155424f83c3078210e405382b082c301cc49480b90c7a2de449780a3125a0d543a089270b823114490897708120a346188cbf083a34cc5568367096e167c68086b30ad22a5c13e844f05ba029c0b0821104ba1c5c5d18389165e1f7c11d89130a7e141461c80af0be61b5c3e9826b10b61ddc131823503550586490892f125a24a40398741124e102431e80a70172078c1c4823503da03a413c80d3061a05840c641e3955a0d9c49084b700e624a42b48a9704fa113c16e86b30c7a2de449780a3125a0d543a089270b8231144bb828d186232fc20e8d330b3e34045d186bd0fbe2cbc11d89130a7e18ac61c85f3015e1b5c3e9826b10b61ddc1318235035502be6188c39188a244c05781e285630c340e5426b9a0224b468984db04d50a5e10884c084c72484184870b060e14b43e489c08387070c3e6858902ca098c159429382ca0aca143cba30c550a1664f81d3133909f658e80d884d7073c4ca426388ea097e37481cf09b63442120cd05038508ee62286d1143611a2111c585196a0c12110c6ff1a51074620986e6839f090437341c3848234720e0cca5197106f665186da8377328c65c41b788861ab20d7c4430d55002e00586aa834f1aa4355419b9aba1bda0c3cd5d0d4906166ae86a282eb357c37b41699abe1a920b2cd5f0d4505560dd892c801b0034501415383a224c20a6c35d0931005617180148297098c111414982b2062c2504143830a0b0209dc60b124504de24a8340825b178c4924119832e0462095c10f086d048e1ad826a813b054c04e4121839e0fd2087c26507a1030e27386d6817324c447885588147028c03987411251028e4978073026e043c2da86b3014624b41b48927018625dc20e8121094e12940038123000209c42bc85690bce029c095892d088a11440d381af01720e6c21c8333069104ae1388017125a0da44838405081610d41f682cd04420a5c48141238242249c05180c30ad21294253892d06d225dc053813d024604b409d81bd03820e6c199868c824701c41334121821e028c4968179124d043e2ba86b30c7a097410880a3125a0da4061841d021e129c25280a7024624a411a84ab0f1a05840904123818601c448741218666034a087c0a3124e030c4bb892900e618f40a4892d06d223842bc812b0bba07c2061c481124102be6228c4d152e0422054c6350185028e2bd89e51252016c2bc8268810f2de42d7858080ff16742b44073925e043c1aa892901461e7403f807307262484057892f02420adc25481490296243c1db843500ee021a03fc0a30f3a02bc1c989210242043c098892f083a125c2b385e9028612a42a2843902460ea44934073925212a41c98921024202bc0878131125e107424b85670f9210e42eb8143155a0d9c05185cf089e12dc45f86450d6606dc65f82b71746325c2b48a97050e05a40a4814d121e0c7458e8399015210f41e8816502aa0bfc05a807f190224dc5978b4103361f7c0398d5d1a6605d20b4c92f015e028c2548393124204840878131083a125c2b387c908721e740918927081207e40a1c929072604840518645015e043c098892f11ae001c20e879d076a12a41aa87c9092e22fc15b89210872050c17f81cb022e0c720a1c0af125e043c20e835502421f2424b88bf014e12a405789210116043c0db8121092e24bc21e857705de0202091c8e30686029c0e541219252028c322849d0111043e0518645125a24a424e8088815f02bc49440f9985e249c622859313e902be1c98921014602bc3ce810f076e028c49784a902421e742da864502461acc07c8179029a09742bc838b0cce1f440388001121d043e49780a30c8a03e425489210f3a0d540908ba3155a0d9c2f18b2f0b9e113c16e87df04be12dc0238c4511ae2de468084db020e32fc2b4856d152e09f43158489140a050c49784a9124203e409080af06aa10244bb841d07fe043c1388604828735742518791093a23946998d1303862c740a140af81f2028c32289270466))) (q (ReplayFast.packedGroup 6 0x2a5c49084b704fa0cd43ef8307116226ec4ad88f100e215ec2bc87ff11c632fc640892d06ae136c6808593188a325c68988f7013e114c17188b1137622cc47782dd05f6256c3ff8c81125a0d5c26d8d010156164c62288ab11e2325c689807b044a1a64426828901b604ac13385e5140a0fd400481bd03021f4c61786e50f8606cc4ce885b193e246c1c9810d1a4e1ee43e385bb011d027e0958a0507ea06f43e986e5013e080435e8923121e0df414b81f90bce1bbc0a1874b0415027e68081c9013e046c133800907ba06044b48c2f091500f649780070b4e135c0cb8b79163a04ac119859d084628141fa8523037a0dcc3e9885b0dca246c1c9810d1a4e1ee412b803d044a06a40d0884d058e2e3433c805d02f6162a01ec03d0402067435e8b8d12462cbc33c83e300ba30bc111425786ae001402e8c9f0f8e25a44d383ef06c21f9a111cc9f044500f649088ef05ba03ac4788071124a15e449689bb11ee21cc1ee839b008600f413388490422000412882130bce241426084c9011a1ac412b40ab925e2494055804712510d3e49284c1040221ca055c0ab1376249445588b11166248c2f086bd0e2a1b1c2bc892f000e15ac1a7873706a2187c2fd85f512521e3c22e8412869f239447588b3124a26ec49186bd0d7624bc491856b0d8e17841a884dd0ada24a2055c8ef069e24b2048c0ab012102e605c812d12450016002867882ef32fc1308b6503b209f41b883350fbe122464b896906b23404493859304ee1ddc1ea885b0b2632044ce8c9f010500161ae81e90a662564002894f05b22cbc59684ff02ee1ff4496422187220e64110810c805f00bc49243898f8e1a44372898f08520e22245c7c30eee267442d848a892b1f4c3e1885b0dca2674245c91b0726327c48e810c875b0e4c1d6839886ef239c47983768633022c2488319138a14d421a8295008904de20c813688230d4444c84108903048449f89f2858b09dc162833c8843129c210848a849f1fe4288824f0a4d0bee492802f05f6248a0e8c2070f861ddc4ce885b193e074223fc92d1a26136c23f4475995625a4174856483a31f1c217898f03a211d223fc6e5123611d60ba847488ef263c23b447d8dca0faa1cec8130f261fe21c4c391073904361c4810c88ef0e4c3dc838908ed0e761c9839d08ef349c086c10d05650fae0cd891b07d60aca01bc009006d00fe01f80090be111d61c98165056506ce3e18c97036511be64f82930a6e020a231c99f08c30a44162899c88bf149402244459246086c316897e882310b42df861509fe086a202c477124d0ffe497840508220ffa065c857019506ce22281b30375105e171823709f50b3e075845e8587248c02082c3009603ac03584eb082d06ee64b8c8112521ddc0dd82cf134d117e02082c3133104fe138813e85472264151445789e6285a226c9230d8e15ac1824447925a248c3df808f043618b400d84ff06a2107c099840c860b1db418244459902081c3e18285990224a43bb81bb050a086a221c9f7019110de409872b0ffe1e4c3fc4431925a106c2bf4413924e1ffc39786ef0405070641a86190381102e1fe847e87e71e744d9437d925e24b420e83c10e6e0df41fd43c18c7e1fe421e834310d10ed63ff84ca86e732041e0892886b73114502835a838f2674011c023038e0ed41b943ed933a0ed433c43eb872606121f4c39307320edc3dc43d185960e4a0e1cc8100ba327c0e142219a4e0edc1104293993e070442d842f0f8e07444c78292844f1dc411380c8879b216c1e1c91b07250f063bb81bb057e210a1dbc25d1a01002e13d800a819308c406485ab08c50ed601183c712b10ea633c83a8838732040e143859026146a1adcc4506b20d6c1b2ca1b0f850c6e622899f0635043e130827d089e2c7408742918c120a42126c36505c609321a0c34111fa0e120e2c67900b9070e1da81c503850176622805c876b320449487c71422070e62281c2875b136c68887b885270e4c0b4829287531f1c3048291193d0c6e13b8a1b06790ab61568a1b0635098e3dc839882b31dcc131413f85c604fa0a8c93102a205621cecd2d08e90e666968a3a830f34ac0c341699a5605a21c9cd2b14750e466838d16871730ec23741759a6605d20cdcd3303350e2669986a0837b288c0de438589c606f21bcc4e703790d6e51186d486b3138c36a434994461b5a1a0c4e30dad043e0878936867b1664283431b8b323232156c9c3191900ce1568032859b0b3449740138aea2492006c01300190c263dd82dc802b004400a423b881e08ea183c7df06e208ea182c76b0a5d098e1828268815331140548262824f007c00d892d024e185a153cc39054d07ae0f58aac860b171428142ff926213e44e883cc85e724a446885b283e7008c0f942f1896224c2177c5cb113a1872175c05b016d0b4641f82d085bf0e9c1e942d996ca2c745bc84230b2e0b6216ec91f124a15a216dc43f00b107ce1e381f3043900c6204803082572d9458e826516da04ac1f98771107e2d942ed877105a314cc1bc429b8536024a167cc9f078e2672166c00701fd020e6808d33010632fc2c642bd80960b0c28a42ad924e10241368239057a0ab2164c5b9126105660ac864f09a10b06025851481ef2d944b88023078e17dc4ac80f6855f2cb4157892281ef03dc1e942b7856e) (q (ReplayFast.packedGroup 6 0x1c740fc87ad0206093a0e1c20b0386102414d80b2817702ec01e81f881770bec15a81c308e602ec04d41cd86d2001c49485790e2a150414481c3007a07e20e1c19508e612e40048a0a80ef1cd439984d300ee24a42698579007a07e2026cc81188a070c4c7804c832324a40f8857b0e66134c03b8579075501de00383690e6e1cac49383ff0246248c2f0823505f60ad40ca847308ba064425c8419001202ec04d826700ee22ec0e641f183e2048c2ba8921014e204c3d387f90dfa16544918215124e1d04494421588e60da40c082010e0107c62bc857b0e3e192c4a681f08247001c10c812300220b8c1154123800e24a410c89250ad2247c3ce890f0aea048c200821512420c7449381df03e908664928569123e01c449085748177249c45e80ba841f15a41ce86fd0301082e1b48409080d060645b818083230da4003827105c6105c22e83a50b4d007e00f801b046e00c20aec15d1245009629e8921047e026c13a843904ce0ec401288268137064404d42038ad22492059c0eb0165014e49185d3165a2c741018ba50aea15a44908aad152e12dc02942039246174c58e83250a922cb409480c9155a140428b41f991a20a1a0f5c6e90441060606383610301072647b831700e20dd20dec8291335019e00c801f0042019a0dccaad04f906364938593188a30bc64b8913031a06f20dbc93b05520b4c26f41a18f4e24c20c4c7ff0e561fe20c0c409015905fe3ce82f282fb08c40214179812204741c7416792621ebc32984f882af27cc28c893f06c9050e19a8306825b24c4325803d0f3a0bfa02fc2010d7900be01782dc80af015c02f412981b2248c59685d30885044e496841d06da05f206fc3e50a661802066c88d0f02115a051c43304da0cfc160409d9442051a021cb6503720b44158403d925224bc5d188ef05ba010c491802f16ca2cbc13d892501460cd43ef89bb197e002c01e88f10ad21e74023823b019a044404e882b042503364978925008e311416e8013124212dc54b802f17462ab4123812b140a325c689892d1a02136c0938c8109020de43e986e503360acc0c283931236216c3bb81c1036625a402e8c3100920afc0ef80df16f1028e05185cf03d62a5a05cc1b7035e16bc5b281d8816b249435d86bc815706d405c855c808724942f089250d8e0b7447588e51376130429c85a1014e080449080ab00f20a0c0748129124e0334021872b09922364494872b0f3a15b2055c9250d8e26ec29c8aad0b422a5c47782dd124212dc13e8ba306ce113c0968b6506e209243ef812b0912130435d88eb0d6215e40538715125e00f44788c971a2624b447b8143125232042128d0106aa02d406d80ab06f224845d18aad06ce09f422782490fbe036c26d877707aa11f465f885a816b24b41aa84db17462ab41b3827d089e09243ef89251a2609d42a583f9052a10c4596844706b6044a055c92105ba03ac65580ab087605ac0bf80b505e9036e10380db07ea30bc19f82bc8287249436389bb0a722ab42d08a9711de0b7449084b704fa2e8c1b3844f025a2d941b882490fbe04ac24485790e2a24bc01e88f1192e23dc195801d17462ab41b3827d089e09243ef8d13125a24a464084250f96340426d83550a9614b42188b2d02270fd4073877700ba0f5464f86e5140e0faa086c92d06aa10341fc87ee81b70fd4103826d185d02e654b82a1155902ae21684110b0d00f601e88b1137602ac49189250bc21b1c08984c10b8a25ac2fa8350815700f439589270e6e0b3201ec03d0aea249201ec92511de24b4497800711e20b7401e82fb12422ab405c8c31124e02ac45888b31a2623ac47289bb0ad22a5c1b48071096e32fc494813f05ae15b40cb80db10d503c614c813f04cd02e665f88ef05ba00f417d8c31015622cc4788d1311d623944dd82e305ca24a42b689250aea15a44908aad152e12dc05c80db125d02e605588ef05ba00f417d8b65116624942ba8aad06ce07644788569152e248425b827d17460cd418387df125215b46408cbf1862311464b8d1311d623944dd80b911de00f4229892702f224b205cc12b0f860fd40d9837910b610bc05c40db96ca0d9c0ec827d17460cd418387df190224a46228c97121e04ac3e183f503660de442d842f0173249449186c7174604ec35e85e10d621aec46c874d09ba22644ce8351088a327c336865f0f8e2de45c7898f017a19e4026c6e912e2245c110403d814e00f449486fb11de24b449288b1125e0da444688ab11660b7447b873f04b2004c3ff892103be013400982190ffe2494119888d05ba02e445988eb11ca15b42b485790af60e1c29d8415095e036c47782dd0026248403884f5125e001c496813f01e213cc16e8043124a22c447888e513761b1c2f08159069e13540c440f192460a64487840081b7285c3bf878109d2083c23d88d901e21b0c318863a809b0e5c02682030f06010c14a813b066214b413c868d087210f41fc816702ae01aa01ec03d1251027e64b87c7028e0afc1a6403d990223bc496835709b634045d189250156164c62288ab116222cc4788c9705ba344c47588e5137623dc65f816107e615b42b488e305f61ffc4908aad152e0d0c5b284b700e2256c0ec827d066a0c1c3ef803d125e114c22d82e3174602ac0b088ef05ba0bec5b281d907e62ab445989250ad2) (ReplayFast.packedGroup 6 0x9649482231a022e8c0158b65041a2a5c13081d9163a099419a87df0286247c688892d124a264465f8c450e82167c3c98073124e30c44898025051217942e4801312422ab425b812b0f8608a43ed80810cba0b2c13b83490fa61b940ba83931236216c11281c0845311cc47a8713102606543ea807101d219a421f850b007d0096015820d124a1d04111892708121e4c239891f102606544c88485014e15d41098921000202cc03880f306020bb401280810472024c16d422599022672111c92d124a2794494805b0425088642d8006843f325c1fa83791a2224b46228927186205a40d98d231a4a216c43b808f05c2087a0b4cc97188a0fd40d9837902d1087e3e1899d193e1f1c36f898f03861ba41db826302e9061e42d86df030d086642d81879a0224b468984db030d066e153819a842f145c1bd89f6842b15d42b48921155a2a5c25b812a81af065406b41e3925a12341b480ac818b24bc09180c5032e078a107cb1d04ca2a5c2b4420d8ad224920cdcc45185e06340d981698fa605a20c3c6e5030d05a63728168830f0f0c0ba415784ee055c3e18c83008e31120b4c3cd02e905960b28169030d05d60b281750335001e36f800708dd00a601482dc839300f400381c882b317840ac420586ba001c190417982f20b72059c0b3123d00de01b82dc83f3209411741f188e611544984183841a1082044c089030507b6230805c83d7118c02e41d189fe08f20becb6502f904a658e812882cb05941594185924600bc5b2827a82cb06140038164807b00f449841cd800e11fa0bbc00702ed070e00381d0837b102c49841ab800e0a4a0bac00702e905a600381688107001c041419f800e0b22079c00701e5064600382f882ff001c2de4161800e17ba062c0070189057e003835282ab001c2c84147800e0d1a09bc0070791048e00383c480fb01f44984107800e067a081c00705a903ae0038a1c81d3001c14f40db800e168a05dc0070b3502e600386b4815b001c18b40ab905a24c204fc79d126102364108930811320bc498404d8aba2ab41cf4007800e24ba016c06906d500a607480eb0159001e00389210025001e0268007124a011c494400792522494016804d0052112422c879d124a192c01e8007013e041c493857501121ffc0ef892d024e184c053841d08720f043f08211011a0c0c1f383ae805b15a448f4029813e0134017835d015620143ce8029124a192c5d18c4516ca00f45bc8927185e164c0ef872b0aea00b405383b5197e15a40b08089155a09e46808c97017207644968d13024e09f40f683cb091a136c249875d0422254c36885090c260fe41ec8913031a000c04687d301be087c37287710f8609dc1428c8110b62c744ce859d193e01dc23b402d91a2192c01e81bd005a20ac10940ab924a01342b480710f3a192c01e835d0aea027c493843703be0224053892d024e09e4246841d053207b40aa821112a603ac1ec8827011a00e41f381aa813f2494026807112ee03c44968088809b249402680bb1259013665f8ba3009a30bc596802b16ca002c1e5827b0052192c49186c7190224a43ce809f09b6249c16e8d0116f2178405a80ab0ad202ec0098493152e344c4908aad048e1f7c25b812b08d2081c3f8859303120ed42268817192e31140c6844706e61252026c9230bc2248c014864b000e027c01582dd12521e741ae865b124201c436385a5125a02d425b8ba3165a168454b8247155a04ac5b2827b0aba124c3ef840900be0a0c2038473014e060464080db008221cc03d86fd06e21224075800316f2173447f8d1309821c5465f8d01007a1fc404780c30fa6013445684e5042e08a433b85c50a810136358840912461b1c325836f009a0a24042843f0f4901366228923125200f4325802d1192102447f86c70fe2023c02f82830bee15e40538cbf042624640af86eb041e149c1d98c970e8e19e41b9876710b608b4618804c813f027c49440bb924a022204fc92512461afc04f88290425027e32588d1007a00b203bc7c70b3e027a014c029125a24940444029924a0224014803a80570bec16e4029924a048c49189290f3a01dc05d892711c61ffc2bc857b00520a2436382690dde178408587530ea21d2c3bd82050c6e22b43d9402986d2001c091823505f606446408b2d16ca09ec4948ba30ad22a5c0da8335060e325c3ef879d0aea2ab449084b7124604ac1fa8379188a02ec61781b3197e216c21789270b261f0c4ce8c9f0112344c05381df00e212cc24788490052001c091823505f606446408b2d16ca09ec4948ba30ad22a5c0da8335060e325c3ef879d00ee15d45568921096e248c09583f506f2311405d8c2f036632fc42d842f124e164c3e1899d193e022468981df01ce0c7c3f4817b0d22051c4c781eb020610a2014c029005603ac073831f02f6136c23a838880530da4003823505f624a43ce892703be1ffc259848f063e110405883f7001200a40bf83b108bd040e6558cad06560ba418c40bb824608d42b485751242248c05d8071087e0a2449480a70426260c3ce803d0c96017c0de88b70416024c14080b28177192c053800706d20ffc11a89290aea248409b87150af202ec1b480070246248c2f08235032a24a43ce80770aea248436384c1039a1ac435d8569040222dc2bc871511c6070c49486ef0ffe)))) (q (q (ReplayFast.packedGroup 6 0x15bc007c921125e2a5c0fb800f006e067a007cd01197e0b745d1802b16ca2c7419281d9155a036419a87df06e204ac2448c31040e01e43e98921124a24bc62287c3133a070442d81cd01b6003c4278b79033e00e40544085924a15d2040cb650b9a04ac3e183ed03d501f61ae80bb057602b2036c06d0af206f2036c479108a09141fe808902ce01f448c87bd0739005e057892f0af215ec05e835d08e6029c2f082dd01c615bc2ba80350d8e0ad44bb84090186005c326819700c604f421f86b10d7600040928237042604740d4839500da0e6c2158439094e0252036c289005611cc2e5889d125e05242d48085023e17d42fe85ff13c60bbc02a80810e4a01b2040c92701a21ffc395846d09b213241bb401780560a0c497840905ba25dc1ae8473014e0c24040801704e208dc1ca80e5014e183421d817102c60fea072c27501fa0b8c07d4081881225dc1ae847304ce243c08d8093064e0e3c11c816f0102010403540e1909e036a057c92f05ba038c5d1803500562d942b78a9704c2076425b8575155a09f424987df0af215ec05e8b790eba32fc04e8c45124e30bc05785930ffe1cac48980df0ee2055c0d9885b188a30bc0158b6504fa1d743b887c31a0232fc13081d9028606343e980db007e171c33c40db9a02090412f83ad02e9030e49785790af602f420480e305ba25dc1ae802b08e6029c100805f00c61dcc184800104ce243c0498327047205bc0b5843901a501ae204835d08e625dc09e830904ce243c04983270472056c13a8439051601aa05ec05b0e7a0562057c741124d027644e81d0812f24944978047192e2e8c49387ff185e32fc395813b01de037c10d83a8812309dc1a040818122289a03cc37911fa030a027c63f0ff2029c076403f992e05ec1568c9f013900a616e802b16ca31140aa86b705ca0b8c4948189014e10dc40c8921155a12dc1b381d9124a15a454b827d066a020401a892f00522de410886c71746248c3ef841d02fe243c21d816d12ee013c04b8215000a28144cf8176805324941ab892902aa1adc0c4881912420b94053847305ba24bc2b4807908120fc401481f70126067c21f897701b600fa03cc92f174600ac5b2892902aa1adc0c48819155a0d9c0ec82dd124212dc2b48a9704fa0cd43ef8143068632040538c9709b6164c2398d01197e311461780af031a03e420e817f0fa6013c03c877710b6020c64f899d02561f0a057c593188a2e8c0158b6506ce07640d78c2f07961b4421b8c970ffe1cac01a8b7901c60b7425b8cbf1246157409d889d0bc215bc19a8403152e1f7c06f821b025602f40c689130f8619e43e9827702f61ddc156885b193e073c3e3824107260592040c02b16ca24a40aa86b703122064556836703b20b7449084b7124a15a454b827d066a10dc64b83430ffe029c640872b1a0232fc4978ba302861f7c0408921192e32040aa86b7091a11cc16e8d01197e02bc20e817f12a625dc03c818d01f21f4c3bb8218815f0f0416e408182560fd41bc87d30102070442d81cc81032ab416e8921096e2e8c54b802b025602fc02e4079924212341ab82dd19560cac0c882e901ca02bc21c403581c60b740158b65188a07a4497808106ba11cc05885630ad22a5c13081d9006a10dc49380790ae900d60458ba30aea2ab4007827d124e30bc19a81df0fbe029c48980450f8605dc306803501c21f8410880db80aa0a32040c9e50af2016c497826904fe081405b4079801e016c4f28212801f24bc16e82b501c6029c007828303fa00ac23981e50136020403c835d032a124408180b901ea0cb417380e905d2129c01287650762075c363852907761784099850a801f038c49780a700560d742b4840908e6065416e8491017203cc2538025001e026c10580db03c2079c05983bd055103ce239835d032a01c405c80e9087e00940048933041501662ab805881c724842ba40d7988a281465f8927185e164c21b819a8197249402d89e5042502fe4918b2d01cd01164928569152e2c7448f8ba300562d943b881090ae900e64bb8b2c804b2e8c0158b65004a24942b48a9704c2076416e804500ce248425b8aad04fa0cd43ef81431902325c688892d197e00e400e8021065626bc3e5812b07ea1ddc42d86df0dca02fc4f28212817f340448d839302c900e60158925041a15a44c880f305c611cc0af82dd008a24b401c89250512084a01cc26704fe1dcc0098039017e00240fc821280cf24942ba403988e6057c1338195047e248421c806701ae0c7401c87371265019e49280670512084a033c92104ce09fc3b9805f124608240f7404580562d940128929124a08342b48a9704c2076464082dd192e34444968195174632fc000873300b615d46808921155a11cc11f84b700e2022c13e8143066a1f7c09583f506f21f4c022802b16ca009449489250ad22a5c13081d917460b742ba8921096e2ab413e8143192e320419a87df125a04ac1fa837908e6065411f8d11197e045c4918b2d0276039c047805d0eee0882022c267063a019c4ab80cb003a008402240cb8872200c4da81cb01c2038c4918055042217843a440678056016c23981951a021ccc0008cbf00ce00e400e8045865626bc3bb86e510b6246c1c98164807311cc0ca8067047e035c490843904ce0c7401c80cb0089083649489910ac5) (q (ReplayFast.packedGroup 6 0xe82003c00f004e0b740148921005600140078071007210240038271087e00b403a8119012609d41408050800f010416e8029124212dc5d18aad00560014007897712522494023807101e200e454b812b040a2de458e8b65084616741b381d901b20cd43ef814308120d7423980070052001400782dd124225dc01c835d08e6114409e8125046e090c08e81a908720e6c053400782f2001c3a0839d014e201414180b300b1014605380c6800f340465f892919020fd403c87d31a2224b4622802b192e087c2c9837310b6246c12f81750726348c69283df10ee21d404783a7038a001a020cd01197e24a45d1802b16ca24940238029155a0d9c0ec800f05ba24844bb8b1d01b2050c64083350fbe12dc03880f1125a00e454b812b07ea01e43e985791a2208145bc8c4506ba11cc39b872b123230c41448081086a099c00c8125046e090c42d811d01f610e448d821f062a0bdc189825f00e6051c0838175035202841e84029924a15d2013c12301fe06640cb843e801f24944938929125e009c014892f008e248c2f0803b08e60d740308195124e15d4471889d0eda029c007849b0512084402880e8804f15d402a8c971902249c0138593008230bc62287c3133a327c2b48a9704c200ac5b281d9035e2e8c1e586d116f2340465f81b9066a1f7c07c818d03661f4c42d80db174624a4640802b197e01dc58e859c805305840ca80290049009e2b48a9704c200ac5b281d9185e24bc5d180411252320465f804712462cb40da83350fbe081c0338929125e011c5968569152e2c7428b8041190230bc5d1802b16ca09840ec81b5066a1f7c10389230ad617845bc8055192e32fc013805f10b61ddc0dd82bf0c11019e07382910032216c02fc929125e011c2b48a9700562d945bc82af1a0232fc13081d9035e30bc5d183cb036a0cd43ef84691902010410380790fa6248c2b585e100aa073404b80da80ab249c3a08928808301042ba892480830b7449084b7155a00ac5d18039152e04aa011cb6505560b7a00cc1c11251005e493892f008e1d040c6400585ba00ac58e832516ca07640d78ba3000a06745c6819516f213bc3ef840f124a24bc1008d01197e018c0098923165e2484556807f096e03643ae82270912005c54b82d9071624a40238c450636267c1a087d3190201740e0885b003205ec42780da80330b740028013124208040318923034624bc239812512ee04f200bc9250ad1001616e8ba3005601044908aad096e00140958023152d00160028927002e1d044944017802e00646228005185e2e8c0158b65163a0c940ec8041155a036419a87df12260c6c3e181af0796249c2c986d11a0232fc0c681b3007e1f4c42d80da808324942ba4017925e0d74020801709ee15bc0734041817224942ba8023152e2cbc00c8005124e0b74497802b1746248455684b705b200a40124023924a15a200bcb2d05ba24940028927003213dc490802900e224b400b892880332494002892f040224a40238923001e178436386470981003e49387ff0af61cac109850d0dde120a006cb6504ee008c19e4005814e0b74492892f08120d740158005046e24ac239800d028e13ec07e800102f20c4418580e30872019c3f0857b12461dcc02f400d85c60012004c1eb0355001649489250aea0b745d1802b16ca2c7419281d90ade2a5c13283350fbe0dc4492892f06ba11cc0bc840912ae07f46808cbf12422ab425b812b0912021421c8123001a129c0028047006e0cfc4918b2d017e099c2e9838b1902046c049848100f20e3c29881f70fa6051461882910382216c0438b79011225641e980e0800b0b74492892f0056003c2b7892d010a0d742398179124210e44ab800d17462d9458e832503b22a5c13283350fbe0dc425b8aad02561224004802b16ca2ab416e8b1d001e15bc54b8921096e2494497808506ba11cc0bc8439024600945bc85cd174604ac19281d904ca0cd43ef8c45140a129c4ab800d06e2122420481fd03fe340465f897704ce046c049853103ee07cc6408c3102ae020403c81c10fa6216c02a82dd096e2a5c492892f174600ac00282d900320104024806b165d01564b8884f01b5002649185e1113a1b1c04e805f0e920bf402a870d001224b42e5889d00560d7423981790812340465f811b01260e3c0fb8c81043e23d403983a08013099c21f80090671022605982cf02820aa2043c12f0a79021649082dd125e10241ae823912560f5c08a83db03fa07fc09184a7036d01d649784090472024c16e8071087d00e64928568801f249427b856905ba00ac497835d08e605e4204807500720efc1d18105190224a40ff81fd029e11ac08d854703f6248421c800f0516316203ac4a7090e04da01cc92919020b740ff81fd043a021401c810100ea00e416e8337124a00ac23983810a6215bc14588270082250c14e85750676248203ac08900560b744978473058e06c42048093066e01d404a826d010d025604a8273033d025616e802b125e11cc16381b100ea102401482a481130b744978409012607f40ff821d010a00e4080833712ae033c0cf4039925e0d7423984090a8e0e3c1d181b1023600e2042c2dd03fa07fc10e892f08e610243b2846b125e10242a3835d074606c408d8929190200e601582dd125e0d742398179010a248421c8b8d020a) (ReplayFast.packedGroup 6 0x141c284cf0179000e11a89250aea2e8c49480271862006c2b785d300562cb458e80dd0c122d9413d8aad0aba0cd43ef8465067a249c1978469005224bc15a8cbf0006249400285c30bc22274201802c800724b46898369124a00cc42d842f0022000c2478c810522213c09d80230306094c01280a6804700ac0ca80271862249c622897105c211cc11f40038002167c65f8a97124a344c0138c31003618240158b65165a09ec2ae83350fbe119419e892d0066216c1978469005210bc00887c70bc212dc4978b790d8e00d40c781bf0006074c27f862302ba107c099892f125a0da40138c31003618242e9802b16ca12342b58567188a256401182ad084d00d65bc80271862006c2e98a97096e2cb4497892700562d9465f8c810522213c1e9883f0dc6253c07b80a3188900ce00d8027186200646408290805b0004389889d000a23d42e58073099900a61a089288037006c2ba8924804f24a43a08000804b106c49087f70772076c0ee833309d9006e5d18b1d155a03642e9802b16ca03242b7859c8023263c37483e902e900263048741186100064928000800f164c1b94001800224842ba400180562d942ba8aad06ce076416e84b7125e2e8c1ae800504ba11cc64b8cbf0002249c61785930e56001c2b481031252320454b86b70df61ffc0dc81890ada042c0a58335102e1d5444684050fbe31140a18035031a344c09581c30ac2086c46c8138800f15d4556836700562d940ec81af125e2e8c0008c2f0796249c395859305ba12dc002825d197e2de4363888d0ade2a5c0dc83350eba1f7c234857b12521bec3ff83970e32037c2bc8771017a11946898b1d084619e4304809104ee06ec42d842f0dca05d41c9898f007e011c2f6856b0eb6131a000c001125e0b744bb80a5002209fc00385930aea2ab41b3802b16ca07640d784b700362e8c3ef840f0bc224a41ae800504ba325c65f85690af22a5c09584890012018c10086bb0d3a02f40168c81125a344c24680bf071627cc03c800f0356017419f841b0ad60b0c02b4009925e2e8c16e84b70aea2ab400d87df06ce00ac5b281d9035e103c00089770ad22a5c09584890af209fc002892904ba325c65f8025023a0e0c05f838b027602f40478d1308e20d6c622831b001100962bc800104fe24a400387ff000a1bec012818b08e60b7400280bd02b2191c49688330d7a03ac14786b710610096015847305ba14c44978ba3096e15d4556801b0fbe0d9c5b281d9035e103c00089770ad22a5c0958489000e1784494835d000a097464b8cbf0896084c02d892d1a2612340758c810276113401283f5017e1f2c02e81aa801f04ec10d84471142100a004cc810011000616e80711902001c494847300020a240cb811b0896003c35886bb051e01ec40b8811000a22343ff86fb0af61fb406a883104b620e40b984c509ba0a8a007c02b05ba24a44978ba3096e15d4556801b0fbe0d9c5b281d9035e103c2b78a97025612242f080070512112c01383f500f2311440b86c7000a097464b8cbf00de15ec2bc8029017a24b414c813b088e06ac05f81ea800f320449782dd174615d4556801b0fbe001c6188033001e344c0388d11027e099c494827f000a15e405e4033865e11a401589291746325c5b287cb06f232ac65687bf040e1f8c32e89f3122631142e08128803700ac5b2836703b209f419a400f800e30c449782dd005624a42ba8aad00e212dc5d180050d8e15bc54b800112ee04ec0958207001e279402d8212801f2a5c2ba8aad05ba12dc015892f174625dc0958c310bc224a4002825d192e32fc496848d017e0a440d587bf0656023c10d801b09fe188c20f810c800324bc0028267000204fc49689e50425001e61882dd065e24bc5d1802b16ca15d4556836703b215bc54b81b9066a1f7c2348473032e046c2988929096e0d74002825d192e15ec2bc80bd125a344c246829902aa3204596813b0256081c03c800f1a26001412e802b08e60b7464b8cbf0162079401d85f7011e001a007c025001d00a6144892f000a3444689829905d5009e363892f008e15ac1824025925a32ac04788f905d2026415c400f840e00ac65f81ab05b20a42003cc4503850016497800f000a00ac23982dd06ba0ad42048925004e129c01480331242029c2b48283000e009407981810236026c19b81e108d5001e65f8ba300562d940038b2d04f62494491804d066a1f7c640802900662ab416e8921096e15a454b812b07ea31145bc80371862020400c885b02763404494814300f21f4c002800f0506073406d809d03aa086c0418c9f192e01cc32e82d912e100de4928007005204ec4918b791a0232fc4948ba300562d940268b2d04f6050c64083350fbe00cc55682dd124212dc2b48a9702560fd403c87d3048e31142c98741192e0dcc42d81cd013a086c0418c9f05b20172019c9250ae900a64928029124215d2014c00f049a09b401384a7000e2494204802b05ba0ad41ae8929000a11cc0388037067e09bc09e828900d2046c1e7809302f210cc1c7853100f6213411c8145087209d402582cf0a2a0504060892d055224ec01984bf06521ffc30d879b0f3e02da013c1230332003c0cb843f000e248c49281610d8e1784204835d08e60b743d284031426031400882e3046e04fc30881c903c60e5412a85cb00fa))) (q (q (ReplayFast.packedGroup 5 0x61a000c2dd197e000c01e801b005e0d2c497814d004600d42048b7916ca24a40238c45000210dc2b4892d18622a5c00e88ff04c22c741078965020a07645d1833502862ab42ce812b0fbe28143e1800d0052061c00c8c8100a9000e00d82dd125e008400180a7040615d42bd8579124225dc00880050326153c44a89290072007c2048237087200c40d6839a8063068c0d2838c80230054494400585ba001400181310aea24841048065125e00841aa8575124215e42bd80a7125e00b41fc860d0092034a002c497000724b400180371251000e16e892d004200bc49781f1125200c40718977002208fc01f82dd0812249408e81f1000a0e341af8193000624a4019823e80230b740178b65002a24bc0238569152e09840ec892d01c608240458cbf192e31145d18d011a2207a401d83c700922c74022851f04ca238c19a814318621f7c3e1891300ae055c3e981b310b6246c00886e902ea0e4c6918d2510ee023c3e38c9f1902267201fc2370a9d00ee16e802f16ca00542b48a9704c20764496808b197e31145d18d1103d225a421c8c81163a0114132833502861f7c3e581210fa61ddc42d891b00221ba43e38175193e0e4c1f081d3133a1f0c61887ff0e56013a018c9290001008601d892f083a04c400e8031092e008201dc92d125215e42bd803e806300dc49440218ace0d8c01d8928803b008400e823900610016002803b1251012e00d80410af21c54025405784ee00a202acb65038e07aa000c00100d90146000812c807b000401e404d80020bfa025c00105e101060008150807f00040a9403b8002044201cc001084900de000837e806b000409a4033800219c2016c00109a1009e000855a804b000405540238002068200dc00109590056000809e800b0004046400380020c3c498400192520b74497835d0006248400089230046006c49387ff000a158c10289b5014a07d2002c925125e00044918047197e2e8c0018005003609ac49084b7155a00ac54b812b16ca06142e783350fbe311461789270e82164c48981570366216c0a18017085e1f0c01187ff019a037c5bc816d0cf200fc23380151a26004200dc92f00062484002801b125a032a00ac00500b60052011c003124a24bc490872b0e661cd44938015125a006e000892312ee01c40784015800a15e451b40038aea2492000c001124224942ba4001925e009c4938001000a000c16e8977040a00542468322802b0054497800300020b744928027124e001418a830d064615d41258251068a029c08c89c0802b24a4001892f00020b74492804700e2009c493800500360c8c0898345087e08dc00a401b8002) (ReplayFast.packedGroup 3 0x15d459680dd0012006464081ec800f32fc0c34005858a0c6a001c04d030d00060008015125100064978cbf0002001464b802f16ca004c556836703b2069c0018d01003630bc0dc83350d8a15ec2bc802d125a344c26d800708d224a46408047002e03e406b81870eee0adc0224007805e2d94556836703b206e419a8ba30fbd001649480010e82249a001c0511251000600d803d12520054013800100820094109400185ba00bc5b28001125224bc0238569152e09840ec8cbf000601445bc892d024e007426d8105163a25945d1859d04ca042455681430256043c0218d131a02311464b8c81024205a41bc8c31000e)) (q (ReplayFast.packedGroup 2 0x14c24485750ad232fc0028c97017e0e2c4948015000224bc640848100f2248c2f0803d00361b1c05a8003001e1dda002cba305ba0004596802b16ca002c13d8b1d064a248c2e9850f066a085c0be840f00a612242ba8569125203741c58009000a00a400382dd125200040158b6500a6248c2e98b1d0ad2) (ReplayFast.packedGroup 1 0x92512520144494801500960b740008b2d00562d94005827b163a0c9449185d30a1e0cd410b817d081e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008008000008020000800000000000020049000000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008008000008020000800000000000020049000000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008008000008020000800000000000020049000000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 84, 87, 90, 101, 155, 173, 183, 207, 219, 234, 250] 0x400040008008000008020000800000000000020049000000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
