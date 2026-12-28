import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3646a895)) (.fork (leaf 0x108175) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1111f7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17627c4e89b) (leaf 0x13583a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822f45a89d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x11518d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16a2cc52895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f891) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xc758723e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a899)) (.fork (leaf 0x18628c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c457891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63b4758cb)) (.fork (leaf 0x14227c4b88f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb6d66234)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16a2744a893) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822e45a899) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0xd5da4346)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(prev h 10 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744d88d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1ea3cc728e3)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16224446889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023c4778b1)) (.fork (leaf 0x16629c51883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xced96242)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2444688b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x73066)) (.fork (leaf 0x1762d459893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1be27c4781f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbfd782ee)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1622a453889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xdcdb224a)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc33837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1762744d81b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba3544e85d)) (.fork (leaf 0x10d18f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1822844e891) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xcad8e240)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b859)) (.fork (leaf 0x11e23445883) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x5602c)) (.fork (leaf 0x1622b448831) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xbbd702de)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d639c71863)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0xd9dac248)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 11 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021fc3b86f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c4578ad) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23a472869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb2d5e2ba)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023846c8a1)) (.fork (leaf 0x16625449883) (leaf 0x105603262))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xd259d338)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4e899) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xc357f2fc)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3a473867)) (.fork (leaf 0x1722644a889) (leaf 0x110619268))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822f45d89d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdf5b736c)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1dc39837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b62744d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1fa2f45689d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2e45a895) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c22844f821) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x120810)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c23646b859)) (.fork (leaf 0x19224444809) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x85)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14227c4781f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xb8d6a236)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf61cc2d853)) (.fork (leaf 0x1f22e45a899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1cc31853) (leaf 0xd7da8248)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 11 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021f43a86d) (leaf 0x129822))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10ea1b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ba2744681d) (leaf 0x1378be))) (.fork (.fork (leaf 0x10915f) (leaf 0xb0d5a2b2)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x116a2b)) (.fork (leaf 0x1a22c448889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xd0d9a244)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f636c6985b)) (.fork (leaf 0x19a2b44688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d459893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11e80c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422644b889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12681c)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 0 2 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10f1dd)) (.fork (leaf 0x14224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1101ef)) (.fork (leaf 0x1c22844e821) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x121892)) (leaf 0x10f1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235464859)) (.fork (leaf 0x19623c45883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x125643484))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbdd742e6)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0xdbdb024a)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 12 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x14622c41803) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822c4578a9) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1101e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb4d62234)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e639c728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xba15426845)) (.fork (leaf 0x1722dc5a899) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x108a0f) (leaf 0xd45a1246)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12222408809)) (.fork (leaf 0x1722d4598a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4e821) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x11f80e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239c53867)) (.fork (leaf 0x1b22e44c889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xe05b9370)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 10 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 13 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b235462895)) (.fork (leaf 0xf21dc39837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de39c63867)) (.fork (leaf 0x13e2744d81b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2d45683d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746a89d)) (.fork (leaf 0x13e2444788b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ea2d459895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c48821) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xc7d8830e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13224444809) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2023c460881)) (.fork (leaf 0x1e22c457831) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xb7d68236)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba16c2a853)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf61d439863) (leaf 0x124818)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 6 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee3646b897)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c54869)) (.fork (leaf 0x13a2544681d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ee3cc738e3)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16228448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ee2e45b837) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c62cc51883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x122814)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d459833) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22a453889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xdd5b324a)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 12 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e43b875) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1f63ac6d8cb)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x11218f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x14227448821) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xcbd9031e)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19623445883) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x5a034)) (.fork (leaf 0x10e1b1) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d638c6586b)) (.fork (leaf 0x13e26c4781f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbcd722e2)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2644b893) (leaf 0x133836))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62f45d89b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13e675282))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x12589a)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239454869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x138840))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11a804)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a626c49883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45b8b5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x123816)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844f89d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xc4581300)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3a473867)) (.fork (leaf 0x1722844c889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1da394568a5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622b45288d) (leaf 0x144681286))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdfdb836e)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 13 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62744d88b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1da394668c5)) (leaf 0x10f1bd)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba3546685d)) (.fork (leaf 0x15e27c4780f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1540e815)) (.fork (leaf 0x17a2d452895) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c22844e899) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xc9d8c240)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c64859)) (.fork (leaf 0x19226444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda14426845) (leaf 0x87)) (.fork (leaf 0x1822c456891) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17e2844f81f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xb9d6c236)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45a839) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xd8daa248)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021f43685d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023f47d8f5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb1d5c2b6)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x12e25449883) (leaf 0x131832))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xda1ac1682b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xd1d9c244)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc59893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xc2d7e23c)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b22644b889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722c454889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdedb624c)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 5 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc758db)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1d239c728e3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224447889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023c4778e9)) (.fork (leaf 0x16629451883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xcdd94242)) (leaf 0x1da344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b23544c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6704e)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x126645274))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11d88a)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e27c4b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62ec5989b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1111a7) (leaf 0x142854))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0xdc5b124a)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14624c41803) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc54831) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3b4758cb)) (.fork (leaf 0x14227c4d88f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb5d64234)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x1722dc5a839) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2d452825) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xd55a3246)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xc658523e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2744d893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xe0dba372)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 10 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 13 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21dc39867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x112a23)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de39c638a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2d45689d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11718d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f891) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xc758730c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b235c6a859)) (.fork (leaf 0x112a23) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f460881)) (.fork (leaf 0x1622bc48831) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63b47586b)) (.fork (leaf 0x17e2844f897) (leaf 0x139842))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x11b806)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822e45a839) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xd65a5348)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 10 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61cc3585b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c64869)) (.fork (leaf 0x1422744681d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1de3ac738e3)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a224446889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc53837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c629c51883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xcf597242)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x79072)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xc05792f0)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722a453889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe618c29833) (leaf 0xdcdb2362)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 12 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0x128820))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1de2fc578a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17627c4d893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1da3ac668cb)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3746689d)) (.fork (leaf 0x11018f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844e891) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xcb58f240)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c4c859)) (.fork (leaf 0x13623445883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5702e)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xbc5712e0)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e2644b893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2023e440879)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e2bc53827) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x12581a)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021fc3785f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1622bc56891) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb355f2bc)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x202384688a1)) (.fork (leaf 0x1a625449883) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xd2d9e33a)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2744680d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc59893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4e891) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xc3d802fe)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b22644a889) (leaf 0x110619430))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x143856))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdfdb824c)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba35462855)) (.fork (leaf 0xee1cc33837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x107145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2c45782f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce31c53867)) (.fork (leaf 0x1762744d88b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ba354668c5)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3546689d)) (.fork (leaf 0x15e27c4788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de3ac738af)) (.fork (leaf 0x1822844e899) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x120890)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15226444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7)) (.fork (leaf 0x1622b454831) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb956b236)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x20238440861)) (.fork (leaf 0x1722d44c839) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141852))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0xd85a9248)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 11 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be35c69897)) (.fork (leaf 0x1021f43a85d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x110a1f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a472869)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb155b2b4)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023846f8d1)) (.fork (leaf 0x340580a012223846010) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x620bc1682b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xd159b244)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2744888d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc598a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11e88c)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722644b889) (leaf 0x134838))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x14227c4e89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22a452889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12689c)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1de2bc5382f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16224447889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1121ef)) (.fork (leaf 0x14e29451883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xcd593242)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646a899)) (.fork (leaf 0x19626c45883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x6604c)) (.fork (leaf 0x16e2d459893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e25c4781f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11d80a)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xdbdb035e)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 12 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18622c41803) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x14227c4d897) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb5563234)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xde19c27847)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10a16f) (leaf 0xd4da2246)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1322240c809)) (.fork (leaf 0x1722d459895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844f899) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x11f88e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c718c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xe0dba24c)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 10 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235462855)) (.fork (leaf 0xfe1dc39867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de39c53867)) (.fork (leaf 0x1762744d893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17a2d44e83d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23746689d)) (.fork (leaf 0x15e2444788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xda1341680d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23bc758af)) (.fork (leaf 0x1822844f821) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0xc8589310)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c23646b899)) (.fork (leaf 0x15224444809) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5)) (.fork (leaf 0x1822c4568a9) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xb8569236)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1e6394718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722d454839) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x124898)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 2 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be35c698c7)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17a2744681d) (leaf 0x13783e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1f63cc758e3)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a228448889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xde19c17827)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x122894)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b634c6585b)) (.fork (leaf 0x19a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xc157b2f4)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13225c4a889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xdd5b3364)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e43a869) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4d88b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x12223c46889) (leaf 0x130830))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10d1ef)) (.fork (leaf 0x1822844e821) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x121812)) (leaf 0x394368670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13623c45883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5b036)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x125643274))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbd5732e4)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16e27c4c897) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec5989b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xdb5af24a)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x12622c41803) (leaf 0x12a824))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622bc56831) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb4561234)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a62cc49883) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x20230440841)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x123896)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec59893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f89d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xc4d82302)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22844c889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe05b924c)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1622bc4782f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ea3946a8c5)) (leaf 0x1161bd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422744c821) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xca58d240)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23646b899)) (.fork (leaf 0x1922a444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x4e01c)) (.fork (leaf 0x1e22c456891) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xba56d236)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d639c718a3)) (.fork (leaf 0x16a2744a815) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf61dc39833) (leaf 0xd95ab248)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 11 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1622bc568a9) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xb255d2b8)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023846e8d9)) (.fork (leaf 0x13625449883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0xd1d9c336)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13c848))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xc357f23c)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422644a889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22c454889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdf5b724c)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 5 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744d895) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1da3ac728e3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14224446889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc53897) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c629451883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xce595242)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1be3746d85b)) (.fork (leaf 0x13a2444688b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x1762d4598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4781f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbf57723a)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xdc5b1360)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 4 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18624c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1822c457891) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3b47586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb6565234)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2644a893) (leaf 0x132834))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba16c2684b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd5da4246)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x10f18d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x19222424809)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xc6d8623e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822f45a8ad) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12781e)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 10 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ea0c5c18b14a50f763b58a60823b04740e243d993ca27ac53743d5906a2c6c41741a7834e07121e7c759139a237a1bdc37b14bd09f652e827d157609e213ec27d14b90f2652886fb07910f2e1f78a628793294423889750bf908ce119822d0371023604684d114bd0ef6529812d074606020bdc82d02f620ca1ddca5713e21a9a1dbc1e70cce16bc2d343b1825a0d521d5c76710590ea641a8b11106506160c28a52873f14cc527439d86620e5620583ea870b103c4fe8a5686d320f41b4438190f221c4537437f86120bbc1bec2a3054a06e21bdc32f102e0da642081c486c714dc527435f94ae102c04981c2869f102c20686ac86870cc4530834313be0d32079c0f301ea06f21a6c757123a23821a3c7d90fba06ea1a2ca57039a2aa40e443358612293a197ca5f102605f440b429b94b6293c19683110372080412a429785360a5c0dc432d949e0c44195c08901ad0ca6150829f03710c9e141828903790c9677c8f0884a309446a7432384a23532190c2511a950c661288d48860f09446a341f783ee3182181c1f718bd0bf60fb8c5c85d307dc62d42e783ee3162098c13118a50b960988c5085bb04c462742db8262313216cc131189504ce0998c3485af04cc61942c9826630c215dc133185d0ae60998c2c856b002c6124227844e2f3a159c22717990ac61138bca855f089c5e4421984322eb210fc21f17390ab610f8b9a844308845c7420f84422e320fccb7f03f2083c5b842a983f22db2148ca4d091d0a36524847a85030c0417742778c5e16d430142738b02160c537426f8eaa247447142639ac21dac6b142519a8600046a2424f8d6a1adc35c86bb038a1f343e88a6e83030604529422b9316294c02e8a5c84530224042422391ae23640dd421d94a2180c56c860084372e945d38215899e2952099cc2903ce30aa098cc47189204be09785d30baa295c0998a60825f294c097813114ae175c5304203986e2a8c61c41f798aa07ac62b41f5982a304c5f48a9f17d5002e5ea800b044a089c60781f5177e2f3c5f0800b044e086460781f518222fdc5fc8be917d62f745e68229177907d65ff8bb515262eda005c22b049e089c5e882251786088c5d9821f174608740fb8203042a086c0fa800b1e0e3c14599400b80162d020fac1f5169d086e10d8b58842b08545b3420384062dda0fbc1f7170d087610e8b94849f2f945ea422b844e089410c8bfb17fa2fa45f58bd517c22f3c5e08229975a2e945478ba683f307e45ad81d116b907e60fc8b5e844f2f140f48bc6844b08641118bb0843308941138219041e07e45c08b8316f62dbc5b88b6b16be03445ae422784422e42112c21f173d088e1118221043a2e4a111c21f174108865c480031715087e5cb81d9173108760fb8219170907de10181f716e9080e10a820316c9085610d821516ad086e10d821d1e0a3c0c598421d80162cfa10dc1f5169908660fb820f16e507de10181f716c5080e10a820316a9085610a82191e063c04597421980162cf210ac1f51695083e0fb81f916c107de10181f716a5080e101820f1e023bfc596420f80162cea101c1f5169107e60fb8b5103f2080c77e8efb1651080e0058b3683f307d45a241f783ee07e477f8efd165507e60058b3883ef2d1c0faca4b1685002e5238b348013002456b800a83e7002456a800a83e30024569800a83df0024568800a83db0024565800a800f002455b800a800b001453f800683d7001453e800683d3001453d80068007001453c80068003000453b800283cf000453a800283b30004539800283a300045388002838b29345248a6a837b292c5238a68837729245268a668373291c5258a64836f28fc00541b3947a002a0d8ca07001506be4d0800a835b22bc00541a78f06001a0d1c781000d066e3bf800682ff1df4003417d8ef6001a0bdc775000d05ae3a0800282af1cf400141558e76000a0a9c73900050546398800a82831cb4005413f8be2001a09ec5ef000d04ee2f68006827317ac00341378bca001a09ac5e3000d04962d18002823b13dc003411b89ea001a08ac4f3000d044e2788006822313b4003410f89d6001a086c4e9000d042e25980028207129c00340fd8946001a07cc4a1000d03de24f800681df127400340ed8936001a075c499000d039e24b800681c3116400140df88aa000a068c4510005030e003844f000902fe003844d000902f6003844b000902d60038449000902be00384470009029e003844500090296001843f0001028e001843d00010286001843b0001027e00184390001027600184370001026e21480088133105c00440978456001204ac2270009020e11280048103088c002407f8442001203ec21f000901ee10e800480f3086c002407784320012039c1f3000101c60f7800080df04fc002406d82760012035c10d000101a6053800480cf0294002406581460012031c0a10009018604f8004809f027400240398136001201bc099000900d604b800480670254002402f81020002016c07d000100ae03d8000805301dc000402780e60012012c0650009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xbca042c1d90152024c042443583a212ba1d2c919123611bc22d427784ee29421cec39d14c500261d28009063a108421a44fb949e14c4571836287e7132c0f486c910b613ea1f7ca6307e62b241f745db87e6298a1f5c3eb14c50fd61fa8a6286ab0d5453045d98d5e295a2ebc6ab14ad175634a8a548ba71ab452b45c18d52295a2d6c0070e6916a63028a50857b0af452f45a780021d1a0f7c1ef134916964878a608b47244453041f183e2282a2d0c0050f0910be48a8a6083e707cc21740db81b6293a297c52f149d167e2988a4e8b3b1b9452c459b8dc229622ccc1e909f5165e40a8a5e83f700040fd4595902e297a255c0030955164e0f688b48b231f0c52d458f8f82296a2c6c1e7022d0afe15f8a5e85830b0452f42c5858a297a161c2c314bd162e0f585f28b03076404240d581aa293a06bc0d7149d036606c8a4e81bb0374527425584aa296a2b3c1d10061061e0c38a5284a7094c52d435786ae29821aec35d14c10d6e1ad8a60877f07bc1df41838306294a0bcc17914a105ce0b98a5080eb000c03a416f82de29420bac17514a105de0bb8a508ac3079c2d341c7838e295a0e4c1c914ad072e0e58a5684bb097452d425b84b6296a12bc25714b5156e2fd8a508aaf180c52845558f72296a2a9c5fd14a115463dd8a5a8a9f07cc518454d8f7e296a13fc27f14b909d613a8a5c8a9726ec5314549937e298a2a3c0091481150e4db8a628a831b9c52c453f8d26295229ec9b914c50fb61f68a628a77076425c45378dd2296223bc6e314b10b2636f8a588563002421a404b92fe126c46f40498096012452d847714a1088616482b1183a307c60a8c1303ea08841588c1d182615e460a4221949e03ec5ff8c0317de08845ea42b1856214dc29d82b117aa08845f88bd7055e12dc10d82ad041e13ac1548b69150a2daa29dc2b117d62fbc5ea82208a6f2fa45f78bd5044114d6703844f1c1114ce3708a5882e305c45284247847e091c0dc452d817202dc0dc452b949e1bd4266839e8a53294c0a681270301149e5298121031e062a292cc970c6e3262290c98b0a3f2584589895889d713ac5be44cf899e3b3228ec4cf1d950ac61588c088437086c5d444b7896e2ee228dc98512c1146652d8045004e095a28bca5f0eb2223440945158f7a296a288cea71d5214441d78a608a27297c184830d14b61d6440d45119d4e2634754450f9b6a0a2c6db450d99d61af4676450b9c0e210c704450994b6095403f82568a0f00140de45059a520ad4693450399f233ec6758ced19be2ad466b45018d4e295a27fc2ed152e0bda12cc25914b513f638e86de89f31bcc37044f7825a0d7227aca5b04ba2a0c12c44f386fa0fda0c4c18914a513c64e589c714dd014e52e822f063e014a277c83f107629ba276c7db0fbe0e561ca8a6285f70bec18d82f68777295c27183ba88bb0e9c0a3838886b31e3c23487ba856b1c8c52c429589c6159213dca5b01ee040c3dc4225859e210c52f421984f62972101c35914c107de0e8845c826716cc34941319b6a0a546db400b840613b40fb8131043e3114099800b17aa08645ee82b503ea2fca005c2b503ea08945fb8c0d0016309a276cc6318d9080e6408c7f09da31bc1018c7089db087c62082e506060b5e6318c6a843f0b5c27682b1181a087c1128bf889db308c1588c0717fe308460a8aa118250ac610f8bf517aa08860fc8bd8843f07e410c8bde83f30ac427684ef043e088427581f889df086c5d544ed896e2eea275ca5d09d62dec2468b7889d7294c5bd805f16f113a669a80071a6d139e6b780051ae1137652e8d7d048a35fa269ce3b114e38f2268c4d11d3e260474e44d194b6134474e89831d3d13465288e9d07363a7a267cec909363b1a159cee903e63baa113cef100123bca112c21917c6089c25b8225177d086615984cf04360862267c4b71779086e5d28a55174e086c0468a4e84c729746b18d6104c6085c53041c38386295a261ca55139e12ee2dd8692896f2ed42728bb6896b07a40de44b3893626a41fa44b18d322952223ca4f06160c04223839e895f119422e44ad92de257a254c8e3161e2392253c81114bd12963488a54894733ac67686cd14a907360e68a5687e30fc453144a18e3a1592029ca5d064e06f4029827c893f230c46281ba893b17fc528449b93c2295224cc569021a125e2b981c4892b0e2c1c78a6c891f14d452744878256070a240c341067e06e21c6c38d072229b223ec7cb0faa071223dca5f102e2c3c40c410d8ad204342b244799026297a088c837022220b2237c5910b2629ba22dc91f1236246448e81c50b16163453744599d022484741445792de1e244ad44558c46294a229c7870375113652c86fb0899114637d86e0889f214c42681c4889b296438e86e288972a940c34449919e23340dd44478992297a13cc27914b9111664e8cb288871d9c220c83715ce20c221fc6e914b110f640d8a5e8217137c08583a8834f3ac40f78eb2822304440d3443b838a1d4c40d443991460ea221bcdd91bdd10ce72381ed1c9110a6769842888630cc41f5442d958e0fca215c6b114ad0ff61fe8edc88530ff476d44279236246453744259226298220cc56b15be15b220bc5b70389105632f85a6881f294c1d38184881b213c53743fd9dae07c476c43e395920bd21efc7ef0fda) (ReplayFast.packedGroup 6 0x81c6a9472780b619ea391c30505dd1c6e2a980f90aad1c5e73c8e888e1f0c7c27f4225844a06f2386c5f109a60ff42f982d708520c0a385c6b903891c261798ac305dd1c066648cde8a2b1454585854c823b138c419817b023a15aa37fc4cb10391bf635c84db0ba51bbe46f813911cd1ba60dd846388c607da2ecca570b8a1adc2ec46e794b625bc372c7590dc7154407e85908877297c1bd8369099610ea370c46d0ae6123a36ec96f116e1b3a36dc57109b215aa36cca5f0eb2277c23c46d794b611c44bf85508dab137c29d46d3949e1334381852e822714fc08984b08da3293c2b884c7073d1b3e347869a8a2f0e4c52885bb1306239226bc4d714ad111e52f89df0a2d0cd619a83090ae2111a366c6f3087d1b2605880b303711b0637986ea840f1d741038a5e8d63019403080dc8d5f296c1c9804704a91ab60e38aa503911aae05880b302e11aa62dc893511b91a9e2e485d88d4b1bcc375410994a214243278172820f04240838a6c8d47277c52a45f788ce07da2fac5f50bee237a350c46903ed0cf646d8a63067a2344530469f82861632323ca5f098a277c323410f821e046c2b5464794be1d64323469d949e13242b8839e8d37239c47287550d3316e40e2417f91ca05fc46f4697917622f40dd46958e9e169a349c6f30dd5135e26b86b90d2310ac57e85d28d1f247448f81c4866f0cdc19889cf0a79085610a8a4e8d1b0ad42ce444b94a6112c0c2468992e22592341c23701661922340c1e103ca29b233fc20103f519ee01d80b3028a159a33bc1ab035206e2339c2b5059119c638a86ed0b3919560ef859c82e30cec19c81b882df05bc55581708c9f063c0c981bc8c9b298c4e688c10a79192601e814f0acd0c5e18b888d14bd0926124824b0371191e52f887708f1191652c86f30a810c6672b8e330631190e7068e1e85b70b6c6fe45fd9bc637f22f7cde31bed17b66dd8dd08bd7098c6d245e99b223692274cd911b55137627484dc8bcf33c468345e599e234322f1c4d119b517866628cda8bbf33146704329865232ca15cc2b9191d177663a8c8e8b9b0ae4644450598ea3222273c3070bde383a183c2db0bda37e216dc2db0bd6379216dc2ad0bd2374a156c2ad0a0a36f2156c26309ce369a131c263055a0b6c1838d5884c7098c6c942ad8b9a0ab42f38d1e8b9b16f42f28d088b7b13e42f18cf289f313442f08cdc89a313442ef8cc689a30ca42ee8cb486530b9c2de8c9e85cf0ae41738c8a84530764009832904510ae616c82b918ed016652c814709f22942018c00f001a074402c82330061133e52c871d0dbd105645e81e70b9a16cc20a44b98fde13040ec866909be12e2241c7290905124e5018a00877328ac249432594521952105c3b9041507e60fc85fc843707e4601821b09a2306a16cc1f905b20c9460241a7834e133a2fcc1a70bf117c62f885f88c8339fc747463f9cfa3a3a31ece7f1d1918ee73e8e8c8c73397473646319cba39aa316ce2b064518ae7028e1a8c53380c70d46279c0a3862312ce031c31188e6ec8df08c3736c46e346179b663722309c2fd1b39094668982508c1b3454128460999d233f2302cce719f9180e6748cfe8c0332ec668400b801632aa2ffc00b195117f660182d883f317f40fc8bda8bfb2f5c5f842279dc2089a181cedf044d0b967708ee485af3b7c772421f843e324a154c21f1921002e10f800b192908861548c78843f17f416b830305ca088410f8c428bfb0aa463e45fb855231ea113cee3044d0ff676a83fc899f3b1426745f99d86133a28ecec10a3917ce75f851c834f3a6c0d345f19d32069a275ce9709d5134e74a84ea896f3a4c25b43239c720c8a190ce37064110ce71a843309a63902219c4331c9917be6fa85ed9bc217ae6e785e99b7214166d184e784c6363a17ecd5f05f90ba66ae82e885bb356c16e44dd9aae0b6a131c30709ba139c6aa82631ac9139e2738d7289bb13746c042519a4a094215dcd2305750abe69082ae89d3347415643078bce0c1c2748d1b0a0a34aa274c4e91a71179e68285e599de178e66c85e19986177e65885dd993616f664382e7857231ca16ccc1904350ae626885bd05ce0b6461d8c17057116f66318c6489a33004192cbd717d9083e5b5820e85672da41074227864a089c1598eee844f089c77b4325864a13441598eec89a3089c77a41a7834e3abc2688ea4834f069c75c44eb89d63ab42688ea289d7069c75b44b7896e3aac2688ea0896f069c75a43238646134c722432388663942190c32109a6390a190c4331c9d0c6618c84d31c7d0c662198e4a85fb0bf418c82631ad90c662738d7a85fb13746c442e985d20bf41318d6a85fb139c6bc42e989ba361a16ec2dd05d2098c6b442e989ce35da16ec4dd1b090b6e16d82dd04c6359a16ec4e71ae90b6e26e8d8284a3094416d85051a650b6e2748d4085770c8c15d85051a610aee2748d3e855f0c8415785051a5d0abe2748d3c855b0c6415685051a590ab62748d3a85530aa417e8221187e0b72154cc6318d1086e10d82e905b60aec61e421b98c6319a107c2af096e086c156820f055213aa298c5bd14a911ce2398049149d0cde19b88bf14c1144e46485b30cce158225fce31061638ba08bc1e7029a049c08b44af860a144a237c1d9097e12e222dca590e3a1b7a054c8a710be))) (q (ReplayFast.packedGroup 6 0x22ce34785b911c122c652884650ff122be2d98560915b02843ec87670c851d6e44285928cbb274432e875a90d72954435853e89c3131427048ab863e0be2454c4730aa50c5e18b863091431e2c52d489b8156051401d448d85ce0ca4222873d19050b5616a850b14bd017e02f848d14a5203670886ad8fc2388c219466d8d5a295a317c6330c5d19ae336866b0375202e405880d11bd04f609e81c485ab381c16a8e088f4b008400f81010af2293a3bcc20711c5190672f8e631cf619042f883fd0ef210a42f987a509a522664ec854e912f11dc582859a852736d41498db68c87127c3a885a685270a4c52e43198c860c623cfcdb70a1e1e7c52d47ab9b1a1eac6c5489594b211dc2cd82b5160a0722229c78d08a5224643d886e81b7036c527486d8b7625c446f486b95fe1292122c24514b921a604a81bc90cb295c66a850d10c7337c67a40fb949e2fac07d435d86aa01f41ae485d930e263c277411d94ae1a6c09a811c90b71f9c3f581ba89c31fac270853a853f0a7c116c201045a1d8a42cc9cf0f61140e67d850319aa337a42bc20104bd215623281f687bb33ac3638cec842f085c1ee485394b6096455c82568a33142428c81bc908b38547448e271cf20c84421c7d51ccd20e637b897b0a9d20de55c82c0906704ac1014831899207121b7c36f12422982415c53111b920a6337875b93e2270a103c2070eb6296a413ca5f058a2a3415f45018e32140210ac6f5099a14ba046c08d0429209633189d11385208e4708af511cd207e4e8853e90371d9c2d34819939e270a0e3ca5703962a440e3481794b60c4435746958f0e1a5240ac1130ee51b8e3718a5490271d94418481183c60602407c8b913da270a0d2c8b90349202629881748df31bcc37c81728dc7198c2614591840206e20d2c9ed07be270a0cdca5b008e0e5c12a40d98b221b8c0cd81c4809f035c02780d88343325c64c81a1034a06f224bc571092d201e52d820504b91ff652885bb1306154a3fcca510b7625c42a9405f80be297210bc21714b903ee0fa82d901f62ffa025c74f00951dae52d82531582096a394c887112629ba386ca5f0ed6165a159c2b31cf619043d2870c844314446428a5314a231c439e8221191a3282316c2b30e190c5e18b862c86331ca418b8318896f0acc25b4433862e10ca2fdc5110bf5137625f84dc84c7144425f820f04c636aa16ec4bf05b916f6288820f0b7a3432174c4bf05d1184e25f86128553144415447f58a22088215cc20f0a220ae210fc511043d17ae1078511097e17aa2f1c511041e178a27cc511041e13e2183c20f097e144418342ad841e144425f82ad1ba1173610785110b991f8e10785110b7a341a194c511041e0ca2173c511041e0b9a16cc511041e0b620fac511041e07d2268c511041e134467046018016180216dc511097e083c16d45f1856617c20d3c2b3034d17e615985f889d70acc27544d38566134a31cc7290c7118c6394863086430c5c1904323862e38b419147e18e5239623eac7291cb51f46095858c8f7f1bd43df44fd89fa29623e5c12d03951f0e2818cbf19911f064b3896d14dd1b1e36586c703891efe38e86ea81b7037454080da8f7b165c58585948f770e8c0948180810302040de47b994a216a457a849c8f6f293c184803d01ad010e52d82890086096a046c08d14a908e611a8239037115e660a857918251ec645c868f11c91e967448e8b08b239c473a47a394a2119438185528f433a043b98e828f33083c28882e7088a0ca42928c848f2f0a141438a6c84ff0c9c108827e88c3121423081f68f2304b40c447859b4229746e18dc50f07143c6d48d8b1b291e066df8dc10a1e362c2f4477f87fa17cc21487788efb170457f85008153229c05482f7016209223bbc2f70e1208f4364437192420dc453047458de629522ffc75111bd002e28885ff0e8a320c397877700151d16154800a8e5f1cf463747299ca60cf472a4511986e14c461c42b38a222972107c729041e11cc159472994a21ca41078745149e11d4159472994b60acc026820e897f1ca43978a5a862f38c4717877b097e0c5c52d477b8626293a3bccee7044d1dde110821e87430e841c447759b4236a23b9c9351266071207dcc1501f6304a3b8c30505f11bf637e8a56807700ec2b3476f8b5e154a34dc56b01d615920d1ca5b038a1a6c3aa81a30b211b86527857308da1b843b6cae10b3d1b863708a4e8ed72b8c21e476987460e22395ca550d6e16e425845bf837616fc3954763842607ea189c763112a0c4c52d47639122297a3aec57d0af629ba3a9c28f03790fde20583f6810f023c043462f8c5e07123a5c9f109c620b23a4cc97033e326210dc525190a14120fccde71bf638420fac1f903ea086a3a3c08b0c9d1d161598049041d1d0e6df87419b2a36a2325cc970c96326239fce81126a3a0a39ecc97032e3262395c2230e55080e530820315760d722daca510b6a192c2ab473b9cc639d239cccc119911cce46b8732826b174c09a85008e6f25d44ad4735887a045423c47338e9a169a398c243047a06e2397cd510eb6354a18bce2f062e38c2396cceb0d8e33b235dc6b50d751a9e2dc891f11b9041652b86b70d4d040660a8c13020204140de4139827212c2395c1bb0b56158235dc6bb14dd16066ff8e14810f021c2c047299aa2) (q (ReplayFast.packedGroup 6 0x83a128c29d134e0942320c9a70c811e664d18bd50f3118b64d3862c8bdb0a742f6426393462f543ea82628b7b2f544d185bc8c470a743114437853a10da15ccbd5057117ae5ea89a30bd5178e5ea89a30bc513e65ea89a309f10c1e14e89a317aa1f5418345cd97aa17323f1cbd513461f8a194cbd513460ca2173cbd505cd07d65ea81f4888b268c22244d193462f54268460193461802005c9a3001632ec66942db853a268c5ea87d505b50ff64d383fc8853269c21449cb853a37524e4c9a31971271e4d18cb6938b0a746eb46d991161b621faca6307ea2acc1f649c1892e14e24dfc2ef15360bda385c6b70e1526f601f80b9006126ee29682ec8d5f296c18486ae855b268c14e8bd51b420ab23bfc9a70bf21dfa4dcc36f03d21dca482c9a71cbe17f470b88c91086241432046498a6619224dbc00714d9238629888e1163e20aa4dac97112b526ce4e78a54936316cc3f049af838a26b624284628bcb17941574253957a094a0feca5b037a0c9c0fe825a935725bc460895a935301bc0de411f8e32195c3494119823e04642c649a7934e298476789fb1da1269e76784131da10a766e5829d1b961f7c6e6429d94be0a746e6450399ca140a4d2c2b50b391af61cf8adb06c504e609f813884f71af40eb8a568207296c13d81031626163a2caca5f0fae21ec2ca49a3995a243c65747c394ae335c67187c293430c244c1439b873626624cfc0450512214a433c86710c210f24cec8431cf1266648e88e69327179c26e404d88e60134528499199d60754676498f8cc629624c6c31f015a0bc24c1c31f015a0bd22d3c1bb10b6169a4c0c2a705d925ee43f831305ed0b665ea8bff0af20b9a07dcbd505b203ea4a3cccb19be251a487c90f14b125e62198dac92ef297c44584cd094d25ce18280ad05e5258e3c4878f0375242e4b788e68a67197c33081ba85b315e416c45118df611da217c98b116e257a212c425162210ba17fc14d029e0df20a5c31b05fe0bc20a4c14b02920df2273ca590dea14ca25fc2af19ea342a1dac06d03790aee26581c480c70af403182c4841f1f541da8511097e083c2738e24855f1f5415742518faa180c672825119f2184c687861b057610dc21986251b5a0c5c6e1863b1bae242c31644dd8faa13724abc7d5057518363ea860c92a71f5412845eb8faa17aa156c7d50559254643f886e91f3260447c8a5a929f0a2c12b4747858a0b041028746929b0fe41fd819483e70fec0f9402d805a00bc0e14361825a0d824a5c05f091606024a4ca630fd2150a402c6f50dd5200646288ae8e7333e4281850d0e71045608a8805100203621b7c36f06e206f2363c6c714a9194664b865119311cb63968a54928f33dc65f85e09287397c731413d8e3604f42ab483d8e4a1744359475388b23a12098cdb51b6e04c43a94831939a203a2d4c5a915ba155a386c70d14bd18be31785bb04391c36418837a8cd3297c41e870c88df135423746678cce19a40dd49419b6a11f46db493b94ba0eb402e8274927322844ad4935926a298249bc3af06e625822e5c12f0b96173c5298a61075a0d5249ac3ad076123e61cd897114a11a7652788f915b21a723eacd1903be345a10fc7d5043e24c4646421f843e3292498cc97193232145588c82875f0ebc52e492f884624b614c8722925316ec3ac892791ba2c7446f4925923e297c34784c906f515fe2bf85850389248e271869a812f01dc03d82c28107025c04182c28657293c0dc86c90655199604580d500ce0b0a218c6570cc6199452b8a6308160a642118430922f294437987f88763298420583b0922b1e3423149138f1622dc4c5896f12c924464708b0d11c9243e3328a54832b06540c88a6c921b20b458b882e921737ac7448dff1cf238544648842921331c42ee8a511942328c39e8c830a09241e1858a5a91f708bc47d49058d5a211e2858e108f73294423587b8881b211c20648ff84560602386c7570e191ee607687b891f70c0417b48f9949e13242b8848e91eb3a1427548f38e320b22304c9d503e1180e304860319d633b46718cd7156a33523f0c9cf11bd1f4e3ca895a8edf29544e781128c7336d46db850f0fa6296a01dc03b14a207442b381bb00921dba318c42714de27544704323864618e216ec3230c610abe15782dc85530aa465247d5843e329a31cc7d50c711c1e3ea8e6885fb0ed47068e2485d30ba425f82fd1b3d1c161748d9a88670ba46cc43b588661f82190ce2906410ebe1d78a6113160ed4529441393fa104c52b43af875e29720efc70514aa1c1c0ef8a4e8e0b29443828a54917f1994379859a916702bc45948ad802a22fa321c0a50c85226e05288ac8cbb1f6c32e47fd87261ff23ddca590e3a14da399c14d0f751b363c487328ce31c542ba85688c931b3452c44f78ce229621ffc661098a14ea11dc23b0c910d661ac8a5a8453298420584f6801b0034114433389360ffa11fc23f06651ef602b889a853f0ce414f46d58fd61b523afc7bd14bd145628a8a5a8b5f197c2d785608413081c52382088cb7081c524875e8bbb17ec2ee44e18cb613823bec77d14ad236e3ca8793037523663ac896f0aa1235e1208a5c91ab298c24083ec868b0d1453048d3890207ea468c75914b50cce19987629193389c19048c7873207ca45fc1710ec522d6238847304a9) (ReplayFast.packedGroup 6 0x206a181ca5b046e1aba16bc2d70605176619085ce885710ac57485d890cb219450e4ab1982a15fc6094215949e222c2338214955b2b341f6413394aa197c37a8132955319ec1bf4aa781f62fac3ddc6f50f752a960fa8504954736b4550cdc313912a7e6f985ee953b0a6418089be95370df41ca426994b608bc4d1830104d1041e60a810718252a6632b880495070c841914a819b162a023bac775147d2a0627489cb1b4217a21afc1ab06bd071e42088348257295c296812b038d0d7e52b81e306bd29fe2f489ca938b1e543c989f6865b0a7c19681b8919f379c4ee47638e0e1902134c2690e2d1d1e15187628ccb297c1888746861721ec185460d949e199452f45ab919e197c2d542e98c1a0ba24a9c95305d1184e306861287fb254c30942e587fa0b9216bc3fd05ad188e4e2862294fb27146f649c9938a37aa154c2a91391087e10f89c892af34444ab49c79946271a520c8f314b1283e53f8a5891af283c52c466790ee229c44688d705ed16fe33385be933f243c2cd4937941e296236fc6df14b122ce53e8a5889f713ec52748ad941e29623c6c99f14b5190e05e88b281430284321459d802222b211dc59d14b102ae45e823a806302ac01846d98db2297a35ec6bd149d10963c685f68207109453040f781ee040a3f2c8f9126d1cce3998a528d9b1f94366429180be0a4207ac8c91481014654187d08083010407a819300a201d226eca8109b92a1e2248a8692e70a644b9426184c209a427f4a73982a304c5398100952f0a6418287088f9b1c6429b450194ae138c28045938f9a164a54ac20d03f5290e0a2814303711f8e3f184dc93bb38546fd8a42934308bc18489a1159226321f1c1c3006e072a185c30b07c62772542ccf50bc91d0e14c8742928f2a144a34a939c2216f66f98dfa8b430da434785a103890a0614c8280855f16f41574215842a293a53ec65714f9163e4b7875911bd15562c78b130aa92a466f48df31bf5269e6f98dfe895f228c257459989b21662361c497134e1262251cceb19da128c361481393f21c2c1b48812951f1894546cdff062e3854544c8c90b9f39bc5308e5f08b2173a543c9630e9a06ea222c4450bbd280e05e8a02950332fc3f14a1b9cde298422c863b1cbe286a4d1c29911f5115624584548ec321ec4d147259cea3a24742842989a610a22e8c8f9116e24da241c4830ec116863b287570b4105de52b89f909c61c942e8877c82eb05dc5408174844308844e349099212271a4e5cdc11395167638c859c950b29d467a425f8612097a51eca53190a1cf4156474386020bd2159ccc91396337c25f874283f338546d488c91b7e0c8c0fc82b28a3b30546098a3d020110a60d384b707fa14741728429044d2a0e29888e494ff195c47949e193be278253ec6f50a6d29ee224851e94f3135c08281c494ef07ac0984a758a1a335a2f3c5e709b929ce002857e94e305e429888de93af33ac67681d513ad1a6634c84a883f3272c0fc86ac83af33ac67683dd03ae07542834a6b99d633b40eb81d5064d00ae01580d68dbf1c6436f45c38322170a32cc7071cf1179e51585e68477196411d49e39b1a296c52e8da10a1e281a297c9e30a5d28ee6388a5114a6321439e8a3a94d336a451f4a678e320b2251cc445147129966878956949b3a041b78e828b3b195c37a859c94971c1c3204a4994b6011c5004869893e2582013c02710d1291e65089c6948b257458f8958900f0a0c4034a4391923844520c8430d5a190251fcdbf139528f60f5857e84e709cc3474a3b8a0a111251ccccb04a128de4b788b712bd28d633782c89467172448f85b90d6e162a518c62b1c2a28be18b88c90b9d21166e18625138a0c5c6f5863b1bfe2112516c445199528ae22285e08f9f36d46db86390f9e29ba514c51d0851289e6cb8da8944b1ab46ca8e111b5237ec511cdbf1396379a510c7a71b151e063c089ca943f1d644854845908a18b250ecd0b055d286e4218e791d12134c3bf47178e2e296a50cc7431395285e3cb871784ba2a1c12d45cf8c76210c38b862c8b87076c0b9423b8b9e22ba02bc057015608ea2d5c5ab0b86158201ec9df0db900c601e8030942b0ad41644a138de62952257c8770f1621ba223c37d05d90456184896f13be111c25784c512c60452508c1bb07ff137c1ff4a0f8e3a13f458084768bdb1d644b789df11bd17ae2f582ad0bda28362878d8a941716cc4b14a09919627b44124a078bd217b23a6c74d1035281623485529407029c1b484d908711d7e420875e9403296c1848254897729544ef84ba84f733ac13d8cec93fb2964331859a89f711ac2b984fa88831d9422046c38d8629ba4fbca590a66139a4f9c49709f527be3ac84a693d7279c53749e9916e1a22319ca510c6611ac24e49e5921e166a4f1c0f7073d04ce26689df02651d0e6d08a5d14b63634287874293c31b9c36e49dd862621ec17849d985fa274e31d884313a51b6626686d893af09ec0de48318fb620c23c0cda114ba365c6d487808a8f22942a349d39cf2398c47ace891cea23d43bf47b1815e02f42dc87b093331d5c4cc470d8cd21c3223cc75108f1269e573856e9347236c4a1c8a310dd1f5624b839e8ea7138c4fc890c8be729847378e750ea512362f984288567269c383894305650a764d18bd50919083e14e89a317aa)))) (q (q (ReplayFast.packedGroup 6 0x1fe15a8aee80e30df44dd403b94aa2b545318a550b7600ec0388a550de600ec26684bb121e277c2dd886b14ae04cc5318423054e01fc1a3839d08ca298436987f3080101c60a6833d06620cfc1a0834314c2295437984cd097601c410589df15e6296c4548a030b61082e4b88410829b295437984cd0976298c21189df0b7625c423083a714c6108c4b88a550de6133425d890f13be16ec4358a5708620e7436c82ff14b60e2456f820b0ffa053410e89550665118653089290802296c3a88adf0f4614ca208c9df0b76237c2db875115ea119429943338ea217d201dca63149e01fc2308a5b00e20c0c52a83ff0076104452b830913be16ec37989710802154c38d85570ea211cc3b5828b0d46108c52a83a703d2280c08984d909960c9c4d08533094a04840cc80d102360ccc2b782ff056a1c740c446a3961216822d8c3030b7625c438d86a28823295437986d6807701c452d830900860c0c1c58a63084629544ef85bb0de60e9c530833112e2154c38d855708e628043b5838f050a00ec52a86f30dad00ee52b840b025a0ec4208822904ce26e446e8751133e00ec2ed82ff01321e5c340819d0319118652a83ff14c6108c4ef85bb0de60e9c3ac897f15e6237446f8a61067a267c36b8a57073a08a414c82ff0b621aa4499843d12c60714230849e8daf1c6432b86ea80ff298c2118a550b761bcc03883a7054e1f5c3ec84ff00fe0c2456c87090b3602c432b865f115a11dc2408a57056a25c456f85530dae11cc3b5826b04ca14a40fd88a880ff1f5c5318423054e13fc45387d90fba1c3c52a89df0b761bcc03883a714b61d644bf8af311be298419e803b133e295c1f586570e56138c1c2890d00fd2b6e11f8ada961325c445b85b6960f10dc312438b87160a1c27a4b0586120df445548a988461b244544b03824206f257fc64f03192bf636482ee956f1bcc2dd85568b6f16dc48f84a8956b078c29446af91761aba2c3cc150b0e304a372c71509dd0cd63728a5a819f033c07843339082136419a83328d471a8c20b444186d211040e248a984822b641bf420b8416053244dc75110d9082e050889b041516c615181e70d92079c2d8837d00b619ec4548566829b295426686f3097622c4299403b8482167455b8ab50d9206e40a6803a882f1a3c4728999082d2bee3d181ba892b1e5c24a825c95f304f4472407f89c61c642e98501024a01fa57aca4f0df627ca579c97f125127a646d89e895e315a40868272921b085c486464d829a06e402d83bc80e301c453187db0c9a198c52a4a11833206f2502c05504f10db61b6836714d914b629682f490631b2417a44118822079400446d78de616ec502809a80e3090403841cf839e1e5a323c6c906120be2200c97113be16ec493407194aa081c038833d13be21b21acc66310610cce17b88a7075101c621180708417085c49a420983e229ba01dc05b0075026e1a38a1080e3081c1d3897114aa16ec4ef88dd11be1bcc0388adf15ba1c6c1b4809b14aa1bcc487859a81372c7453089df040e2304155811f14ae08a427687730996165a038c20712e229542dd89df11be296c0388a550de61f5c103897114aa16ec4ef88df0136296c43b8a5513be25c42dd88df121e12ec26283588137296c43b820711820d64155864680e301c444589550dad01c6527809b040e25c452a85bb13be237446f8b1d0de601c449a8a570e32195c375409b95e229544ef8971040e16ec46f809b03b20a940588709061a0d6204dc207074e25c452a85bb13be237446f8b1d14c205343b488c10556082408f820b14ae1004205822907de0db404d833295e32954379899e829b053c0a64aef825e18540c045418de61502576c21b0baf1cbc52345c18b82175c5828a568e1f09043874aeb8b6e247c4714ae791b621ba3bac31d05e10d661ac849e88fb09946da8774821f1a6c087877280ff296c2718719068e11a414a8ae7021e038410c847d0a2901de03b807f04312ba6211807315af0d0456b4aa39bfe299455145178d1e145a139c919123609ca573c05f00ba1592155c2b705560fb2572ca57081604b40e14ae388160d823e5ca5708161f2a570c6f30a66166a431ccc910c6287256fc39308b9086e2ee8a470436271a14ac719052926ee18f89ba95bb02f406185b7027a23720a6c14d03712b6e364870895b3016c3414829918220a256bc6c906fd2b5633186f30b352ae665f8cc915722952569c6f50b3521ae4358a5495a333d44ab4a7b8f1e29ea565c0fb04762faa551c43315452b1e527846d0ae6167a348c69114ad2b16236859e92ef2c5c4bb4aa79b86188a468c9930a1a29522a8c8d10aa129a626584a6919f04c40f489408e8f37fc3148317119d12b652e8da10a1e29a2172c963095908f611e8746844f0b941134a75954e29623afc90f0cc60faa39ac1e70d9110f64ef843c8bcb0e4c12f42af8bca29d4157425f808e097a21ec4cb0ebd036639a80d908792b0e708832095831bc41cf48ab815a22aa22aca530e3a11524f3c9e70c112afe3828dac8af715ec0e24abd9c260c8253bca77128102160d580848b8b07740f9442b94ae171435b842a8dff210437f4abb8a5a22aa547ca7d0c462a3a544c31715111a5e0dd86970b66237a435c4cd0dea21aa55cc5df128d2ade0d4839c956b06ac1ce46af8ea2) (q (ReplayFast.packedGroup 6 0x12561188494822b045452f406780ce293a42bcb1114a517d638c85f4855f0abc52a4761845e2c12326c64d14a51d263eb876086530ca43a447ed865224a23e8cadd14a10ed61da8a4e8e8b198c3df407780ee2972371c7450dc513c62788a528f77223452947b79176206a3d6cad514b10e2e118838a8ef72b4c52c474d8f762962393c23115bd171618a85c4887b10f452f46758e322a622f2c7d90e9915f63ed8a088aeb0ebc4ca4549867606a43e8442d94c610b41f5453d94c6152458d853c89872c0452c42a185422bb20a6c8a7029912d644b8a588487090c393423d867208f21ffc7dd07fd08961128e06896725443fe421b84362422255c423046e2a7200ec01d00320682210ca590cc61bd42cd4417856a1c640e143b58aea2b020b7c16f14a10e161c284b2858b1bcc52a428f95c22962106cae114b108260f58534826f0ebc4b0411b831200941da408192e2105a03dca5d048a2b7c450403995c22962013c02714aa22b2013c8c114ba020452b842114a629643f4803914b61f6c52f8b1b0fe22954013807b07be079c3318e9112de273c45785b30a92108c097805f14a6051c1d388e511be05fc09b82070236090418284ff15fa09c419f81fa8237293c37a84970ce61af40c484c7032e07142368ac70f5a12aa03dc05b00ba017c3318e910482297c3c78b1d08c6293c2cd8b0109ee1bdc390896f139e25942a48423152e13fc05888a704e2120449a86dd130a1364206856d07aa046c2be88ed0411009e52c8a550cc629740408a570842294c3f787ed0fd200e452d87db16361fc40138a5914aa198c37a859a804f293c03d81bb12c626b433989cf1d22294c0a383bd14c2090452f8305011a0e9c225818f106e152421182fb129a009c25a86dc80f7198c7488147074e22bc03f82c880ef0a3c1068218804f294c7488147111a112c03b82c5004e01ea210ca5114b22b5452a43878376258c35043459cbe23ca04ac0bf164d01e610382bc807300e415a8a591602295201cc3451d222ca452980950fda1fbc03c81bb03a223043f482370fb6020458d87f100720e1c4e78a54870f29544c7854908462ba456f8a5c868b293c52c8a550cc61bd42cd42259c120b54112407b80f60862046c421063a0bda01cc1bb1d22011c52f823714a6051c1c988c10602295c2f28a4912de1e3c4d68965075e223452e832703d2018c045849b058601a401c808d00c6126c0f487b508ce239c306868f0ef60d12046c1f700be023453086cf14a902565288a5915aa2952046ca531d220e9c29483bd070e2b6a03ccb2914a623043f48e910fb62c6c3f887ed013e079c03c87ed013e2c5452a407994b219d42cd8b2b03be297c11b8a4f14b20c041c98147008e1edc00a80110402215c3068095028e02344d98a5509861524327807911a5025616180950c9e1be452a47b7949e0c0419586c9125e1eda595ca5115c22952479ce6311e52ca652a88d6964f125c0e284d90ad923d60a38a5091e72984737845911e919be52c866f11e5020652c8719010124be04489b3049224bc2a44a3594a21c0c3fc4081946a2962033ca5f060a022459280db0582019c0404b2594be0c1404482bc96431b840e2419f837a193c0cf821c963b1e3c2fb4b198726214a257c7d7095d2c5652c86f50a66166a108c21114c114b618f852c9623112c0c4805516052c3e10382c2804b06240128180960311dc58082c8883b10744ae4b0d80fe2c2e5558182873f1bd42cf839f08da131c3474af5860a260a579c12f03012bbe4b8896f14a2011c52d47fd8ffa2422013c063004e0b122a5c663139e152a3b7ca550cc629542dd86f30edd234e46981b895db022404246e3811a1b8a55aca6102e208461088934951f380431583170c7617c4113848d09a62a1e7448e7910862324508c5bd1c2d26e624d89cf07e92546523852512112526424885114dd20ce530840b1065251e1c289f107d5206e3a7881a9287142c6ef49298e922872486c19f030514fe04687450a7d20663318818903f207c52a49078b761f823d1c0610f4522a604580da91330c64214488d831e04840c448098112036a261c6630df214fc261880890f3273c3f4880e90d7295c38c877c906f294c0a383a709e117ce389871f09dd10a67378e651cea17cc74584288273044c09c81c48803100453147c794a60e9c02e8ab4883b2c8c4ad424f883a1f1c127430f949e022c18780ff81fe035215fca5f106e0afa3d1ca5f00d220dc3d147fd8bf6294c6428c8d15d91f2666487c319ca1ce23d1c06900c20afa31bc6370332294a3bdc1df121e166a179c8a711460bca084c88d120d013e5288a4f14b6011c02781088e9303ec2fd8c8d148e332c268894714a9170e2e18a508e573a24387c4d30efd1bae238897f0c0d1b5e72f8a8e8da70c14455453b8cc214ea35dc97112b50366446830501b10abe27c82ae8d47335c3f1417582ea2942186c30d0ef517d632b82c88343325c64c81a114a214945298749142116c638a8a6e8adf298c4f6894889e3064c02a844a841313c410444bb90f22262239c8a7063e1b6a230c21706a902864b180a1037500ee120803a883b1aec3e4824e8823296c4bf85508803102c1e5434388a62542199c347150d0bfe32b8a57083a10243af42758fae250a105c27900f209d20a6c21704e9) (ReplayFast.packedGroup 6 0xf3e4a289550cd60f841f483e7079a243c12283a711962d045278a550f5a294439381470486296c4b185b30a26079c4d883cf040e2c94469827100fe0b225a0c42114a9232e1f083e909fe293c2108a548cd7232c52887930f2a0f9c4878a551682116c52982430cd6295c33b8879168729841098934905320a452b4b4194aa1dec52748cb8f261e541478a549033232c40c4b3f94b2113401d8a5283df24640f740a9861a222c0548a4e8a9727b42a54b3d939e0afa166c74f03750b1e16682c7032919ae52c866b0dbd1db611b84230711123e3b6848e89fb243c27e4b3b921e1d3452a4b398542120259bca5112fe11a42a94b35882627b42164969930a25a44b240c381861b1a10eca5112e20872599cb0b0301283652c86f514a91cae1988b048783368452e86170c36283421943458f02379a161c8430e550726737863b068901a6031806107820722030c06900c20b0a243ca570816121a46cc8d914b524ee52e831f127523b60af88ec8a4b294c641852515712cc63e48a64965f0c343844acf87e22b3c1e54b2d8cee0e52352c5330d49145e28b8a52808b01145284b2b931625922d3c7670b4d0826104822480fb294c5308229076201f401246bd8d7a381a594c30515f9185e30b8da11b592c8e65f87c8888f0c7c05684468a0b03ec28245c7825a171a398c41b083e29b2223c7310486111a0e0c41303812046529812d10212116219861b1b5a10dc42247558eaa24744ba486399ae32fc68088628d8b295446b82210d8a296451d80fb17d61bd44cf48918fae224255ccc8d148d08e611c8a2986122bf245dcd0114c91b1655c8d01143917fe75e83e71d750a6e3988af4809f29440278143028a0a6a2d2c8bb0bfd10fe52c871d087d0bb617688a70ea5168e53085a31646169235fca590e3214da09fc5b9027e1b1435f87c111c9270e6718cf8936f127c35d44b3848a1e3210dc0fb0bf6086c2598c6f05720464080403792de00da4d9c4810e4d0ece12083b29293120403d48e7899a14e23f4c41314f11e1624b825c8edf25c44b045698ad215b427284168a8709141188a448a2f04840c78a8a84a722e452a876f139e145a08dc9ad0db900de57788f904a6296a012ca57025a00943e58ae5006e046a022c045032605ca25bc5431366270a0d3cda10e0a36b430b8785086e27246ff862b062e18ec70a88c9108639e474484d3034e0b5c51484b71d0a39d473186ad1c221fa46fd482391c2208c47388f902dd097637a825c8597381c70482cb136e252249dca5d042624ea0e0c12f038214022e3c5c714a511c62388a5082f7138c451817a963702fc05a86dc9623262c4f4413594ae1c6427181348b8f0eb40c0425384a62c0222aca530b8e1152582ca63081610b254dca9b14c52a1e1008716852f296c1178301052e080433f88fb04ca1c5a0ffc1ff152928de31086190d1e040a502c1bb08a62a1a2ccc755038909fe52e8327075a281413f44c9899216621d9c245045e28da158c40907660ac2557ca6f113e2c9a1dcc3b905211a6e1418aae8af7266447386ef084e1c5434d857b0ad52c0647c8aef04a91b5e52e850f1b86387475e84ad0dad2bde4ac82bd075e06024bac8e715ee238a36bcdf30dad1fa66ca89748c0f16ec303403594a62a2c327803500ca07322b7c78b12de107219bc481067a298c2b787e9066d2bce65f82ae8f4707341e187a293eb081438b454793ea1c844c4854695db22bc20a8af28a7b14f45314ae194de275436748ff875e23fa4bac4ad1bcd1af64a48e088a0f264453944f59322141c1ee42bd9316256212ec4c70d7909664ba82bc809b09741898a5b04b2013427a859e88e311c42a945998ae221042cc4441817e02d406189f908812b7e23388d8946f28dc52d4add8f2a07da56dc97f11b90e8619883a095ab232435688c786461d8a228c45114b10c560ee83fb062a1714463839114b625bc3c5895a95a716ec2a94337866e2982563ccbf14aa337c2ef8cd715832b2c51d400384f6000a395ce790c7a1caa557c20504b50d1673c8344955b379c53b8a3e953f296437a85330b35172e10b85ca882311a420840038a1a0f7452b8003132206f2466c8b710d91a8604e84530d41179646685e4857b1e2c20e40c1818202ec15e4a8b94a60624545818a953b10743c987950419150652c87190cae1502509ca59121e284c2cd4775845e1dd254cc8cb13162582544c90f0cc60e5229ec8c10a79048e29a80030449046e08d812303790e861c983a093e3104c4f8842c950f216c3db43a184620e8229ec9cf0a7922a618288a88f7b092c3de490792fe241a524c34106f9282652d8393008e14224ffce6f11e239c22a8ca5b10ee15424fdc299084626e24e6c5bb12e205fa4d9c49b139a0fdc14c8a5e84ff09fc0de499580761c9c528498f9cbe38043158a11151118b66f38e010c560c5c31d8a870c59254601a866c925f1ab4494ca9f1c2523ce15a84c2857f298c55683f0819313bc4a482be818b031406482bc91db078c02e818c9153293c07988a90379130626086bc8f23294c1d187908f33013452d4247835206ac1234769828e1da214ec799053a2942209c41313f62982450c0bf017a2ac244bc6f709750aa61548c97043e1fd46388c6f155e3262446ca61082627fa146ca4f00920a3206cc30901b1))) (q (q (ReplayFast.packedGroup 6 0x1e145274a759b2e13a22a6c0e70a99292e11b83091439110e22183ba947729841ab8acd06b528762118afc8d371a6c52d49ef9146248e38c892293db00ec1218a5093a3126c59e40238042008c52e822f063e09fa4e3c3930ed925064a08a5b0a1e2972098c13114b925f6498862285df1aac177452581f614946384957915624c66d08da88ba716ec4ed897d124d17062e9807f0b8111c6528897f08e11e6625f8a188b070914117858288eb11d43cc40fb81f6291c4e389310a091d8e72f8dff0c560c5c7388dfb14222a3c4648e811d061cfc3b1837112ad20965998a5283cb08bc52e4097997e295425f88250a1a335c51540838106025c1ab418194a6060422581e5058e193a4e5c02915c9272624d89cf07e1261e211876e92ef247c34783690996165a4b5c40508121e5a4abc6ad0246384244ecbff0af21732439ca470e5e23d2437c89d10e621ba4aac9930bc328ac39785e092a70ebc1d38960838f13640e349059bd224122cbca5f13be165a208c41114b5121e0d4848691ff29444bf88fe92532adc5284909966e0832427c6b70f85212e72f8ddf1542281c31383bb062e380450886ad1192292a0f8c1f1109e212c0e248ff88d21ce2017c26704ad00ae017802a91eb07d452389c712622a92468cc7115491b6636c8a5e9197294448b886d08d2127a36cc75913be25dc36c48118e562faa300c601102120662ef86b70c061f0c40c411b8f1e046a459c8bd15d90ae63f182b8915737144e4485d9b8a29f2311cdc50c451c166e18a7c8c2f1c1430b48478e0a36ba219c4330c2d20e62198dae905333dc4ab482599ee2872154c2a91999204e1548cce80170aa4005421f843e333235bc21f199d177e10f800a853b0a742ef45e1853a17822eec29d199503ee07d85dc8bf703ec2fd41f583ea17721cfc39f149d125624a8a5a822b0c1408a40a990be02a203ec07d14ad00960128a5286530ca457942c58d6e204a00ac0150589201632f8804900f2cb453146498c922962157c329055d08ae4c5822a8a271e2c289443b8876297a062c22f01891ff64b78b008fbb262c47f425d84ba293a3edc80714b51a864ed8838813f027c35045cb8b962962237c7dd08dd123e2478a4e8fb32b3c53145e58f1217921c5c38b14b51abe3ec86ae818702bc06147439146216c437434386862fac07d87430ffa242438e86f308ed1d0e1a18beb01f617ec10f8ccf1a021d0c4a98a65197e1f223dbc6610cbe258a2b1c787084b1f9c3db43438fb6298c2268d8d0686340411d8425055224dc64244258e8620921a1c8290dea24dc3fe81f517fe0d0c22884770cbe157c2b1842510b5158e4d08a5c868724dc3fe81f517fe114433086f508ee197c2b1834313422972414c93704412026327844a8e7329443798ad28d47340464282a914ae33543518acb12a61ff439c47db8f5a20a441e47698442321415488090ed21f6c51d483d990a0aa411087431a02254c532880915821da2414c7ad14b2198c6808c710fea087c0058cbf199a180c4a98a650f9229d448448118c062042412c9531012299240fcab109a12066532895290232cc44a947398e722992404cccf0f851f8e0fa85fa8fb703ec33a8bea8ed3333c66585028ca30cc43b4444d9a020ff43ed821f05521fd42fd8c8518e203ec5f5844c89eb295c66a850d1385007613d801d0ca213d23f0c4e313f220f23edc00b0c0632fc66647438016333c3014739999e338c39c473794b21cae38c88b28d47335452b800b0c0a180c2868cc1199919ae01d88f48bd3077c2cd418b8286049c0c544f994aa133440f43e589f20f922c4cc150b12304a2e5c6f313f916a62d48a50845708ac1d78a5303062aac47f45bf94a60ad40978b0c8b4b08bc3a1459392c61cda2c1c73714b50f9646886a285df0f6c1f282ee8aab16ac0dd4513848a2bd452e45078aaa296a27ec96b0a35135e4b787e0897323bc47444438bfa211a00bca53075a04b400b81e300ba2c2a21dc9df13dd0fa63ec844287cf081c3ac830287c30124023855287af277c2d243cf8e56298a1e6c9930fc61cb428343bb9bbe17f449442c5949e1b24404423994ae195c38c84d684470ce42e741fb939636842f440c5861222aa00bca5300ba0eb440840118cd600443f78a59121e091452a84cf0972294c5278017139e20a200bc3e907c21fbc1f381a914aa0ffc52f8b29168627b440c40118cd60f841f483d707ce243c12283cf14b2004400b8a5f018a29641f083e9121e2d04527830915fa299c0d48a56818b296c3c4878f12c6088c0f3851f0b36232c5a088a7149e1f6c57e830d018a284c33b8a5514a2274441286ed0dee090c52985bf10ba261c21d83d90b06164a062ca570e321d2c2e583ba802f004452c866b07c20fa44878245002e0f841f4824512c6079c5948b41149d005e52d8281005e0b2438c8b4114ae293c0d4823880230f3c12284fd118219ac00889631626295452c80110a3e0ebc1f083e907ce0f3448785130b3a298454c857d11a6293c2cd82c509fe1c8c1828a670592295c15a8a53152a07ec0608063018a09c4132864f002e060a162c2c514a1234e52c86f50b35144e10389b0802f01d45814011802e00441f083e7052e29443d68a5489fb29641f3890f14be299c27e8a5714aa294c2be8b42879f0f3c529890f099d) (ReplayFast.packedGroup 6 0x29842a2859e829b2bb4680855f0fc6187c6428c8d10e6195c4278a6510320f046ef843714be067c52e83a71b4201fc53086631d7a335c52b86610cbe0ad437a805f1be6397c22c84710e7a051c1a988370b7e149c0cb82250dd618946388aa5145a337c04b8abf0f0637fc70a82dd029a362c6ca8da902aa3874464884303921ab47088dfb1bce28fc6db88cf01de02f42dc891f0dba19f42c5415590fe114c2a2874301a214e434284c70235053637a807f15da195c52b866314c6067c330865f08e20a641208423056a017c30f83a70a52298445b872712c625bc19f8965036e15140a6839f149625d43d98192829b21fc34a80d1090a14e434284c70db905060d989ea80ff36345768d010abe1f8c30f8c85191a21cc32b884f14ca36844bc8a5b14ba143c52b819f028200ec528873d18e22a9466b8a2d19be025c50c87050cc6298c1c9805f074e19ac03f89df099a298422c881908662a9c15a852904623af4330865f1be6142c6ff86251c2a1db419f814d053215142ae85590e92292c3fb414d9bba397c6f382dd1bf63844190884303921ab470e887b11b61f5c2ca8a95124a2244410814d0b45050652d8a5d0a1e36345768d010abe1f8c30f8c85191a21cc32b884f14ca36844bc8ddf154220642198aa71be637fc3158a5f14c2116415a805f033e295c1d385290462198c75e8a6319ae243c21182990602397c0a0873d028e0e4c1a9883711ce145c3ed864f044a0cfc3d28e1505ba059c6388aa5145a337c04b8a191bce37ec70883211086072417e85ef13c613745f486830d92021c240414194b60c04576866314c6067c21188b70c3e2974118890f0dea29443dc88b10ff216ec4b88533052211d410e84910d360504192855d0ab213f4103815504aa0eac1ba8b3482cf064452d83930602298c14c84230462058c0b381f314da25ac14287d90012253227ec653123225d2159ccdf0039067e02f82b50c3e2bb448786630cbe195c52b82b314c61f2c205812d07c6067c52f84cd0dea29741d68ac5030629443dc88b112e214cc1a385b50ea20da42cb419f8dea297456283c914b60c0409683ad158a08bc0c18a510ff201b44b885bb08ea1a6c0cf42b395da0acc530865f0cc2258c4b7841c8567298445b8aed1a02157c30f8c8509fa198432f82b318e22a942608a190b26142c3a48e1d14ba296c28787e3190a32344398657109e299440c83c11b4236344bc8aa70e0a189c53084591cde3a443318ebd1cbe0c5c31d870f1d1239e442188c91c2a37cc6ff459394c211646d08aed1a02157c3f1861f190a32344398657109e29946c6897914ba296c287870510320f04553822f0e7a39bc74886631d7a298c66b8a570cc2197c48782b500be297c6ef82990602379c700862b0b2615e472f8a8f058638744f188db09ba10744ac8be911f20ebc02382430ffa20944298201024206e43648087064d164e7378a611d22050c0938e5f15ee2a3c46d8e1c8567298457682b30d7625c42dd80e107ae14ca159ca5d14b6143c680855f0fc6187c6428c8d10e6195c4278a6510320f046d08d8d12f22a9c7378a611d22198c75e8cd70cc2197c6ef8aa10d76116407088db0a6638740a98e5f119a2a3c33e8de719da32fc15944fd94c222dc5288aed0cc2197c2c98a5114c22bb432f86f509fa297c3dc88b10d7625c42dd89df0a660d1c0a9897711d12c0e3808a1889fb296c5288a6115da13f452e85830c3e1bd418087b911621fe435d8971052214cc23a81531252124434d8141064a194e0cc85bb15d625d4329868f03d2067a0ccc1eb0332194a580c0d1068d239e120845c873f246448d8299067e0d04594839f0e2a1ca245eca3f10b907c64ea81f08b3f25bc2f283ff0eb2277c47380d10d2d0b364ba849b00f109763648a96832722dc4b787550dea22f42cf825d03260e7c06881c512ea16ac1664af390fe1e2c3a14ad392de127c4ad467f863e169211ac2350cfd200e56986ac8fef1fdc2958803075120a666b8cdf155620a2576c6f50b352b4e1128e108aeb06bc2ba4acf860208bc55d4acd957e1e0a00ec4bf003a025a380ccd70e02295a475cd9512ad127607680e70939110e51684428fef1fdc295411191d6044223fc0eb08fd156e07680e70ab5157e2af8bfe9597273c0d24a87950e06e2563c3ff06652b1609683ad10490f2652885bb07912b0642181c892af211c4ab4ab7954218b2380ccbf0e022a62473c88b11cd2ab666b8cdf14ae2b44414801d155732fc5154a99812e007425f462d9bbe18b2238ca510b7611c254ac0eb01ce239a4a4c42312911bae2dd86ea917b03ac56248af8e320f8a23fc0e706c50ee61dc847e881f22f44574353828e103a1a8c35106a62092541c22f14b929b658c8a5a8c8b139c38e8beb0c8a31c407d41f58fc607d46468c71190a1c74322498d99da19e452a49819be6142c6fd8e151c222a0a4a8c5351c2922ae70a8a1105aa2ab23c1caa10f0622aa221ccdf012d100e203840314d90b0e2fe84431c2e0c8416e82c2918f385c70882fd0642231a260cd0114a6294439e8221145a2b1c04b406580ca25420c9c6f5098101d60c9805500e920e66ca883891cf1bd44734973863e02b44b9898d13020c3423d46958376216c3b3869489f3295433184f894fb2964331874c801f003c33b81168f0b)) (q (ReplayFast.packedGroup 6 0x397c5ff8e1d0e7a377c6d08e9108b239bc5f585fb00be32146468a4702c60ebc130895f05ca36d433085370d7e151466b884f10323054532861b0b9a11c421b844319be164c05e8aeb144214e20b1cc850eaa0f7472f8a4f14be0c1414c845909e2112c104818f02d2058c0f9819709fa2bac24d89c9040e102441380630405065e5f585fb0e7a323452386b71bbe297c2ef8a4f038a2ac446781e90b9a11c412881bd1b1608bc193819684070b1c0de4197840a097a09cca6112de22dc3aa8bff1c3a1cf46ef8e9117d604e42fd85df01f61adc3018df31cbe1cf46d08a5d14c20ebc3108197190a13c42828209145a140c53282e9078210dc31283170b9e232470a8dff035a28cc2218acc8273257c09c8c850a4104e62fd85df01f61adc3018df314c21d5472f8ddf1b42297422c8e6f0a0a28b42818a6505d20f0421b81ad017a16e448f88e302061e9c2e48d8b027106b62fd80fb0d6e1414516850314ca207c2c9410b9d7a29843aa8ddf137213f465f84450b25016645b896f00b1012e004811514c215ba004c11514c2293c004804b01522972025c115149e0024085824b00962972054c0e701de1d644ef80a913da06b419f834114921b245258b2f0a0d06b64ca896f124e05fc2f285b3040502a63ac88770359012e53089ed048202a412089ed14c2017c54b8299060a0bec058808d009502a6054875913be0cf419f83411492190c4858a1d06d21a3c08484cb087502a6120875913be25bc49386a7116e1b742a3853106d2132c21e84d9022e25cc25387df1112220c054857a8497002443b875913be04543eb86ff007a2982105cc8504a2141451641ad81de039c4b7878b0f89042e0048a5d0cd60e9c52b86570eb2277c08a8a61149e017c4fc810b041603bc07381ad13da0904125833d067e0d04524890b0d920bb447b850084971d644ca896f02fe02ac2f2820381c2026a0d6c75913be21dc27081ad067a14a44b78202841700f453042038d2e03843e241ad807629444ca807b12de154209cc4430a71042e52b865709b61ae42e040678cae02ac565405994ae08e432b87190b6900261018a57149e297c14c8a5d04820c1408a8a6100be0d6408a8a610366293c52f829914ba080c52b8241074e017c45b891300b2074447f8315028e20dc22584c3031e082c15a833f068212044a586c9001a019c0df877107f200243c24059822a29843c5842514be29742a38913116e06cc451820314ae0e9c02f853300b2112c18780a303b21b540858743035a21f409c8a4f04960cdc105413994a204e4344869313aa26142d84359952e0bec04680b10166012e2408241074e0a6445b88ad0096051c22e83590895012e52886f30b761eb446a804b12110d661c8815f129a065408b840509e50c3e29981bb0ce622ca105ca5d04820e9c14c8389085a0fb40b0816508122534187831b0416193a101c719098507b637687110d6a16b20bdcde70ec504d63798606824b195c38c81350a021bf40e2812510b605ea0bfc0ef0a9904e652886f312fe16ec2ad891102fe04e208ac49d06ce1d644ef85f512de293c2c78a1f10da1bbc29885b314a204541b3875913be12744368a510bea07b419c833b14ba293c257825c83db07b452e411584060cec3558a5d04860df425783ff0e122cbc4b181148407295c09684ed087a1a7c52e8a57025a102c1218a9b14ae0d6410189350ee6085c36683d8893b17d452b840b067a23041f5865d06ce13b421e88c5118622dc3ac8a4f093a297415182a51486277c52b812d0816090c101837d0b1a23843b983d9890a026a1b3c5f514ae102c52f865d053227441b385f5149e297452b840b14be19744b781ed06620ce419d825d0f16256a1b3ca510de616ec4368b370e9e14cc3bc41ed8532295c205875f00be22b43398ac480a3295c0968a4303720144375892b06ce1a0434681ed0dda1bdc1ec465d867a230421641f99b2a186c21b89790f0618946ff81f8898b230432e449d8eb2277c4b78a510de612743e888cb06d213142cb43719bf639c42f782c3118e3a04741873f06e2048a19ac9df0eb21bbc43b87d7066a1bfc0d141158612045458088d88f0f138c1ca894710d51e1618d81948ef3294437985bb02261a0a369c2410da51db64a681868cf7051c4e3424b849619ea399c05f075e188441243bf872e0efa375c3e315fd07960f28afc8d0729444b885bb139a2be2124c481049219ea33eca6311720f7c2a5465380be04bc30c81868c1f111404b45b58d9e1d543f489c88b47362c29c40f1812203c22cfc1fb1bcd0a6e150829a820b295c4fc81048b2b10dc2c9ce5f1be60f7429a84bf0c4a162e55f87831519157605f87848a73368452e8ddf1b2a23ac6d48dff115618ac51745298f0e1f9c40d4527824e23b42c6419780be183c0cb844a89fb02bc05e86ce892304cc04d444399ae110a238c5dd0e5e28b21f8c48b0c910ef63f1884f02aa1cf45288c6f0bba2ab21d5c84f10322994422439f921e14da1a9c94d032a10141f842918dea01fc23b41c99556264a040c8b7010106de52d82090a6a1e3414485b911f21de438b405780ae2ce20d9c66310f1064e0aa850d15a1059e307855682ab28b4414407f80be0ad430f8aed121e195c3318a57033e01fc39983bd029e0536531833108462a6a03fc14d00fe) (ReplayFast.packedGroup 6 0x12242a38a651d2232144bc87ed154228646f3892314ae0474737898f034e3af47038e090cc60694428884909ee1f0202bc04b03663af46ef80c5014e02bc4a080091b1a36845f585fb01ce03b409a8c7101f61adc64c8261145a140c527828114a229746808a6512f22a8452d83430c3610dc52f8e5f01d6305422c805f0912321402b8e9103e62b1415a84c283e739bc1018da1014e02bc4a08d8d17fe27bc3f68cd7143213746f38a071c0218ac1614057990a377c6c68da117d617ec63880fb0d6e28b42818a4f14a229746808a6512f22a8452d83430c3610dc52f8e5f062207cc393825900ae0b5413d85f517fe189c66b844309ba28645038de7197e0eec7008a11060e0c8416e82fd15810a0600480c5149e297c52e8a5714b6080c4f7426197d614142448c84826b25c409a423597d614145278a2b0799031600480c514a21bcc2dd823482fb2fac552817d05cd08d6528897102ce154c092c0d107720a32062ca4f018a04940048a5b0096297c08e81b79cde340470e88b7149e296c39e845914be0c446ef83431b1a2fac52e8da10a1e268454b822f04862ffc0588df31cbe26cc7488235116e14d448f81b6846b063c52382350f5a22b4638866f190a1da42828260846b397c6ef8a4f14b60d0c30d84370c4a0c5c7378d011b1a2fac2fd8ebd0b9e0eac464823517d617ec32b86bf0de631c407d86b7197e1f22130ca650886069a11acaa31c29063e5f585fb191a0ae40becc85114228da08ec299116e0c4402f8051022a04b45828a89115a04743398a8301c20d441408acb046a1cd2092c04b04721a3c52b87190cae031445b8a4f0012296c0238a5f13f2138c53c86910eca29744d188a700b220bc0ef868b02fa208a062c8ad190a012c0c7825f18e23a4439e8d0103663af40928009018a195c36f40c59be6377c52d8a5d0a1e36346d08beb0bf63234523884f14ca25e45508dff149e297c66b8505088628646f38dfb04c20a640628bfe84c328445278a5b0686368452e850f0c3610dc3158e6f116e11641888beb1cbe0b0c16e89e30b9e08bc26e83211142384434781b684bf25c454e418f949e092c456804b024a002452f805f031e297212cc14707060de45048808831f296c1c98147116e011c18883a70462112c40b818f0a32081c0f4868f12ea24fc08185bf0985092e2fa8a5684070a640624125824a012c0d9812d00be22b452f8b050696209415a84c2824b17d452b404b8096039c092891683e70cc439341258096122402f8a6114ba049456282b5098504a650383ba8097012c52e411d8ce61ccc4ac411586720cec0f2405187460cc433d404b94c2297c0048a5b053e0eb4527831100a2298402f804b12e229442fa8a57115a2b1415a84c280a3268c4d08a97045e0a6451488a706360c7435580b1016604a402888f912e22bbc12b8a5104ca0a1c0a185c506aa170c201405194c204a41d6805f00a203442458739104a0ad4261405194c204a40f3829913a20eb402f8115081620cc1fb8b0504222a2432e809907f60f7c0288a61075a11843a54051896e01443bc41158252079c02f8a570cae1c6427186bf13e21bcc08e850114a20f7c30c81430eda0afa025c00914b6297c530804b022a1f4c32e840b0bea295a08ac00914b6297c530804b00be298452f829913a2045409281f314c222b456282b5098507ce52886f30b7626d443689cd0aa61e4c32d8483051904962fa8a56822b1974209840b024a295a025c3310e4e294408f8a570f5a0f3a004c04b022a29840048138835b229c3bb413993be22dc4b7858f0b662b1c070895a80970454004804b0272058a0d2c9cf0cc622dc0d285b30ac204bc33989531049058e05380af1282298452e8a4f14be2a5c6808beb0bf603b44b780e7026a31c407d86b701d630540568bff05ce11c42818a651b4232642448c850fda2afc2ef860305d20f0455384851cde397c748845902c63af46f98ddf014e02bc4a08da117fe1fb455f8aa11c3a297c52e862d0a721e046c584dd1346335c453892282c722dc4b781ac8273002408a8a610add012e52f811514c2002452e88b712de3a4422c8beb149e04e408a8a610012012c070896f083904e65288c6f0de616ec12c80fb02ce387454b8917190a02b468085050b962ffc75e80591bbe17ec40c884f14ca0f0421b8cd714c21d5472f8da114ba39bc6f98139017a192c57584430f6a168a09ccab10b26042e2388cde80b3195c3e6404b822a298400488b712de06b408a8a61001222dc0258c850a41012e527804b14be0454530800914ba2a5c0588ebd17d63a446ef873d1c3a34040568bff12de22dc3aa81630272290c000829900b2042c638828e835b198c4e78acb0146065e2d9856110d205a6477891082172fac2fd85df191a291c35b86031d7a29843aa8e5f149e02b45ff8a5d1a02297c18282991bbe368422c8e6f0a0a28b42818a6505d20f0421b810b035a01cc05e84fd093632fc0608063088a304c53b809707ca2afc3c08ab682c7368452e8a610bf6105405585ab190a335c5588c8d0b9a291c51683bd1032337c1e0859482730454530800914be012c52e8a4f05322a5c05680591a0225bc09c8c7102c6187c21787890c91058e00481150096297c14c8a4f14c2297454b80ad1a02016409c8c710de637cc4b788b70eaa))))) (q (q (q (ReplayFast.packedGroup 6 0x34045f585fb197e087c487845b04421f245328847149e296c1a1843312fa32146388a5d035206ac119850f008e3a4422c873d00be368450c870510f2142c75e86270dbe19cc1648cd7158a157c2a282351cde30544f18de91c02385412183090cee397c16e82c30b9e3774190869b0402384402189d705b5047630f82c8821f21f43504105921e1b1407386f30d7d03be26a84bd0a75012e0048a4f14c2297412180ef0356012a077c009121e295c38c82c881db1adc59188ba81d7277c39f87a106d229a2073cd0117d617ec6468a47149e218c22180ab93221cb453985cc80af0e642e2404b82e22d0c33b4031828a00c2009c6f712da12ea004c00900ae004c527800914b6012c08e812517fe38741a18d8d17d61cf452e8da10a1e090c117861b1be6142c2be80ab19ae340407580af016a03b40738489156204d46428c71044214143f684dd077a365450c84e913c625e44be885d134e2a446f486251c2a38444c088c90d5a1c1c0828e9101de2652082cebd0c8103ae527811d01563404025801314ba002452d857d1d7a142c6f983431b42143c30d873d116e11640928bff1c3a277c6c68beb0bf603ac082833b0682397c737818f1d2221cc42783ab14ca37744bc89a30dae229c6ca844302fa31c45848081119a0da426c87fb075104160758a4f023a02ac52b8d010096004c52e800914b608bc2be850b06863684287861b04861cf445b812517fe0c244ef8d8d17d617ec0d381a5031e000419f807310e63a443fe8717109e26641418a650a3a25e436b8d95088617341738c8518e2187c1f8405794a21bcc2dd89710e36015a077cae9060503ae527811d0156295c6808cd70096004c52e800914b608bc2be8ebd0a1637cc1a18da10a1e186c45b812517fe0c2470e89df1b1a2fac2fd805f132a3a440758143024e1a7c72f8cbf0a62087c1a683dd138629944bc8aa70c4a0c5c0778ddd05320bec21682ab04d20fb42028409033625341fd8681031903be6c68da117d617ec10f89c314ca25e472f8a5b14ba143c5278047154237fc70a88c91086173c32086ad1c2237ec6f38a19097e337c66480fb043631c40b6850881d7293c52b8d011d7a296c6f982430a1e116470e8d8d17d617ec0d381a51cde063c14b88731bba397c1d540ab8026151c02580ab13f2041407580ef01da12140f6810e820b293c08e80090096004c52e8a5b045e041468087190cae14342be8ebd0a1637cc121850f1b42011c39e88b708b204945ff83091c3a36345f585fb0bbe07040f2814306760d040358e5f1cde063c74888730d6e05e42fd86b713f2138c286850b1be6177c14c82a71bba110416282510fc21acc5168c850b922ac42e6417985ee016418e831b03be1bcc0b7817918e20e641a9817d1bba28e20f2c9f909c61c640558657116e0c244ef837d034a0bdc000833f00e6229c04d87fd0ea603844cc895f0e16240c35941c1949e0024025801314ba04144fc84e30e32195c45b89df0382049c34f8531069a1c2c35985d50b920aea0e0ca5d0012296c02589951d22293c08e8013020a3404055850d0afa3af42858df30486143c6d0873d116e11640928bff1c3a36345f585fb0bbe069c0d28e6f031e000414b805910e6026c6ee86f30d6e397c2458c71041504164fc84e30e3202ac32b854714b608bc02388b7061208e434886b5020a03bc0768485021f059c04d83e909de1bdc02c4105820a277c52d8a790b421d5c1cd894e802700240f28e7114c2293c0048a5b009604740928bff1c3a0d0c6c68beb0bf601447488a5d1b42143c12183ad1be6142c0878a5719ae340472f8013149e298408e805f0012296c52e822f021e295c096840b075a090c184866305de2d0c10881a502861bac15a82c880273af40d3801302860cec55a8cbf160a08a410d821f0f9233246ee8a6519be0eac0e081f883cb294437985bb12e21c6c02b41c19d0612fc4998002834f0c241be811515350696184837d03c9043e025805f023a29840048a5b14ba08bc2858df3149e090c2878da100a23a4439e812517fe38744ef83431b1a2fac2fd850d0cae1c642628ebd021e004c0a1833b023232fc10f81a5075a0a6417d842d057e1e1c203894d0ca506966ee81a718e203ec66481a5156a1f240808d01053a299425f81f8834b2fac07d8cc90bf6087c66a84f5034a11145158ad103dd043e5308a5d045e138c38c8657075a090c023830906fa2aa417b8afd00b21aac453859d0426077c37983eb040e08640e0834f049a0d6c08788e102dd07be54281f8834f1bcc02c41a597d6293c55282e7190a10ac53941259342297208ec11d01de03b4092816700961f5c2a384c30e2a156421c883b107e13bc3e0889682cf26144b381ee824b0474076848901ce297409a8a5100be29842fa8a57158a0ad4261411d8012015c025811d09861c542ac8547116e228c3eb83ff13be0ea4501883b107e0da434787c10b7216ac47487ff15cd0476530805f14ba0eb42fa8a57025a22b441282b50985031652d82591329015e52886f30b7625c40b38125122d012e5f585fb018a039c076813518e203ec35b8c9904c228b42818a5100ae38740758c15014e02bc4a0804b08b2377c52f8a4f0012296c1a18d8d00be29746d089a113462a5c121861b17fe229c68080b11be6397c4d98437090a) (q (ReplayFast.packedGroup 6 0x1314293814c81530a44054426984822972124c25914b6092452e426184b2294401d8a5c84b3297c03b825185321b4c52e424d94ae195c533424b9082132c21e843b0fbe2cba124c9ed132a0d043b0423f8de6166a109c9ed0482265419f8ad680130a4400441e5856a130a0efc8a30e660a541f189a9039503866db80e10f3a1e6c0f241cf866222dc1d38213047e2b8c10381ce8203077c1b28100830f377c6d087811bce3804508862b15aa0eec503801b046637cc6fd4185830e061409782b50ef907f602e8a5703c629840fe8a57025a0d7a0fecab514ae29840c5812d08160eb40a181a90dd5035e5288971125218443058961148a230c3ca86a48057295c530840b158a016c0c5802d0056272c06b418b94c205c45a181b88063296c02383110d360a8400b8a61116e00c402e81e30c9e062c12481b9006e010c0fe8961024208aa124c2a10b2100f66ef8ebd17d617ec6428c8d007a1adc3e18a5719ae3a446c68a5b089a294463789710a0a107465f8cc919be2ab4219843714ba36842878979154237cc3b18de71432340454c402594ae171c012805b0ced091e52b8a5b06220a7c34d8677004908f616688e4847338446f98dfa84670eec7088a0701c20822111ce1d1d7a0ad438e8c850a2e20dc26e82250f02189c6f38e0114220b7431d88c9108639e4744877f09d63a1473a8e630d5a38446f98dfa8053295c205812d0cee2b9403e802502e200a4041421b94b60c044fa40c3990a28f426e8ceb19da030c50386cb128102d602a8ac5056a130a057c40b025a02bc05a8573093215a415a871d0cee086602d8ac484170ffc09c874883ff379c6f9876283e72bcc37a8b1d033e11da0f7c8b70ef107b638d885883cb1a3c4ba41078fea177c302861301f6368452e8505145a337c56883c112f210dc31283170c761c3c7448e791086232470a8dff15421e0c1498a85020e178a0c8ca510322076c53841df82020dac08341cf924225d20e0c3910b8906de4f08a5a836b195c38c8654834f1914110419b91ea17742738bea832b17ec646803d0b9a11c4159418f93be2664347869883031d5c253417f8f260a3a0bec1cf064d05e62cd87b7083905b6330896282cb161c60a8c13114216242c28ae081a702f42ae40758b722ac2022ca5b064e294402388b7037a193c03a8857008a0ebc2e880d30a86095a0b1c8c308ad008617385e0803f24c442e40198042007c00c8a4f015a22a2020c2890081058619d8118828b23e42f4804e8273197c3bd41359cde0b0a098c4f1075e1f944ac851f0965011627887e5008901d61938075037904961038716823b365c256411581c2281a082ca4f0612080419540ed94be112c0c08664818733b40618cea81c3029c05789408037006400d81308183297c18280c081a3298c45c854a81831b8c58789068153002403bca630cc614f2025c2c70cc900f62eb80fa8013002401e8a51142500f60048a4f00be012c52e824b035606a40608147048e0e9c01e8a5d01820e9c1258009048e051c0d481ab009622dc4878a4f00be090c1be82490cee26cc4a489b911ce296c47c811d089605940b0833514be0c140ff864f03d21834367820702fd00f6121837d049219dc4d984ff1372239c18d831d11f20e440768a5b00020e9c0a3805f07ce02a41ff81450d2e00f422580e101a207a428a80770c9d03b652f830503fe039c22588ac81cf297c0ca894d0c9e022c16882c081832fac2fd85df0012092c65f821f0c0634040d481ab1566297402588b708b21cf45278e9101ce045470e844704860df45ff8df30cee0494082813500121cf412581ab149e06a452e8115088e2ffc0928a5f152e04146ef824306fa19dc6f98e1d0096039c6d0896f1d2222dc5f585fb0686143c14f82010c36397c0b180c1002226aa060c437031e030475e8a470c4a03b42c541359b160ff409a8011135504d675e813502c604e40c78a4701d904e67378e5f1bbe0f0447584371bfe18ac18b85cf0a72232405e8950826b22dc1d68171047a084c1b089b9040e24844854105921e1b1408286f3087e3212060c047041214d4144807509fa126c06041258096039c09c411581ce15bc02540e79d222fac2fd8009049632fc10f8d01035206ac52e804b08b21cf45278a5b1b1a0d0c023850f0466039c52e80090496296c52783431b1a3a445f585fb197e087c680804b08b21cf4487825f08b631c43628221190a36543e48a650866211c4be812514be377c4758e5f0486080c33b8bff053e39bc50c8de71c0218ac43c8ebd0586278c11a85f519ad039e70e89a104860c241be8a2917fe1ddc4538da10c36045452f8ddf0d360a5c14f8201086e397c2ff8e6f036e010c244892313ae321466b80e71386286453288eb0c59045652e8a5b0a1e293c1a1804b0012092c0d481ab0466090c1be8da10c3628a40008df300be26845ff8e1d1b1a2fac2fd8cbf043e340439e89df0afa142c75e8e5f028a32146468105148e28643e48a6512f22a9c3828625134e0c5c70a88c90446173c14b8ac51bba06d472f8a4f035206ac6f9824306fa08cc51483091c3a143c0238d01156622dc22c873d17d617ec6428c8d148e0eac7378ac5075a045411e8213056a0d84103839f124204d20a2c4150916026a09ac1df104504966c680090496012c12f86c51b2a) (ReplayFast.packedGroup 6 0xc241c9804700e601dc12b8341090219dc1be86c9010e0be4456826b0189001603b8a5d074e09040108a5f060a003c19e8085049a002419f83410532097436482f305f206cc18d831d004a051c12181c1090219dc1a98087001a13942b684a10aca0ad45458857037e001450489c912de13f424b857f002900960428a5f060a29741208299001e0cfc1a086c905e609740108009067a093452886f30b76009c087856312fe027c1378533004a053c02d85670092154a012ca51004a1c84360402594a216ec379833f14be0cf424086770112003411e84e5027a246448d8024804f0214007833f06821b2452f830505320bcc010800914ba29442dd86f3067a093452d8ad9090219dc044800d09ca15b44b8823d123a247c24b857f01ba01242a940258eba15b2010c00f14c20cc403b400f810a093404980c1028e00844ef83ff0eb2003c52e803b12de239c2be86a700ee22dc2f280a9095e151c34b878f08c6046c0fb8369099613640248191004a0904182829907ea0bec0468026804b10f421d87df11062224333857a801f024c01080c1028e093453083a312de29744f68077076208a45a18211042e003c33184c5099e009450a400f80ee19dc27680a90eb20ffc4ef8b05029a10f40f3800f12c6028441584630ee5009e1fc838c804303040a3873d012602145ff87e3049a297c6ef811308b2008433189cf0366387452e824112de239c3938b1b00ee1ec472f8d8b053224b440787ad034e22b441e8ab11a0202c46f9802718e21adc642819b0cde2a9428188d30ce6335c6d0844302aa2fac28b84dd1b2a185c4758abf0246233c3c08a0712fa189c6ff8de7077617bc18b8e1506421ab418c88431cc618f473d8429039e1e44326815f001d00860428a5f060a298c14c8a5d0482093408980c1012625bc121813b1cde22dc3aa89fb09fa2ac43938d8b197e340472f80091d7a377c39e8bff00f6243c6f980210a6216ec4c6811718e206340008529143900866d0865719ae197c3308963116e1d5427e8ab117fe1f8c2ef821f0c060ff472f84591bbe249c3a78533070e2c7423181f718e22fac1ee85350f5e23d417385dd0042270c6db860f02aa264c30d88eb0f02281c21b8dff0c4e379c1dd85ef1c2a0c8417e82dd13a501ee0428a5f14c60a6452e824d022603040a3809312de090c09d8e6f116e1d544fd84fd156234045ff87e30bbe32fc10f86030e4e362c1fe8e5f08b2377c39e8da10b361bcc37a8c7117d623d417385dd0f92183c5328d950c2e23ac55f897d021a01ec2618a6719ae088a0c6c7e3043e195c66b89c314ca23d46648cdf097e23ac2ef860307fa10cc21b8dff0c56368432f866112c6116439e8533163a118c5f58535004238544c982dd0f0218ec6f38dfb1c220c844218e791d121dfc2758e851cea398c35682fd1c3a17bc48980c2821b1bd45f586f318e21bdc376808514be0c14531829914ba090412681130182024c4b78243027639bc3938d8b116e32fc68089fb1bbe063429885b30d0e33b408680010a52003c50e410d818209345318d01010a2ffc3f18a5f053232fc10f88f50f9229942ef860314ba1c9c6c583fd0126051c4b78113116e1d544fd84fd1562177439e82e70c1e185c6d08abf1b2a25f46ef88eb0482090c09d8e6f1cbe002475e8459021a2ffc47a85dd0e7a0b9c3078d951b521f8c10f87c914ca177c30183fd0c2e2afc4be8ddf11d6151c45b84591226228c642829507ca335c339896914fe17ac28b86bd1bce0eec46786271c022844190830705ba2762086c4ff114e0a5466b82230aca043426f86e90db906366d08bff116e1d5427e8ab10de631c447a86f517d6177439e82e70c1e36546d487e3043e1f2453285df0c060ff430b8abf12fa23ac37b86ed0a8e397c53180091d7a11640a389111232246c21386bd0f9e227c3138a3f052a2bc46f38cd70e3a380450882390446259464282dd064221bc47789d30fd6158417e8695060e24541ee413b94c6073c403411380ee29841d1824d14be03040a3843114ba2d0c1218a5f053229841828a0f099e19cc01440d18486062a060c093018229443ac83ff13be1bcc2dd8b3712fe127c46f40c18226297c182809314a21bcc2dd8b3712fe03040898a5f0126294437985bb166e25fc12689fb124e1d3c29981ee8183298c33e80d1139e22e40d987b103ce0edc3f880c112221c6c0f688f7089e136452e81ad07a9044e52f8093049a01dc530843114a225fc2dd86f313f612c408985a90e3604ec2cc8a61074616ec4fd8229102a2b6a049ca5b0126265452e40cf8eae24cc46e409394b6024c3938a5c812701dc52d8a510b76093452f89fb053208dc4b886f30612024c493820714ba0e9c1c5804307c21c6c4948a010ed61a6c129838f050a0fd41fc8681019e197c33082ff092a06741bb88b70d0607a40de88570242262c0c689e904d6268a067ca5f049a27ec0f78093849a297c4fd829914a216ec3798a5b061229841d1840b151208a44b8853f0e36044c3b9823d14ba08b456c86770cb9021603b82610f7a09340f180ad04920cfc1a08a490902024c042838314ba0c7c02e80cf15750926124825904c20f9c4ef80ad04d2094452e896f124e16cc1ff84af0666092c08d426984d2096413087bd028e093453083a30ca2297449d81fd0cee))) (q (ReplayFast.packedGroup 6 0x290c4ad8a45056a022447c896f15de2b140418a5b03be08bc0178a3a805300a415a84c2804f0cf458f82290986009c4ae407994c204b420583ad14be2ad4044808280df37cc1b840499b422fac2fd8a6114ba0eb400a8243000a01dc52f82991bbe1cf47488049067a230475e8a4114ae335c0fe80a9042208a44038bff1a0222b411f81a7107a37cc72f841b083e32fc64280b518e21adc3e1810113ae08d453283290bd61e046cb83c1159a2afc6f3897d1bfe18ac1b84049801e298452e83ad002a090c002807714be0a6418285f514ae02a4456804904860c140a185e90d920cac0398aef127101263398028804f0ad40ef400f80ee297c14c830514c2005403780b1016629741d688ad004e02a4521800f0e5600a415a84c2801f01bc00a8a5d115a012419e88c114be29840138077042202d405980a90cee02c452180d1023206f414c800f083e102c1e58549025a0c1403c8a8b056a130a03cc08b02b625340ae80fe804f01bc0568bff0fc6005439e8005115a32146468a470d6e340402488c11d7a38746ef8e9114ae335435184f50a1a047c5328c71004e28b4432861700f210dc4ab808480f31cf46cb8aab132501be002804911823af4461833d1c3a01dc6ef8a61002a1cf47488a5d1a0201bc1088df3197e22b46428017016a0aa45ff89d70fc6323452386010f923324532807917d61cac66b8cdf097e185c21b8da1159a1d8c6f387811432264c5158aa518e20834261878f033e10d203cc00500ee297c52e8a971a02012419e88c114c201bc65f8015115a3214154873d002e2ffc3f18c8d148e1f245328cc90c02084405a89d70836107c1d68229020237cc49a8ebd1c3a377c74885cd0c1e185c21b80791bbe001403b8a5f14ba2a5c6808049067a2304530806f197e00544568c8505521cf400b8bff0fc6323452387c914ca1804664841b083e08441d68229020217343078617086e37cc75e8e1d1d22150463883e51b421e04566817a80f3335c51589931b2e255c3b18de7150211f42d2406f941e295a024ca61002a01dc52e8243075a283c52b80a90cee012436486ab028622b403e82b509850126456807714be0a6452e804914b60c1400a8047045e1a6c2d28243141e295c054867714c204b420583ad00f2290c04380b5098606f415a8ac5039609c40378a3a80f3297c54b841f060a296c023822f0d360a6420d85a50636039c53083ad0126112c47c826b04ad012646b8005013e2fac0028077002a29745078a5712de38740248bff14be2a5c68087e30e7a32146468a470d6e1f0c5328ddf10320f0421b80790126362c20f841b05320c14748845712b609143c782f50a660c6c2cd808d0de60f6c6388ebd154a01ea054ca6106722d0a04fc96f08ae256c3c78a9e8127297c54b8a61075a13c420f841b025a090c14c8305053e169433b831b011a0f140b88087164a03b4103827112ea0dbc51d408d94c20eb449a821104e2039c2254079990a00144b78a6100ee00541218a5f05320c1439e8e910286115c4ad80d10f1e07640448533162a258c2cd8beb00e616cc3798d8b18e22a9403c8ebd00f502166808ddf0e7a32fc5158df313260d143b1407b9b4232146388d011bbe32fc2608acd1b2a061c6d483e50f4a228453b8a3f03fd01e61e3807909ad01ce02381430bd20cb2025c0e7129a012a024ca5d000a01dc52f8299015a2bd433f824514b625bc4ad403d840e0dbc4ba402790221412012c6ed0dee1af200ac00514a225c400a88b7004a10743e98793041900960128005002a22dc528891712e216ec20e876f01be12a41eb88ef0b5e026a012ce1d000a005445b845914ba294448b89710de631bc3fa80771d22297c6ef8299004e261c20e85831a02262c6d080df0f561e7c57a8c8517fe2a942a0859b0f5a05e447a85331d7a1adc3e1881902a6299430d8979086e2a840108e6f1cbe00945474027800a01dc52f8299002a22dc52e8a5112e21bcc2dd871b122e10742c1876f0b36037c27f8533114e1d9c0b5815315d60444471402191e225d200ac07714ba29841d68a5112e224a4379802714ae102c0968015067a08a41088a1311ae01cc23b4015800a00544ef8a51122e25c42dd86f30d76037c010859a804f150452840218a661d4446f401594ba29841d6800514a225c44948077002a295c205812d0042035c024890f0cbe198446d89b5067a08a410880730985008600a80051a02377c52e8a5112e224a448b85bb0de631bc70e8021015a166c5ff88ad13fa197c3308df3004e230c24f8afb0079008670e8a5f002a001403b8d011bbe297452889711252245c2dd86f318de166c331865f0cc201ec14c830514a2260c33f802080f72ffc6f980271186127c57d88d7007901ce15a83e30f9601bc0de805512190126379859a807b11a406f803c804f1fd447a86b70f86299440c86631d7a198432f8e910d761dbc6d083c112c61eac3cf861112f210dc6428aa1154a1d8c012cb031bcd00862c18a5b166e127a00ac54114a1003e53080b30d562d0c403400d861a0c242084005800a108c03b400580ee003c002833d14ba00ec52883e713be00344b788df0b6627b41ff833f06820cc41be86c914c200542578212802b00542298334802b2a5c597824b12c606da006c005001e297401d8a5113da09041268a5b0606) (q (ReplayFast.packedGroup 6 0x10dc03580ad05d62ffc004806f052a39bc66b844311d6365403d84e9147e379c700862b13c60b0a035ca5d14be0c1400a8005001a00a403b8243009615bc52d8047045e1a6c45b89b5057a0a6404488f9006e1e3412b804f0402076c0ee81b50cee25ac019864f037a01ac5224089800a003445b895a80f731c465f823480d704841218677050e0a1411783af09860ad43dd81830396050c13581d30e62191a025c00d000a22dc044801514ba090c002807714be0a64182800d005222dc023822f009602c415e89b500f6023420d841f05be01f404188f9006e095c2e1820112d60a143cb8677106201241fc81270df205d4545806b134a198c1e5408d94ba143c6ef807b1b1a001403b8015005234045f585fb001a22dc15e89b504421adc39e8c8518e21414516850314ca36844bc8aa1068610cc21b804b045e011c52f803d1c3a090c14c83051d22002402b89a305f6229c18e8049052a110c50c8de700f2198c4ad859b0bd223e401b810502861be2044ca5b12de256a042c96f116e305460988a102ca16144ed86dc810722dc4ad407d9486256c100803680f7001400688b712de256a03ccebd00de263a003ce071c121af4169800705961e5c041406f85320a7c355880680972974287822f002a011c1a1800500ee00340148a5f007a2ffc70e83051bbe34045f585fb116e1cf47488cbf1be6087c15e89b5190a31c411085050f9213045328617086e012c002800d116e25bc4ad404b9b1a23ac72f8dff0c560c5c6d08a191bce28444648843141e335c11a8a0707761ab43208ebd0cc605144ad40498096297a01ec1e305320a6c57a8143024e1f741d9402b8cc62b2a014ca57141d003e45b8967130a257a006c01500ee003c006802b00522b241ff820b0092091452e82430152021403d867714b60c2402382f50079012603b801500560034007802904162b2452e82430152021433b8049002a29740028077005600a4042800d001e082c56486d9060a01f2024ca5b0612011c11782f5007b1cac01e4029801a003c105800500ee003c1ff80490056298400680150e56297403d8a5b06863684287861b048607f45ff87e31b1a02a433b8cd70522340437a850b13be39c439e8e911c3a00a40d28df3042213b40a185491cbe32fc298821f09f23af45828ddd0cd210dc00189c314ca25e40fc8aa1097e37fc66f8a3119921cfc52386c3191a1c746424049801a003c02488a31121012652e802b001a1cac0248a5b00f20212024c02b001a003c03b86d914ba12bc0428a96805700343958a56801b003c2858e7114c2005439e800500ee3a445f58a5d04860eb40158a5b1b1625bc3ac806f015219dc1ff84af1c3a01ec5078cd703fa2ffc024841b1592107c0428ad312b626ac03e800d135a0cf475e8df3061a0c1446b8c710ed20844114840101d6377464280b513ae026472f81068093003c52e802b14b601bc1ff807b010a012203ec96f14c201dc4ad833d00fa0bd42618935056a09b456288d680f71e3c4b1849f0b6617b2024c02b14b6003c03b801514ba01bc2578a970496090c05486770eb225bc53083ad13be012418686e700f60cf411484ed0d520362024c02b14b6003c03b801514ba01bc25783ff0152090c5308a9704961c243ef82a506fa05c452181e71066152449a8531042e012203dc6ef034501be52b8a0e8057298452e806f002a001403b8047045e021403d88ad002e02d400784af048602a433b812d08160c241d684c3056a2b140448077002a2974023806f010a01ec2618719056a22b400783ff14c204b418487930f2a236c29981e70bd200aa044ca4501120cf410881df0451022653083ad148a256c47c850904ae077c1338356810b00541218077015219dc530812d081602c435586c9156a290c45680b5023206f42618065856a22ba019c0650d62036c019866c80f7003c002801514ba0c24023822f00de01dc12180a90cee283c03c8ac905ea0ffc03e807b0079020e1cb8256807b01f4530812d00ee102c1d688d7098602d415a8ac507c609ac13882570e2e0d5c47c803c80fb298403b833d126a235c13884c3056a2b1203dc96f0bda282c4ad4079801e01dc00a8047045e0ffc12180a90cee2984096840b06120eb44ef814b05e21c241bf80290eea229c3ef81e7028620cc2a48935042214c410b827104ca071c375804903c2095c38b88f90732081c1b688dc80df295c507404993be25bc3ac89630142033c35489ae805f12fc055809680530ce419d81a4804f10dc313400f94c20054002807714be0c1414c800f14ba090c1d680290e56295c0fe840b025a02a433b8079115a04e405a877b0cc2236c013800500ee00545308a5f001e2974014872b14ae340412181fd17fe1f8c39e88ad190a323452386b70f8629946ef813903e63634182829900f202d44eb8cd714b632fc6648cdf097e23ac3bd866111b6198c75e8343086610dc72f8e91136a31c450c8aa51bce28ac70089930c56278c037402994c229741d6801504860014007807714be0a641828049121e197c330865711b6295c0fe840b025a22b405a8079004e01dc52f83050532297400a82430092195c52b88ad14c202a41d680290092195c52b8005001e005452e8a6100ee22b405a80a9025a102c12181fd0cbe198446d890f075a297c14c83050986) (ReplayFast.packedGroup 6 0x342a382991d22013c0ee85e90cc6197c33086571d7a236c66b8e1d0e46368466f841f1be625e425f8007154228643a340119b42001403b80150052340452e8243001a22dc0428c85002202c40568bff0032296c52f8009048a17d466b801300562fac2fd873d191a291c35b87c314ca36346ef8c710a0a110c4758d95068610cc21b8e5f0a1e11647488da9147e379c7008a110c560b7450383bb0642210c31e80311d7a198c0d98e1d0d5a19cc4a98e63004a39ec7378724806300646c68a5d14b6143c00280150052340400688b7010a321400880ad17fe17d466b80130056281c5f585fb0e7a323452386b70f8629946ef8c710a0a110c4758343086610dc6ca8da9147e379c700862b1cbe1164748813514ba006400a800500ee17d400688b7010a297c00880b10486002412283ad004a0ad4261402b8e7a01ea009cddf0032296c1a18d8d000a01dc00a80291a022fac2fd873d001a22dc0428c85191a291c35b85f50f862994219843719ae297452f830500120914023869b1cbe143c00880ad17fe02c42a382990486116474885bb0f5a2a7426189531d7a38746d082b512f22a840128e6f151e379c50c8195002614744ed89cc804b296c023829f1486091a00cc011015a2ffc5f585fb002a1cf4002800d116e02146428c8d148e1adc6ef8a5d001200a468084591d221e2c0258da11c3a31c441e8505145a140c53283c1086e00646c58e5f0056001400688b70eaa397c03b80151a022fac2fd873d010a32146468a470d6e012c6388505145a140c5328da10032362c4bc8ddf107a0f0421b801100121e243c7853309ee1e2c70e80ad17fe151c52f8299060a2974748806700b23af437b802500ea004a012c03113f236dc31c80e10f9e093c206802480631fb45508d951b5228fc6f38e01142218ac46482dd1086190465f86ad07ca04a2015ccd70886024c5668d951502379c01887890f1e14cc45b89cf101e00ac3f785b3081e05a453d40319d7a2a3c73780b51cbe387468085fb0e7a32146468a470d6e1414516850314ca377c2218acd1b1636545408de71c02284431582dd1be60232012c91b0c1100666ef8005002a00a400688b7010a012c41e8d0117d617ec39e8c85191a291c35b8c710a0a28b42818a65078210dc00880090f121e3c29984f70f1638746d080ad17fe151c52e8e910f521e9c3508cbf09822b3401280090f521a843d380110f121e3c29984f7001a02b42a388b70e32138c3aa89751232246c48f8427113e248c00c402599ae08d408e8de712ea246435e80890037380450888c91cbe210c31583230c822a4c35640198ad61d740e24011802a1cf45f585fb000a003445b8085190a32345238a5f060a377c52e82430012091403b80291a021164748801b14b636341a180470a1e397c34d8cbf043e1f246648a65086610dc5078cd7002206cc3c9879504be3af46d0853318e225e42828aa10c1e28646f38e010c56009400c8030804b2ffc11a89e3058639bc1d6840b053e02d40398677048e00cc15a81bd0caa0584196401194be005400d8a5b197e1cf45f585fb000a003445b8085190a32345238cc9141e335c66f8ddf0686363403b80291a02087c3e48a65086610dc52e830500120914023869b1cbe151c14c824308b23a4470e803d0e460bd45ff841b083e0c6c6f98da1005e01245668a191bfe379c3158dfb14220c5c46488430c7a00441dd8e1113c6381c704884d0a3a000c04c40118d5a19047318ebd1cf6198c1e887ad002231c401982350b3619cc4a9851b13c6215c01285ef00e6226204cc5cd12a902164c5896080370024002800d116e1e3c3c4853300363af44e7880f00561fbc0cb401b803600243c7800d116e1e9c0448e5f001200143c58e1d14be297403b8299048a0c1417a8df3002a00a46808beb0bf61cf43c4878f0a66144c5ff81f5148e1adc00688b70a4232140258c710a0a28b42818a651bbe36842608acd1bfe32fc2a387a712ea246404283e5023a379c50888c9108637ec41e83c1086e18ac18b87230836107c18d8049048611647488a8f0c8239bc35683ad025a01cc7088189004a1a3200dcdf3000a01dc00a80291a022fac2fd873d00121e243c7853314be0a642898bff03ea291c35b800d116e1484642804b18e21414516850314ca36846c589791bbe20f41e084371cbe1e2c70e854714ba3a4400d87190985006e66b8443159a36546ff862b062e024c540808d1bce006c425859b0a360092049ccbf046902366c58e5f1bbe2a046f38dfb142208cc07a40899d7a26c4015404b8de605e2009cc151826228405d827304790026002808914ba00245228005002a00340258a5b008e0c2400989df001e22dc4c4827510e2256c26180370e2a081c1c084ef084e18c40a08609104619e42f44089800a01dc00a80291a022fac2fd800d116e26d415e82210d6e1cf46388c850a0a28b42818a65107a387452e80090afa3af42858e910096296c6c689a108662ffc5078cd708863654423897d095a007c3138df31bfe385446483231cbe210c32086ad1c2237ec6f489e300d732fc11a404b916e25bc4ad4009800a01dc00a80291a022fac2fd800d116e116439e8e9114be377c52e8243009606cc45182bd1d7a26d46428c71044220f428286b7145a140c532856f14b6363428784331cbe)))) (q (q (ReplayFast.packedGroup 6 0x54023830913be22dc00786af12b62c5426188f912da00dc38a819f04ae081c0fb828b08be148c32185a1017e13641f98aae8033001400680090dea25bc0bc401194ae283a003c0090022001c3c987950a661dea003cddf14be001403b82990022091452e8af517fe1f8c004823b1a02005439e8937190a323452388190d6e1f0c53280191b1a10cc21b8a5b0a1e0c1400380cb0d3602c466b8a57001a108475e8e1d116e116474884c3056a36844bc8aa10036297c72f8a5b1bbe290c100829f197e010c7378cc913ae00ac547401b8262145c4eb822500361f8c6468a4719ae12fc66f8cbf1991006e50c8de7003500ae66f87991bcd00660048005001a1bd44b78178800f297c52e80150032397c70e8a5b0a1e377c0088245000a01dc14c8d0115ea2ffc3f1873d001224dc6428c8d148e1adc11d87c314ca363400688b714ae36844bc8aa1103210cc21b830505ea37cc6ff862b062e011c34d831b152e106c20f804908423af42a382430dea11647488477133e0ad438a8029075e00ac72f8a5b0a1e1f8c39e8c85191a291c35b87c314ca36346d089791542206421984370c560c5c52b8ebd048a261449e8007158a00841358124800f39bc31d8a8f0e1e379c7448a191cf2110c4218aa5119231c470a8159000e095410385d28057112c42b8a8b04d6021c0938a8680530ad4748896111f225b44b382570d7a09ac70a8ac51192286a00cc0050012003437a896f02f10046002800d116e004452d896f12b50046002800d116e26d400a8a5d00ee297c14c830500121bd411780110162033402c807d14ae00a417582e30ade297c02b80470986256c15a88f905620062014c005001a002400880ad0842377c52e8d01116e26d463887f5057a088435b86f500b21f0c5328343002a1cf46428bff154a110c30b843714be0c1403b829914ae02c403e80cd045e011c1218e911c3a00a4002800d00121bd44b78178805336344758a191bce01e420d841f010623e400cc257005e05ca008ca5d0a1e377c0028077002a297c00480110032340400688b7136a31c43fa82bd04421adc11d87c314ca08bc2b78d8d1b4225e45508343086610dc39e8c85060a011c34d802905c200ac5ff8aa5088628646f38e010c56335c72f81b31d7a1bd422c8e91148a11dc4ad819f11f200c44518a5d0e56295c45680170ce2151c45b8139081604b437a890111e2166c4cf84770cc215a415a88db0ae615dc3e583e312b609fc3e081eb03aa07c2018c78d1cde275c16189e3132632fc515402f850a0122015c05d0082078c150807d0a2e03cc07881bc8053377c1a18005002a00340048a5d045e00442b78d8d00ee297c00c8d01116e26d463887f5057a088435b823b0f86299421984370a8e397c182804703663af42878c85001e0a6439e82f90406015c18e8bff1be63684552897908862a8450c8dff1bce18ac5088dfb05ba3a44261895b056a23e44b68257000e09ac7088ac50bb1006600486f514ae195c35f401194ba143c1178015008e0d0c002800d116e26d463887f5057a088435b8c8500ee297c1828ddf0012116439e8e911c3a26846808bff1be608ec5528da10f86110c30d8a65159a10dc6ff862b002200240068005116e027a008cd8d0d36286472f8de7062e28446fd88c9108600442108ebc8023397c66b8a570e7a2a3c3208e6f0d5a02d411989d7039100260068015000a002452e82430022277c00c8a5b0612011c2a383ff005625b44b38037040e00a43c9879511b6130c29981e70e2a17a4277810510cd00a66d0800500ee0054014802b12e229740068009002200642be8e5f14b637cc4d08bff1c3a0d0c6c68d0117d617ec63880fb0d6e283c3e18a650866143c285873d1d2225e45538625062e00bc64288d6805f2fac2fd80fb0d6e1f0c53289791cbe335c75e8505088636546d48a3f003e37fc70a88c9108619043568e111bf637a40358a06805700441ff8005001a002445b802b0f261e5446d853310d216cc40088ef095100ae6d0802a804b02c452d830904860eb4355840b053e01bc01286770836107c0f083ef07f20adc50b402b801a297400880050012006452d8df30686363403b8015005234045f585fb0e7a22dc0428c85191a291c35b8a0f0f8629942198e9113be142c2be8ebd061226640158e5f14b626845ff8e1d17d617ec39e8c8d148e1adc3e18a6519ae143c0238d8d048a1a6c001851d197e37cc2e68da1088617844bc8d951432264c553801f140e18946ff8de9062e2772015cddd086e397c4d08bff1c3a335c287845912f22a8431383171bfe385446488430c7a190438786ad1d12384473c8dfb1cde379c01589df1332296c4d08bff1c3a2fac2fd8c85191a291c6c68ebd11e232fc2548cc90b7616e466f8c71156200bc0618a19134e2412015ca190ede2344221401993be22dc4b785e50eb21e3c299809b014616cc20784b914f5004e15c8a468023005452e82430012091403b8029001a297c182801111f225bc4b88aef006e142412b8a5b040219dc00980b10d92290c45684c3024e170c15a87190a2e00d4022808b07c603540ee896a8027377c002801112de296c1a18d8d00ee00540148d0117d617ec4b88c7101f61adc47c8aef14ba297c1828cbf0f92299421984371992397c2878009048a095c535896712da) (q (ReplayFast.packedGroup 6 0x26d416e8c71197e137406e807d1b42167c2fe80f081572944058810111860832054c6f5035206ac45f80ab01522942080ca51016205fc4da40ff94aa293c52c86630ef501d64b7807481e30c1c02480f081ef004c08540db9d0a036a07acdf301ad038618b80e0809718ec02540e18c760382079ca4f0e6e2952076c317119203b2078cabd00dd01d63c5895a80df196431f8035044e00c4037807481bf160401a88c901be089a076c99d008e013e01980d9009d03ae3a68a4e81cf1604070c03511920b5c06fc99d01b200c206ec2af07ca365c13140578bf6015c03c40759d1601d206dce8b09d500ce744803281b33a2403a40359d2200d2020caa70081035e311804081ab188c31340d3945a140a068c1fb1bd1033e51f8de8819b082c52c40cb80260ef2046c08d14b101ae198806a80db0c7c4d14053910225b42a7402394aa24dc52a80cb14a6297402e8a61075a296405a8015149e008c046845111e6295c487840b025a1f2c1f1818300da014a065ca55149e29845288a5d002e1cdc52b40c994be277c23c40c786622652062ca5f149e21ec3eb852f0e19030e6c68a248167294452f897113be02ca060c3a102920e7205dc7130de211da05ac0b514a901266f98048816b01dc52c40b394be133413b863306f502be11780ae8163294438188b0815f29ac10d89d6815b117c1b14013802601e2026c015149e29ac4eb81d7040a15cc02640ab856a0e7a02ccdf300b102a65298a610432062a00aca4f002a243c52c8a550dea166a00aca55002a01dc52c4007800e337a051c73d14a102864068943013502660698b20802b297452a8a59002a0ffc52d875913be293c44584cd12de028404c88df0dde16cc1b48963103a236423383468143296c527846d01ee123a00ac0a914aa293c00a874514b100565278a5b14aa297c05080a30152108c14c839d14c222dc4b78a590f7e00540b68b2a8153293c054842114a902a65298a5514b6293c52c8291163a02a40068af28153294c5278a5514b6028452f8a590146108c14c839d05222c7412080a914b2293c5298291163a29842a3896f116e0c4c449888712f626fc4538671084e25d43a78b148153295452d8a5901a6293c050842314be028c14c839d14c225bc45b86e10d1e25d43a78b148147295452b823b149d028652c8a4f14b629540508a5302c61bd44fb8b1d0f1e291430e84768143296c5278a550dea166c23b865f0cc201fc04fc963163a2b4a04dc5fd125d010e2de804280b32b0c02c8abc8133296c44588c3118a06ec4b18ade8127228c36d408d8df612d2045c9630839022610f803680fb2fa45278bff00f9021e5f4889d149d020e38e8a0d08ed01f62bc82ac80f725c44b0405980b2082203cc5fb0a4900a627180288007381c70482d5059e21340d080030bcd012e4ce8e910095015e02b80fa80eb3a44269407383a605f2037ce5f0e7501ae19e86ba80cf2984096840b04520d744d44059822a17ba02bc72f1571013e0188226802723d43978012809700d474482d709a600c2022ce63008901261838e13041d011e421863c808b210c73d40439c02385a020cdff0c5100f66ff8e16806f177c301400b8016180a01acebd0be100ce75e85f880633af4246402191fa0082017c0b514a500ae2d381ba8053112c0c240258332294a00fc70114a9006e5628a528033144452c40158e3a2012008c00709a1003609c8a588013121c52b400781f61772002c009000e082c0048007099a00344ef86f5116e006452d830914ba151c008800512da259c01b859b0986081c38a84ef094e22143e08631084e050400f4005800a01dc00a800d000e15f400c8a5d0012296c4d089371cbe3874285850f068636346808bff0fc61cf46428c8d148e1adc39587c314ca10cc6d08979154e00446ee8aa10c4e0c5c75e88b708b237cc72f87e3191a291c7488dff1c2a2324421863d0c821c3c3568e891c2239e46fd8de71432110c5528c710b76006c3b7401f8cf2182200dc9ff0951004600c8a5b14ba143c1a18d8d000a01dc00a80111a0226845ff87e30e7a002449b8c85191a291c35b872b0f862994219800d000e36844bc8aa70afa151c1178047061238744ef88b71d220a6400d80c7019a0094737801f11f225c44b68967006e095c0b784c3040e0adc145853111c21c540648631074a227c3ad401f9a022ffc3f1873d126e32146468a470d6e1cac3e18a651b1a36844bc8e5f0afa3af42858459003e22dc2dd845100560f5c32f84650135007e6388aa50886365450c801f0c4e0c5c31d870f1d1239e442188c91c2a37cc6ff401b94ba006452d8309045e0054023850f068636340028077002234044d08bff0fc61cf40048937190a323452386b70e561f0c5328433001a001c6d08979154e15f472f801b0a8e090c70e8ebd0a1622dc2d28df30c4a0c5c0178971127a31c42618aa50e2a00a42218dff14321c12017c8a7190a15f475e88b700ee3a44017819f098500be5ff87e30e7a323452386b70f8629946c68da112f2397c52d850b08b200bc4ef89990b6e00ac2358b26805f31c455284431b2a286400f8dff1c2a2324421863d0e1e3a2473c8e6f053e04b433b840b015e15a42b8818e8057277c4cc84cd0dea16ec2db880b1381006e003801914b6001403b8a5d134200240068547045e) (ReplayFast.packedGroup 6 0x9423b841b083e2fa4680801514ba08bc70e8bff0af222b45298c85010e028c6428a53149e296437a8a5f13ca085404480b1021237cc6ee8a5f0a162fa42fd80671b1a0ff452785790026213c532843311d6009c72f831713be008c22c82b5002a143c52b8a590afa16044648047006a089c01880d9133a0114737880d081604b46fd806500e6288c38b8a75040e23340594025804629642a38a5d010a0c7c527804f03a200541178a5714be133437a88b713be02c401281e301120424442830b137e039415382a306fa19a433b8127038607341e9869f0a62129409f86c7092e02b2012ca5f14ba021418f8be90bf6019c6808a59009e08546c683fd149e074400a822f0a1e008c2be850b1bba387452980791316213c22a8a65086602bc084830b137e03a4072837d1be600247378025154236844bc40af949e297c26686f50a5e0da4057408994be022458b80ae810b2fa42fd80671a02296452f804f042a36341fe8bff149e15e4009884f14ca10cc00a8a5d0a1e008c2be850b1bba387472f845913be02c4042873d016a2c5c05787f3119a37cc6388b0705b20c5c22188eb0b022324023803505ae00c406c8045101a37ec5118da10e8102d60278a4f01622964042873d14be277c01184591cbe2fa42fd80671a0208546c683fd17fe15e4009884f14ca10cc00a8a5d0a1e15f42858ddd1c3a1bd43348df3160e0c5c05a8c7105b2110c47585811192011c01a82d700620364022880d1bf6288c6d08740815f297c4ef8023116e151c52784cd0dea14ac29786d1076a02bc24b8577031e1a3c09f89e70f8102d60118a4f08ca2c244f94089804622dc2a38a4f14be133437a852b0a5e1b441da847b0aee063c41f87c0810b294c49b4067997e0222027ca5914be293c0998a5f14ba013c70e8347010a02d452786d91b1a34045f485fb190a015c40c884f14ca10cc5298a5f13be008c45b8e5f002a29742878a5714b215f42858ddd1c3a226c6d08a5118e225e400b873d0a0a2a8473784431be6009c2c083171192019a05ac1bb149e1b646c68d0117d217ec64280571032213c532843314a6297c4ef8023116e116472f8a5714b215f42858ddd0dea0294330846f051e1a0c63880170e7a1414737844311d6009c18b863b006a089c01880d9133a23246f98580810b296401188b7149e02144b3896d14be133437a89f708ee1d442f985968167335c5288c710e7a1372051c01319ae295c0ca80a30885013e5278a5914be04cc02740259cbe009c012404f94be277c01183ff0892293c2a384cd0dea0d1c0dd8669009e1d4444786430b2e125c1b4836308fe03e407e86c302ce1b92027ca4f14be133437a802313be03242aa804e815f297c4ef81808143011c02280a0812f1e5c1df407394ae0c9c0908073039501be00a8a4f0602025a02ac02300aa01ba012c317004902a672f8459008e2674050c03501b200c41134097845e22d203dc98b116e01ea020c8bd008200bc18b8ddf0c76142c06f404b808623240208dfb062e0284025408194ea167a037c9df010101ae45b818e80cf297c2858ddd0db2030c037405f8a160352012c5811192009202dc5bb0439013e527832f0fa9012e0238045009d009672f84590095008e01280b50846293c01280b501e62984198805b14b2295c2058a530046005414c805114aa2944381875f0b35016e0118a61004a295452c843101d5008e05a80250846293c01180f314b2298405a80250662297c00a8a5d132a294c52b840b00ce2cec2ed849b072a0a9c060866914aa294452f87030b76016c059821d09b215c4264888f110a054431a83f300be1062033c06714a2009452f8a4f167e2972033ca55002a298401280b500a2294c53e8a4e804b29540128a4f14b21c7437a847680bf2294537405b94a225c4317403d92f21d0445e8041007a0c5c6ef863b0a16039a02aca4f0e0613ea01eca2301ea010c0704025804a295452c8a5d01e6295c05a8a4f0151009601282b5149e296452a86f508ed00be45e8a2301ea010c076402594c202d40798a570816294c09683e317d2293c011857917fe004c2fd8d0110321adc3e18a6519ae321404380f7004a1cf404b861700be296452a86f5005e3874738801514ba3684287801b157e01545268e5f1be602bc5308a5714a604b400d805b075a102c0e583e300aa019c0b88df303b2397c526850f1c3a39c42cd806b0cbe258c6c68741117a035c18b863b006a00f2057cc7109ba289c45e80d7062e18ec01a803d844e00c406c899d1192160401e850b1bf601f66ef8a22804b295401282b50985009605a80f314c2294c57284e514ae102c09683e3002a29741178a5112e229645278a550dea16ec38d85570162017c52980f314c2166c58a84c30cc2230c3908715136e25840ab816b035e15d44cb899b064a124c012827f114e20b441a81b11119017e52a8421149d00be52a8a4f01e6295c05a8a59005e02a452e402f805e2972029c9db00a500be52a802f056a130a017ca6101fe03cc52b8a4f004629540668a5f1cbe2964055802f14a60eb400a850f17d217ec2bc8bff00261adc3e18037190a021c06582e919ae03dc680873d012e185c6ef800d114604b405a840b1ce2072c1f1801b00ce017c02d833d0ad205c403a857303b23634057820911b637cc47580270b02))) (q (q (ReplayFast.packedGroup 6 0x943938231072619441488a4f001a1dec33088db00661bd423b84b5004a27940018341067e0cf400a801d072608c4011829906021f6c0de8031040e00ac0e88add0372117c047868f12ea24fc081812f0f46105a003c00714ad00ce0118a4f0bee2812018c9e504aa0184031803f078606e4047889480271a14009868e803b00c4528801d004500c65298a4f14a2114400c800d0cc201fc46d88550046112446d8a4f14a21bd43a185470e2a220443a868300b627a44ea81af14dd00be03f8008805b00540018231137601c40a489bc8053293c23a8003002a0c0401282990b7608c4011868f11ca25d424d820700de018c12d837706ea0dcc193826b13720e1431b8a5702ee00a2013c299159d00965318421149d002652780bd0011001652c8005115a294a00fc0330e76007a010c033003f036c0188226803b296420a8b11013a0294147401b949e228c00189451121004e527846b0025002e005801780ae204a009c57306c5003e2c080430a1601f2001c00314a900260538094800729640018007949e19d2001ca4f000602ac011800314b206cc52e80070012295c00b8e6f1b422fa464280570bf6213c529873d116e004c32f866111b626d4638850502aa00542608abf0a1e1adc01b82e90c36293c3a48ddf154201d46c6874101ea397c511804305ba02a42a3800f0dea014c26187150d7a2b0c6f98dfa8027293c3bd4007802a29742878da117d2002464280570bf6213c35b803714a6021c5ff8a4f0af2032c174861b14b2000c01188b700ea36344bc8cd714ae001c72f845903661bd4117801b0cbe198446d8749136a377c5288c7115421cf4194874101ea288c02182dd00261f4c47c878d009a007468080b300b2028465f80488027293c52c8003004622dc03a8d8d1b4200245298c85010e2ffc5f48579019625e4003801514ba143c02b85fb109e1adc01b82e90c36006c330865f0e92377c55088db136a294439e8cd718e20ca43a080f51cbe288c02182dd00262614180822f0a8e1bd40298459036600ac3a1820710ea1c5c25182891a0202cc4f185fd00b2028465f8048803b37cc6fd401b949e1dea009c003148a293c3ca8793162900265278003004622dc4e282bc800f29640018a4f14be21ec044400394b201dc52787370046296452786f50006001c45b84591cbe340470e8be90bf600540048a5118de0f2405885bb12e2261c03d86bb01f6363454f8c8514ba3684427881902a60f5c282850f0c3629940108ddf12f239bc017801f0e81002600a8a5d0a1e008c52c8a4f0dea36845f485fb00ce34042cd865f0cc200746c683fd0c36006c52b89e5000e009400981e3001239bc39e84591cbe38740418c8500ae213c5328979004e004c00d8a5d002a19fc072802314b2293c37a8003116e295c4f2831f004a01740f1822f05320c044b88987026e08ac13c812702420c9c29681e904020154034402798e2141422187411be60102009cd0117d217ec5ff8a4f0af2004c4278a65103229644568c85010e00940518617002a297428780230dea001c45b84591cbe006c70e859b133e130c32f8661056a368455f801d1b1a1d0445e8027190a0054117850f0046296452786f50006001c45b84591cbe106c20f802514ae006c1808d011c3a2fa4096840b07c601cc0168df317d217ec009884f14ca368455f88190c2e008c22c8d8d0e2e1d04103804b004225c4059402d8bf6004c4278a651b422afc40c8617190a38743b7851f0166363453a8df30095009e737802f1bbe017c18b863b006a089c01880d9133a232402180cf13c602cc2dd897100aa202c34e401d92de022a003c6630b35000e6808be90bf6005400d8a5d00da2ffc52785790026213c53288191be629642878cd714ae38740118459116e009c6d083c10006005400d8a5d00da38741808299004a08bc47d870905f60c746f9802d009d000e5288c6f079202c416c80071b1a00744bc8741117a035c72f8317197e000a016ce5f17d234045ff8023131632140438a4f0af2028c2fd8013109e299440c83c11b42009c0118459002a143c52c8a4f11a6130c32f8661056a01fc0168e6f007a027c6c6402d94ae086452b840b025a0eb400a829f0046201c33b834902e20afc01683f907f625340f080970d01000e00189df11361242001cddf1446010c6fd88c9008e00d416b803101b2011404d880d0006278a027cd0117d217ec00a801b14ba01b45ff8a4f0af2004c4278a65103238740128df3078236840138023116e116428788ad0ede321404380a301662afc513804f1cbe012a027c023116e147a025c8bd1b1a278c068804a804f293c210402594a624da004c67f017202dc036841b083e0c7c1178a5705320c0414f840b02e214b4095840100120fe404880e302fa09f200dca4f0e6e019452e807900ba0c7c5278a590dea013c0128477056a295c5f485fb00ce340452f82151b1a0ff400a850f004615f42858ddd1c3a397c22c80b1010a2214447801b004622dc5278a590dea11dc15a8a5713ca106c20f8015045e262c05d871f0c2a109c081827d081604b41f180728037321400d80571cde213c5328433004e34045f485fb00ae213c5328aa11b4225e2013c027062e18ec01a8227006203644ce88c91be61602042ca59011101e649b8a5280cb293c52c86f5009e) (ReplayFast.packedGroup 4 0x545298001000600940288e6f1cbe38746f98be91a02293c2558579190a021c11d8bff0146032c41c850f14ea22f400788c9133a008c22c80570bf6206430b80f5062e18ec52b8837074e02046fd800c8017297c6ee850b0afa00ec4ca80c714a20cfc1a08e6f005a397c5ff84590db236346f98be9002e31c4282805714a21cf4069800b0c26293c2bc8011032610cc58383170c76340411d8443016623ac04085811bf62324406899d003d006648d8729013100365298003028e293c11d8a570842079401087bb10061cea004c023116e009400a80030002108c4d18a53149e1bd452883c90b7600ec4b8821d146a1c6c0144007805e11ca000c8ad004a000c211800714a600340008003002a0e4c00d80250462117419f8341004d00060038009004629440008415162100060128003084629445298a4f0036001c0068003011a006452b807f0f8e000200dca4f000e131c52f884110f61f5c23d400d817e029c05e8a4f012601fc52788a3164d00263f580ee8003001c5278025002a003442f886100122154000400d949e001c37a86d0800300e40008026800f293c37a800714be133401189df018a16ac1ff8748800f22b401280030846293c37a8023000e133443d852f003601aa003c0070006007441b8a53028e293c0f28517002a)) (q (ReplayFast.packedGroup 3 0x2c5298003004a00042118015149e12ac4d188a7000e009400a8003000212ac21189a3114e293c52982910ce2002458e8023116e25bc3aa8547149e2c543c4874f12d225d448f80188013000c012800114a6002472f801500a239bc011845917d2321402b85fb1a02293c255823b1032021c2bc8bff0196028c30b8df31c3a143c6c68839001a0054001800907260c0411887db004a108c529845d06820cfc527823b14ae20dc0a38023116e0a641d386f50b7600ec4b8845103ca1eec0de8031040e233400988e2801b02cc53a88bd01ea003c18b88c90c7626740068ddf0a1615f4010873b101a37ec4f180ce801b) (ReplayFast.packedGroup 1 0x1000a2952000ca5514ba29644568003004a00042118e1d002a008c5278a53190a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082000804000000004008400000000000010084000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082000804000000004008400000000000010084000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082000804000000004008400000000000010084000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 86, 91, 100, 154, 159, 170, 206, 215, 229, 235, 250] 0x400082000804000000004008400000000000010084000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
    exact (j4.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j11.mp hpred)
