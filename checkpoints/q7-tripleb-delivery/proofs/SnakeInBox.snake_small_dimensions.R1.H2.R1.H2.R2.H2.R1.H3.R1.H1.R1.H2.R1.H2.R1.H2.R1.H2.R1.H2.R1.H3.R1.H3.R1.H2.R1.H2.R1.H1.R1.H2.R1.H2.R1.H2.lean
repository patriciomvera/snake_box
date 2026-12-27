import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc658523e)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2102202402803004)) (.fork (leaf 0xfe1dc33857) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xfcdf23e2)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x146685508))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe25bd24e)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x12223c46889) (leaf 0x63e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x113e2026a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ce19c31847) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd5da4246)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x7a0d416825)) (.fork (leaf 0x13224444809) (leaf 0x1528f4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x10960b264)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1e61dc39863) (leaf 0x1488e0))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xee5d53a8)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xb5d64234)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x139842)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 21 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 28 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 17 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 1 5 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021842c851) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0xcdd94242)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x104a07) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x102dfe260)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xde19c2782f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xe75c738c)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6a8d3)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x118e2a26c)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xde1b435863) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdcdb224a)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x20230440841)) (.fork (leaf 0x15a2744888d) (leaf 0x15687c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x10e615266)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2023fc6f8bf)) (.fork (leaf 0xfa1d439835) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12d82a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x11d88a)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13b846)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 15 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 29 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 26 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xbe15c2781f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1620c417811) (leaf 0xc9d8c240)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x14620c11803)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xffdf825e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3345686d)) (.fork (leaf 0xfe1bc35867) (leaf 0x14968b514))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x128820)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de39c578a7)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xae15429843) (leaf 0x13683c)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ce38c53867)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13e675282))) (.fork (.fork (leaf 0x720d412815) (leaf 0xd95ab248)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15623c45883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1338b6)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf25dd256)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xb9d6c236)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13a8c4)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 22 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 11 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 26 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 18 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 2 6 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xe61ac31843) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x760d419813) (leaf 0xd1d9c244)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xbe15c0f817)) (.fork (leaf 0x2022043e841) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xae12423843) (leaf 0x105603262)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e634c59873)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xeadce252)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb1d5c2b6)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11c63126e)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61bc3582b) (leaf 0x144681286))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xdfdb824c)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x20238440861)) (.fork (leaf 0x15e27c4788b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x110e1a432)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x5602c)) (.fork (leaf 0xf21dc39837) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12e8ac)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc2d7e23c)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x13c8c8)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 16 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 27 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 5 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c237c6d89f)) (.fork (leaf 0xc217c2b84f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1620c417829) (leaf 0xc7d8830e)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xfedf625e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da394668ad)) (.fork (leaf 0xe21bc35867) (leaf 0x148689510))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe35bf37c)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17a2d44e895)) (leaf 0x14224446889)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x114e2226a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a473867)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x141852))) (.fork (.fork (leaf 0x720d419825) (leaf 0x124898)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x620bc1682b)) (.fork (leaf 0x19226444809) (leaf 0x1538f6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x10a60d264)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e61cc31853) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf05d9256)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb7d68236)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x12263d272)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 22 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 14 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 18 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e6394718a3)) (.fork (leaf 0xd619c31823) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x122814)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xba1540e815)) (.fork (leaf 0x1021fc3d85f) (leaf 0x150870))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x103e00260)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1021c436851) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1298a2)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc728e3)) (leaf 0x3282d04e09812a24842014)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11a62d26e)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61b43584b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x12689c)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xde1ac2784b)) (.fork (leaf 0x19a2744680d) (leaf 0x15787e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x10fe18268)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x7)) (.fork (leaf 0xfa1d42a835) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf85e925a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xc0d7a2f2)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12964b276)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 30 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 27 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 20 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(prev h 4 6 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023846f8d1)) (.fork (leaf 0xfe17c2781f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x820c416811) (leaf 0xcbd9031e)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x15222414809)) (.fork (leaf 0xfe1ec3986b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1308b0)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0xfe1bc3582f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xe65c5388)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x17a2ec5a8b3)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11762744c)) (leaf 0x1da3346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21a433849) (leaf 0x142854))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xdbdb024a)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x7a0ec1a833)) (.fork (leaf 0x19a2444688b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd216424809) (leaf 0x10d613266)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf45e1258)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xbcd722e2)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x125e44274)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 15 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 29 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 12 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 26 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 19 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(prev h 3 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 33 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x103163) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x123896)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14622c41803) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x106e06262)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xf61d439833) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xecdd2254)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x11a804)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11e635270)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x145683504))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xe0dba24c)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x2023c440871)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x2b9))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x111e1c436)) (leaf 0x1131c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x6a054)) (.fork (leaf 0xee1cc33857) (leaf 0x14c868))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xfbdf025c)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc4581300)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12d653278)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 17 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 13 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 27 7 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 5 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa3746689d)) (.fork (leaf 0x10815d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820c417829) (leaf 0xc758723e)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2402803004003004)) (.fork (leaf 0xee19c2b837) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12f8ae)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xe21b43582d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe2dbe37a)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3345688d)) (leaf 0x16224447889)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11462126a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd65a5348)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x7e0dc17827)) (.fork (leaf 0x19224444809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x109e0c264)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e61ec39853) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12b826)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xb6d66234)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12163b272)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 28 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 1 7 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ce39471863)) (.fork (leaf 0xe61ac33863) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0xced96242)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xde13c1780f)) (.fork (leaf 0x1021f43685d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1035ff260)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x108a0f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe7dc838e)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be36c6b8d3)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13783e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61b435863) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdd5b324a)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xde19c27847)) (.fork (leaf 0x19a2b44888d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x134838)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x5)) (.fork (leaf 0x1ea1d439835) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf75e725a)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xbfd782ee)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x128649276)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 8 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 15 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 20 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(prev h 4 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x116a2b)) (.fork (leaf 0xfe17c2b81f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820c416829) (leaf 0xcad8e240)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x12222408809)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1005f93f0)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe3bc738af)) (.fork (leaf 0xde1ac3382f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe5dc4250)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a2ec568ab)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xae15429813) (leaf 0x116e2626c)) (leaf 0x1da344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee39c638a7)) (.fork (leaf 0xe21a433849) (leaf 0x13f677282))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x12589a)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1622bc1882f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10ce12266)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12c8a8)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbbd702de)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x125643274)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 15 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 29 3 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 26 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 3 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 33 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ea394628a5)) (.fork (leaf 0x1c61cc35863) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe60d419823) (leaf 0xd2d9e33a)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xee15c1b817)) (.fork (leaf 0x20220430841) (leaf 0x1518f2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x105e04406)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1478de))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12a824)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xb2d5e2ba)) (leaf 0x114197)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1388c0)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d239c54869)) (.fork (leaf 0xf61ac2582b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xe05b924c)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xee1cc33863)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x2b5))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11161b434)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x5d03a)) (.fork (leaf 0xfe1dc39857) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xfb5ef25c)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc357f2fc)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12c651278)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 27 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 5 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xc217c2781f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x120810)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x11620c05803)) (.fork (leaf 0x1021e43a859) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xff5f725e)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da3945686d)) (.fork (leaf 0xe21bc3582f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xe45c124e)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da394568a5)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11562326a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de39c71867)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13de74282))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xd85a9248)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xda1ac1682b)) (.fork (leaf 0x11e23445883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x10ae0e264)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d80a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1498e2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf15db256)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb8d6a236)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12363f272)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 14 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 28 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 25 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 5, 29, 45, 77] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 18 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 2 4 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0xe619c31843) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd0d9a244)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xea1541a815)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x103145) (leaf 0x131832)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021c434851) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xe9dcc252)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xb0d5a2b2)) (leaf 0x115195)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11b62f26e)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c72869)) (.fork (leaf 0xf61bc35863) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdf5b724c)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2444788b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x110619430)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x4e01c)) (.fork (leaf 0xf21dc39867) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf95eb25a)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x11e80c)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12a64d276)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 9 1 4 (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 30 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 27 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 20 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 34 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021842e859) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x121892)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1025fd260)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1161ef)) (.fork (leaf 0x1de1bc3584f) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe6dc638a)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3946a8c5)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11862926c)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1d21a433849) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdc5b124a)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x19a2b44688b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10de14266)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2023fc778df)) (.fork (leaf 0xf21d439835) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xf55e3258)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xbdd742e6)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x126e46274)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 15 5 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 29 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 12 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 26 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 3 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 33 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ce1bc33863) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xd4da2246)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1422741081d)) (.fork (leaf 0x14624c41803) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1328b4)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e61d439863) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xeddd4254)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xb4d62234)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11f637270)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239464869)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x145e84506))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x12781e)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023f44087d)) (.fork (leaf 0x11518f) (leaf 0x2bd))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1358ba)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x7506a)) (.fork (leaf 0xee1cc2b837) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xfc5f13e0)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11f80e)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13d84a)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 10 4 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 17 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 1 3 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 21 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc6d8623e)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x610a212422843084)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x12f82e)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x144858))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe2dbe24e)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3344e88d)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xe214427849) (leaf 0x113e2043e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ce19c31827) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd5da4346)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x15a29416825)) (.fork (leaf 0x15224444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x10960b414)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xeedd63aa)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xb6565234)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1398c2)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 17 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 1 6 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1621c418811) (leaf 0xce595242)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1021f43d85d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x102dfe3fa)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe7dc8250)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x118e2a452)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61bc3686b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdcdb2362)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xbe15c27847)) (.fork (leaf 0x19a2744888d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x10e615428)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xea1cc2a835) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12d8aa)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xbf57723a)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13b8c6)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 24 [8, 56, 88] (by decide)),(inc h 8 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 15 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 29 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 26 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1101df)) (.fork (leaf 0x1be17c2b84f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0xca58d240)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x18620c21803)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xffdf83ee)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e23bc738af)) (.fork (leaf 0xde1ac3384f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1288a0)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1622bc568ab)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1368bc)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xd9dac248)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1622b41882d)) (.fork (leaf 0x19623c45883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10c611266)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x12c828)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xba56d236)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x124e42274)) (leaf 0x1ea35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 22 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 11 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 26 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 2 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xe61ac31823) (leaf 0x140850))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xd259d338)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x13e25c0f817)) (.fork (leaf 0x2022043c841) (leaf 0x151872))) (.fork (.fork (leaf 0xce12423843) (leaf 0x105e04262)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf61dc3a873) (leaf 0x14785e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xeb5cf252)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xb255d2b8)) (leaf 0x32c3585b09812e24843016)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x138840)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d239c64869)) (.fork (leaf 0xf61ac3184b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xdfdb836e)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xde1ac33863)) (.fork (leaf 0x15e27c4780f) (leaf 0x2b3))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x11161b268)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x5702e)) (.fork (leaf 0xf21dc2b837) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xfadee25c)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xc357f23c)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12be50278)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 16 7 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 0 5 (by decide))⟩,(low h 75 [76, 73, 67, 91, 107, 11] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 13 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 27 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 21 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 5 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be36c6b89f)) (.fork (leaf 0xc217c2b81f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x820c417811) (leaf 0xc8589310)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1021e43b839) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xfedf63ea)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da3946686d)) (.fork (leaf 0xe21bc3584f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe3dc037e)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3544e895)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xe214427811) (leaf 0x114e22442)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239c63867)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13d673282))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0xd7da8248)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1922a444809) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10a60d418)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e61cc31833) (leaf 0x149862))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xf0dda256)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb8569236)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x122e3e272)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(prev h 22 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 14 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 28 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 18 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e639471863)) (.fork (leaf 0x1c61ac33863) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x122894)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1508f0))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x103e003fe)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021c436831) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xe95cb252)) (leaf 0x17e2bc558a7))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3cc738e3)) (leaf 0x10f195)) (.fork (.fork (leaf 0xb215422815) (leaf 0x11ae2e26e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61b43582b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xdedb624c)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb215c2a853)) (.fork (leaf 0x19a2b44680d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x110619268)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x87)) (.fork (leaf 0x1ea1d42a835) (leaf 0x160eba296))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xf8dea25a)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xc157b2f4)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x129e4c276)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(bitC h 9 1 1 (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 30 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 27 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 20 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(prev h 4 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023846f8a1)) (.fork (leaf 0x10aa13) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x121812)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19222424809)) (.fork (leaf 0xfe1ec3983b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x101dfc260)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x114a27)) (.fork (leaf 0xde1ac2782f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe6dc6250)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da394668c5)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xe615429813) (leaf 0x117e2826c)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1d21e434867) (leaf 0x1428d4))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdbdb035e)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xea1cc1a833)) (.fork (leaf 0x19a2744688b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10d613424)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0xf21d439855) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf4de2258)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xbd5732e4)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x126645274)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 15 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 29 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 12 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 26 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(prev h 3 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 33 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10a163) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x760dc19823) (leaf 0xd45a1246)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x18622c41803) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x107607262)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xed5d3254)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xb4561234)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11ee36270)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a472869)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x145e84286))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe0dba372)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e440879)) (.fork (leaf 0x11018f) (leaf 0x2bb))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13583a)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x73066)) (.fork (leaf 0xee1cc33837) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xfbdf03de)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc4d82302)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12de54278)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 17 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 1 2 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 13 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 21 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 5 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3344e85d)) (.fork (leaf 0x10c15d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe20c417829) (leaf 0xc758730c)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x640a813024043084)) (.fork (leaf 0x1ee1dc33857) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xfe5f525e)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1b43582d) (leaf 0x148689288))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe35bf24e)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x17e2bc4f88f)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xc214427811) (leaf 0x114621440)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ce1dc33827) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x124818)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xee19c1b827)) (.fork (leaf 0x15226444809) (leaf 0x153876))) (.fork (.fork (leaf 0x107147) (leaf 0x109e0c416)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e61ec39833) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12b8a6)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x11b806)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x121e3c272)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 22 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 28 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e6394718c3)) (.fork (leaf 0xd619c31843) (leaf 0x13766727e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xcf597242)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x7a0d40e815)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1035ff3fc)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1021c436869) (leaf 0x14685c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x129822)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d239c728e3)) (leaf 0x3283505a09812a24842014)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1378be)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23a4738e5)) (.fork (leaf 0xda1ac3184b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x12681c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xee19c2b847)) (.fork (leaf 0x19a2b44e88d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1348b8)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x85)) (.fork (leaf 0xf21d42a835) (leaf 0x14b866))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf7de825a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xc05792f0)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x128e4a276)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 8 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 74 [73, 76, 66, 90, 106, 10] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 20 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(prev h 4 5 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1181df)) (.fork (leaf 0x1be17c2b81f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0xcb58f240)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1322240c809)) (.fork (leaf 0xfa1ec3583b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x130830)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de39c5786f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x14585a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xe65c5250)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x17e2ec578ab)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11762726c)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21a433829) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xdb5af24a)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x720dc1a833)) (.fork (leaf 0x13a2444688b) (leaf 0x15587a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10ce12422)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x110a1f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf3de0258)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xbc5712e0)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x125643484)) (leaf 0x1b235c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 15 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 29 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 26 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 19 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 3 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 33 4 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x123816)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x4207c0e81b)) (.fork (leaf 0x12622c41803) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x106605262)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61d439853) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x12a8a4)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb355f2bc)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11de34270)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x145683286))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe05b9370)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0xf61cc35863)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x2b7))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x111e1c268)) (leaf 0x38c358670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x6704e)) (.fork (leaf 0xfe1dc39837) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xfb5ef3dc)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc3d802fe)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12ce52278)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 27 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 21 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 5 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfe17c2b84f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x120890)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x12620c09803)) (.fork (leaf 0x1021e43a839) (leaf 0x168eca592))) (.fork (.fork (leaf 0x10ca17) (leaf 0xff5f73ec)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xe21bc3384f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe45c1380)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3945a8a5)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x115623444)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce38c63867)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xd8daa248)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15623445883) (leaf 0x154878))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10ae0e41a)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x159eac292))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xf1ddc256)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xb956b236)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13a844)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 14 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 25 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 18 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 2 5 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e639c718a3)) (.fork (leaf 0xe619c31823) (leaf 0x13866927e))) (.fork (.fork (leaf 0x760d419823) (leaf 0xd159b244)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2022043f87d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1318b2)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e638c69873)) (.fork (leaf 0x1021c434831) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xea5cd252)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xb155b2b4)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11be3026e)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf61bc3584b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xdf5b736c)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xee1cc2b853)) (.fork (leaf 0x15e27c4888f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x110e1a268)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x4f01e)) (.fork (leaf 0xf21dc39857) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12e82c)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x11e88c)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13c848)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 0 3 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 13 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 27 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021842e851) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1620c416811) (leaf 0xcd593242)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x13a2340e80d)) (.fork (leaf 0xf61cc3583b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1025fd3f8)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023c4778e9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe75c7250)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c668cb)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x118629450)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d21a433829) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdc5b1360)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf61cc1d833)) (.fork (leaf 0x19a2344580d) (leaf 0x185703604))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10de14426)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023fc778bf)) (.fork (leaf 0xfa1d439855) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0xf5de4258)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x11d80a)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x126e4648a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 8 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 15 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 29 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 26 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(inc h 19 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 33 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ce1dc33863) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd55a3246)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x14227c1081f)) (.fork (leaf 0x18628c41803) (leaf 0x152874))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x108e0a264)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x148860))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xee5d5254)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb5563234)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11fe38270)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239454869)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x146685286))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12789e)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023fc4087f)) (.fork (leaf 0x11718f) (leaf 0x2bf))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11361f26a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x79072)) (.fork (leaf 0x1ee1dc39837) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xfcdf225c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11f88e)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13d8ca)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 17 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 1 4 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 28 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c645184f139e2628827adcf13143d3c5678a8a129e133c545084f0594063c1478489f49eb33c144f84f5791d61dda7aac8e70c793d4e47585b29ea3239c2d44f4f91ce169a7a6c8eb0af13d2e47585769e9323a41a24f4791d205d27a2c8e900a93d0e47780a51e83104408b4f3f91e6124c24e88fb1e7b19143614f3b91ee124c1a083749e731824305890a9e6f1db4434883c9e6b046c4774f3397c22f8c798c34311ed3cbe5e08ee917853cb63d987b712153cae0f688f29e5323bc08b8da902393c9e041807a9e4b0e441ee833107a93c8e5148a2b1dff169404988f89e032a9c7738aa89e1f2b145638f0b9e1619240b988fa9e1705c44794f07956a250c55b4f0395c22b8c788c1a1035e23c433288f29e2f2b4c7778ad49e3b2a4c5488a67127a29a2790ca7d020a29fa78fca551e3e3c6c7868a8d1e4229045288a611e3e3c3478c8a8d1e422a3c53a8a7714ce29a452e8a4f1e3a28fa790ca7f14fa28dc4998a389e3f3c7c7908f0d14a63c6c5228f17146a3c4c5138f111e063c1c7858f0f1e023bfc6bf8d7d136d3bfe77f89c49e033c044e94f0f9e1e2772785cf0b13d53c1e78389fa9e073c0c5054f119e222862790ca5514c93c7e7868f1b1e3229e453d8a6714d229545308a5114863c765188a29125628aa782cf0513be3b8c4f04f059e0a278a786ca471dda292278dcf191e2e28ca78ccf191e363c347848f05140a281c4ff89f313ea27bc4f18e5d13c13c6e78a8a149e333c4c5114f179e2e3c547888a169e2f3c4c5124f15941a3bac5074f1394363b9450e4f119e063c345044f039e0e3c0c4fc4f079e163c1c4f44f0b9e1e3c2c4ed4f0f9e1e3c446be8d7b13693c4677f89c29e1f3c044e84f0d9e063c244fb4f039e0e3c0c4f34f079e163c1c4ec4f0b9e163c346bd8d7913653c3677f89c09e173c044e74f099e063c144f24f039e0e3c0c4eb4f079e0e3c246bc8d7713613c2677f89be9e0f3c044e64f059e0627547828f071aea35cc4d64f079dfe26ea782cf0113913c0e7818f051aee35d44d74f059dfe26f2781c9cb1e0323a44e34eff91ca26e277ec00912fe002a77dc00912fa002a77cc00912f6002a77bc00912f2002a77ac00912e2002a779c00912c2002a778c0051236001a777c0051232001a776c005122e001a775c005122a001a774c0011226000a773c0011222000a772c001121e000a771c001121a000a770c8eb11ce241a76fc8e911ca241276ec8e711d6240a76dc8e511d2240276cc8e100153b5e46f800a9dab23740054ed391b6002a768c89f00153b3e40d800a9d9b20640054ecb8f16001a764c789000d3b1e3c380069d8b1e140034ec38f06001a760c781000d3afe3bf80069d7b1df40034ebb8ef6001a75cc76500053ade3b180029d6b1d840014eb38ebe000a758c75d00053abe3ad80029d5b1d5c0054eab8eaa002a754c75300153a9e32d80069d4b19640034ea38cae001a750c655000d3a7e32980069d3b19440034e9b8c9e001a74cc64d000d3a5e32580069d2b18940014e938c46000a748c62100053a3e30f80029d1b18740014e8b8c36000a744c5c5000d3a1e2e180069d0b17040034e838b7e001a740c5bd000d39fe2dd80069cfb16e40034e7b8b6e001a73cc595000539de2c980029ceb16440014e738b1e001a738c58d000d39be2c580069cdb16240034e6b8b0e001a734c585000d399e2c180069ccb16040034e638aa6000a730c5510005397e2a780029cbb15340014e5b800e152c0024e59800e15240024e57800e151c0024e55800e15140024e53800e150c0024e51800e15040024e4f800614fc0004e4d800614f40004e4b800614ec0004e49800614e40004e47800614dc0004e45801214d40054e43801214cc0054e41801214c40054e3f801214bc0054e3d8a56002271dc529001138e629280089c6f148c0044e358a1e0022719c50d001138c628580089c5f12bc0044e2d895a0022715c4ab001138a625480089c4f129c0044e2588420022711c41f0011388620e80089c3f0d640024e1d86ae001270dc355000938661a980049c2f0d440024e15869e0012709c34d000938461a580049c1f0d240024e0d864a0002705c3230001382619080009c0f0c7c0004e05863a0002701c31b0001380618b80089bff0c540044dfd862600226fdc311001137e60c680049bef062c0024df5831200126f9c187000937c60c280049bdf060c0024ded830200126f5c17f000937a60be80049bcf05ec0024de5829e00026f1c14d000137860a580009bbf05240004ddd828e00026edc145000137660a180009baf02ec0024dd5817200126e9c0b70009374605a80049b9f02cc0024dcd816200126e5c0af0009372605680049b8f02ac0024dc5815200126e1c0790001370603b80009b7f01d40004dbd80e600026ddc071000136e603680049b6f01ac0024db580d200126d9c067000936c603280049b5f018c0024dad80c200126d5c05f000936a602e80049b4f016c0024da5805e00026d1c02d0001368601580009b3f00a40004d9d804e00026cdc025000136660028023000d365e0028021000d3656002801f000d364e002801d000d3646002801b000d363e0028019000d363600080170005362e00080150005362600080130005361e000801100053616000800f0005360e000800d0005) (ReplayFast.packedGroup 6 0x1cdc7ed8e990bae18ec12f8e81209623fc26684e309ca23e431a8771104a3b8481488409fcf1c8c7f3504b91f623c482487c111f14126275881f0c6a3b84814876d1081411e77187130f9e3fca822c39309a5410e32f86929fc323bc497811a9d331fe42ce8fdc9fc7367401988ed0ff200d447880371b3e3f8c74c8fe0a08331546354fe191ea23b413a8fe1057d40fe65f8ef5198140de6a590369d3300cc01b80351faa23c281ac8fd1b3636846d9900f203223ca7fac4250999406e4b684d4a07b3a042eb501d894a0d1a819c70d11e9406647b849b06f1403e01a88f1006623b46d980371b3e36846cd8d9d1dd63b8c80790191fee40cc0538113203a407c81e88fd1c76029c0898ff7203623c475988f711ea145c3e783c7081239e476e901306f6405c32f849d091623ec7d086471fea1cf43a4874b130e17e436082251d02180c36586c71f823b8416590391212223c81a4ff591f6191c478865f20363fd42fb86c3200a3a0430086030d963b8481c888f1d3140f647f88fd2077147c47a86611f99407e2e3901f1fe93a667578e98a07340848148fd89fff3ffc6aa50379ffe354a81acef9121540ce4798db31b42366c1e3901311f940c64338865121540be3a3830311e93fde20988f6a03b00d4478888920393ee632f86471f713abe46888cf1215407647e901d2032403c08980a7006a23c401988ed1b6600dc6cf8da11b3636747758ee31d5e23fc8168ff51fee18d47ed4ff79dd600dc01988ed201e029c0899019203a406c7fa8ff720423b8474085d69fef366c6d08db31fee0f1c80b4ff79fee23d401b8035203a00cc476900f014e044c80c8ff51ff63b8c7758d9d1b3e23dc80d8d9b1b4236cc75788ff205e23b474085d6a05f3b8481483c9078e0f0c1bd849d1fb210d411984cca05b1cfc3a58fea9fef00dc01a803311da403c0538113203240747fd8ff51dc63bac6ce8d9f1b3636846d98eaf11fe406c478866120461a447408ff71dc2408481483c9078e0f0c80b8fd9086a409e26b895b09993f6642e88fa9d733ae47ec4eaf91da3abc813873f2059409e053811311e23fd431a8fda9d5f23b40538113203623c447b8eaf078e0dec80b849d1d66409c76290291dc23a04815502d8e964092815d01f0bed409e4788ffb0e961a7c3558fdf0d213fee7fd8ff5204d40a67638ecb0f41409e47886a10d5a1a427eec5991fb93ace39186610e7e1c4c3e78ff29d5f23b4053901b11e240847708e810b2e408c812874b1fea3f6c3178edd1d5e3acc3d1502591ea0b044ac8fcea04723b439185d6a0433aec75e87a0a037172480d901f930e17e280ec8fd1b3636846d983c7202623ca7fac5c70bed3fe6468874511c53a7647886911d3a1a3a752cea511e13b1647d885913562172742ce851d893a8e7518e9f0d19406e2e485f69d8b3b147704e979d2e23c280cc8fd006600dc01a88f1201e406480d88ff1b3e36747fc8fd51fe9406e7f688fca03300d4478803311da00dc6cf8d9d1faa1fe447a8ff10e6e0afc13a82c0a02f23dc249837aa02340444764ea59d4a3a8434650158c6a3b82809c8f709360dea808c7f91fde3f9c7f8500f926223ba806c4e31d9308ac2694ec59d8a3b243d0500b8dba189a804c4e309a5401e80188fc9d8b3a14762500591e21b1c3148696a00723cc24d8fa8a00308ac26c4fff9a9e3be46a84ffd806623b477f803511e200dc6cf8d9d0ff23fbc7f888f50e6e089415f4fe39fc623b27fdc5f311dd3fe67718d9b006600dc01a88f111da36cc7758da11b0a23dc3fc880f1fe21fb42ed878f0fa217f476e83c706f6124c24d849d11f623cc7d086470e96197c36186c70cf23b847d588a91d33215c760885e9d2f3a5c74c868c9fef23bc35386a30be53fd647687f91fbe3fc27f9c6e90dce3b727f8c5d511d93fbe47687230ba93fb628f8fd511e93fae47a823f1f9d3f8e3fc8fe30e463ef27f4c1f711e53f9e47a873704660afa7f2c6bb13261af27f1c8f511da0b047f0c7370ba93f7e47a87371f653f764788fdb0c5a18cc76e8ee10f1e1d9c3d14fdb91e21a3c4c9868c9fb33a4476e4ec59d8a3b827ebcb6505322d9a7eac8ed0e463ef27e9c771117a20e27e8c2c111e93f3e15e88f49f9b1cfc3854fcb8f9e3b727e4c8f71f8e25941bc4fc786fa23da7e2cef90a213f0e47a82ff058d3f0616388f49f7f134447f4fbd91da1fe42ea4fbb91e605bc24a8f2a9f733b9c371862d0c4d3ede0b784489f6b058c1444fb3844a0b1a7d8c2c712be0b027d7c3e107ba3b7a7d6c3df09e60f427d5c65f1f313ea60f888f29f4f23fc45b88cf1f4b22cc47f4fa391da023416880fe9f4320b44178edc9f3f17644764f9d89f613327cdc5dd11d93e66323882f0c4d3e5e47986c513221afa7cac125024e3b7a7c9c4fd014609fa7c8c4fd09993e3e434883a9f1b13347c5c39f073a3b6a7c4c289128e0a127c3c39b07323b6a7c2cd711b013cbe7978bcc9f073cbc5e54f819e5e2f227bfcf2f178d3df67978bc49e2f3c5c56f4f7b9e2e2b727bccf1715b53dde78b8ad89eeb3c5c56b4f0f9e1e2b427b9cf0f159d3dc67878acc9edf3c3c5654f6d9e1e2b22780cf0115653dae7808ab09ed33c045574f679e022ab27b2cf0115553d8e78f8aa29e1b3c345284f619e1a293a7afcf0d14993d767868a4a9e33)) (q (ReplayFast.packedGroup 6 0x3b8c01980371b6236cc01a88ed11e23f8c82788ff206a3fb481d88fc9fdb23fc4788fed11f940d682788ff1fc600d4478803311da40d4807901311f9403e4778daf1b36367479a900f024140d66d78d9b1b3a23cc81a8e98a077147c81d872311e93fb647988ed1fda147c47a87f90e4639e47fb90189cf323d447987ed0f1e39e447b8edd2006199c817870aa027147c47a87230cc21d0c3854eb38f1e3b72827c8fd006a367c6ce8d9b006623b401b904f1b4236cc75988f1202640647718eeb1f9223dc1bc849d1f8e3cc47f887230f9e3f7c3a588fb1dc636143e88fa11dba197c32386c310ae19e44548f989fe323b43fc87cf11e23fc4441888f0fa223ec7d090051db93ae66a385091a913fc647687f91d623f6c2eb85fd11f63fc477087d11d7240e43238edca02323d43919010a02723f47598db31b42366c80c88f2a09f3acc6d78d9d1b3623bc08d892f1d213ace01a88f1006623b46d980371dd636846cd8ee31d66220c44788fd209e3fdc47b87f90fda404c4b1878f11e60dec80b87d1093a23ec7d08edd0c8e197c802867f0d86261c360500591e2197c47d864711da175c80285fd205a4172827d00f1b5e366c6ce904f1b3a366c6d7803311da00d4478900f1d3223cc477812111ea1c8c33087430e1541b639187089d6700d46cd8033006e36cc7758da11dc63acc8368ffb11fa23b47fb88f70ff210444b18eb106f6405c3e8849d11f63b743238fa120c640e477085fd0bb639ec80f4ffba0da3acc01a80331b6600dc7758da11b363b8c7ed8ff11ff623f27f8c8ed20c61fe47f88eb11cf23b727fdc8f711da1fe44b18ff11d62175c1bd90171cf23ae42fe849d11f63b7477086472071404647a86610e7e1c2a836cdb31b42366c479901311ed3f9e4a281f29cef0ac43864eb3806a23c46ce8d9b1b5e00cc476900f1d3223cc4778121209e0c2c47a87230cc21c2a7f1c03511e200cc4768daf1b6600dc7758d9f1b42366c6ce8ee31fc63acc7488e7711fe22247f3906d1fb623dc7e38fc906f223ec44b8f310c6a23b43fc88f111fe3f9c8088ffb11f622247ed8ee1205218bc115903d0ff21d9c3c787a2a07b3b742cd88f909c640f443084ff0726134a836c8f31b42366c7598db3203223f281ec8ff207a13f426a503d886a23f27fdc8ed0bfa175a829c37911ed39de73b8d9d1b3636bc7f18eb31d22368401988ed0ff200d46cf803711e236cc82988f71f8e3f241bc88fb112e3cc47fd86451d8a3a94437888f112223f423c882b10ae40b42eb4ffb9b423acc6d98d9b1cee3f1c7e488fb11ee0de444b8033006e36746d78fe31d2223b43fc8d9f006a23c48298eeb1ff6220c447889111fa11e424b882b207a3b8447d8f3111da1fe483688ed0ff2414c81685d6a0db2184438906d0c02180c82f890aa0db23b482985d69ff723f401a8d9f1b3a366c01988ed006e36847758eb31cee23dc6d98fc906f223c482987f9207a3b842458ffb103e23ea82fc80d20bd41ae58e8b329ceb2d9414a8b669ff700d44788d9b1b4236cc7598fc911f623dc1bc8897006e367401988ed0ff240a47fd8fc71e6221846cf90531b5e3f8c7488e751df622e446c4e7591da40b473a4ffb8d961ebc4504e7591da23c482987f90bad40f67f8903d11d940b630086031d5d39de6cd8da11b663acc479901911f93a4608f88ee9d673f8c01a88f1006623b46d78db3006e3bac6cf8da11b3636747718eb311fe22247f38e911fb618d447888ff111223b47f38fdb0ff223dc73b8ff7202240b427e841112c60dec82c8ee1045641a473a4e7791de413c090830b11ea19847ea87111cee3a3c7588edc9ceb23c447f88891d6223ec31788971dba39d42cd8ffb11f240e41c988fd086a1332834c8fd084a124c82d50679cee3a3c76e506591fa109475bc49520b53ac67588eb70f45418e47886c70cbe18a43495061857e23d2825c4a106f53a8e75188f0a0bb217c42b8ec11dc1404e4b1901311f93f7633390578c5e189a759cfe3006a23c401988ed1b5e36cc01b8eeb1b3e36846cd8d9d1dc63a4482988f71d6623d48278ff720ae258c204840f06f61fe42eb88fd1d0218043019017093a122c47d8fdd1106223c757905f121623d477c9025044a0bb482e82be9fbb1fe477f88f511e2414c7ed8fdd204a089431d82ed057e0b4c48482932096097a82fc74911c541761698908a0af36746cf803311da00d44789053006e1fe47f84eb39b3a367c01988ed006a23c48298e911b5e366c7f18ee30cc23acc82b4f3f89363cfa82dc47711f9416673d8e810bed415e477904f02420c2c38550559a523bdc69550538e461cdc7ef88f520a3257415f504f91de0be40904e919b62367c6cd88f711e63a444a281f3093623f2748d00311f93a2e64183e31909411e67c8cfb10e621d47704e9d8e4623d417b8fde9d3323bc826c30502413ff609088ee9fc700d447888891b42403c6d98d9b1f8e3f2447d90351fc6367401988ed0ff23ff401a88f1006e3bac6cf8ee3209a36746cd8daf201e3f846d08db31f9223ec81a88f706f2225c7f1803311da1fe47fe803511e200dc7758ee30e461984811873f1fb63a6474e8e811dc218ec8238e8b11fe08ac271825f04e60e4c2694e8b91f2166c3b587a30f1e3b747458e912071413647a902504ea09f413582bf078a) (q (ReplayFast.packedGroup 6 0x472e34b88f0a3930ecc47c51c79dee22828e2c85911f5470e43088faa383216c47d4ef99df223528dfcef10f1946f642b88faa377217c47d4efb9df6149a8dcc0ff11d946de2ea88eca36b175c47651b38e1a23d28d8c70911e93d1e7858f46a35f3ba41934f53814e3d4a8d6cef5103946ae7738150a3530ec447c51a7876a23e28d2c3b711f1468e1dd88f8a3433bd4211519f877223e28ceceef0cb9466e772807aa33303e44765197820223b28cac0fb11d9464e07e88eca3233b8c018518f83e623ca8c6cef106b5462e22588faa313114447d5187889e23ea8c2c44d11f5460e77b84b0a30307bc479517f83a623c28bec1cd11e145ee775806ea2f307244785177839e23c28bac1d111e145ce23f88fca2e311e447e516f88fa23f28b6c47b11f945ae7738626a2d33bcc18c516786ee23da8b2c48111f9458e34988f0a2c31a34478515f8d2a23c28aec68f11e1456e77d88d8a2b30dfc47b515786ea23da8aac8b311fd454e38788f4a2a30464477514f822e23ba8a6c4cf11fd452e16188f4a2930b1447a51478bee23ba8a2c5fb11dd450e2f988eea28317e4477513f8e2223d289ec5f511dd44ee38588f4a2731c1c47a51379dfa14b289ac45508b2242286cc99f0f4d44ce444908f10713c4e01e856b11e13da67b48f1315362a745498a911e3a44cc7898a9b1e3a2a445498a9d0c0a29fc5418a6d14aa4362899c8ed025a29f45418a6d14aa4362789cf13226644d47898a5521b229bc52b8f5d21863c8c7ad8f0921ae3d644f6891f13dd44d67898a6914da295486c513394ce29b452a90d8a2630894897c2f9059144b647a8709132e1c327f1c8f50e463f8a895c3d31f5e0f7c1ed820b041e2422894c1cb11e1449e1ae835f1db5436e47d850511f605bc86d512591da1c742d18f9ea24723cc0d481691e55408e476856720454486479816303f63fa288fcb170d9a2c6288ecefd0a3a14b288dc11d11dd3cf647986c71e79435e86b8a009e333c646a251199e32350a789cf1315113c8e7918a2ca187430c51d511784061b5c4795115814a0c1413f511399061f7c6425111a1da105c2f88118a21f1eac3d488890ad223c401e88eca21b1b5410f8ee122173bc476f5109974e43b45d2510796ea2d445ac51058e7e1c1a881cee9072242da880c71b0e1143fe24e88f6a1fb0d0422850fb8a0a027413f50f983ea23ca87bc8bb116e242a7cecf9d11fd43d6282827ea1e70a3414350f191ea067c16782c4a1df15743d150eda1da43bc186874311e543be3a388eea1db0bf447a50eb91ea0b5483050e991ea0b5415f90e7848e091476d5027a04e23fa872c8f1090a08840e650e3833e4182870c8f11e3e0b840e550df8ae643761bd88f6a1b7128484a4f059dc6155278fc15b0c7623c27b1cde51c163b6a7b0c7c30f7e3b72786c8ef1e6a24c40904f0187be0f6c4844f0f98660e3c61a4f1793421fb2783cef9126a0efc28850d5a1aa3c1c78b8f0f1ed62b0c7808f0d14aa3d8452e8f631e3a29c2786cf631e3a3c3453a8a8b1e3e2a92783d0c915d943565808aff21aa2bbc7838af0a1ab3dac55f8f731ef63c568648aea9ed73dac78a8f13151643547868a769e2b2a847898a8714fa29fc54f8a93127e2a42789d0d514e6295486ccf5f14b143567af8f6114bd3d7e7af90d521b23c4c78a90d71e0943667918a2ea1ab430c51e50d791ee435c86a88ef13fe15cc4fe50d791e627fc02989fca1ab27f480789fea1a72ecc7798bb4a1a32fbc7788bf0a19f2ff480f8bfea19b32cc7fb8cb4a197345c4458d149e3335048478d3e9e07358477d8d629e3735a477e8d6a9e1b3d845318f0d21863c6c5204f619ec23c0c7918f189e07430c51f4f2394523c8c476808f1455432657090c915c23c0c47a866b15c543264788ae3034a23f2863c16503f607d2862c8f303fe010c7d450c3946e029c51c50c195222a4c30c86131dc142fe042807aa17b1e443fc855b0f4542ee47981ed1bd207c285cc7f90ace1e3c3d150b786760d7419350b58f8223fa859c5610d2d42c678580a704fd42be47c89a3215542b641e899d107d42ae3ea88f8a153088448450a78a0a4284852cffb2147027476f50a182ce418a84fc28504fe37ac7a3509d89a623fa84dc8ef21331cfc2f95097879a384c1e9509586821122849c69111e1424602583749e233c4433588f4a11f230427288fea11b23bc2fa8e7d211717fc7705089844e08a476d50878e4e0b8c478508592120bcc1468284a107176c4765081925a098a83fc8f1032a23c40ac81fb03a141f6147815904c941ee273829304c141e6114807aa0ef0a3c113815504c941d606280c71db541ce21984311db541c62428487121141be47b8ff706fd417e3d887bb1dc140f63e088f8a03f23f41b088f69cfb23bc2fa8e7d0be5418e14782869ff709fc1428deb20bb0a4476f501785a20b9c38450398c2a185c485500590d6219c43288691dc2183c308890a9f4333e44368cfa9fe31f8c3f38ee09f931f8c3f087e71dc21b44485502f84be249c1314e7986c211f274cc6bb11e5404e47e847f12d211e27d8c8f505fe06447d8500f80a223da800c4fd20013fb65b2829f16cd40d647988f72032126c801837503da3844827cde91dbd3f2e3e88fca9fc723d433386e70e1136864698fbb11f5367e6cf8da11b36) (ReplayFast.packedGroup 6 0x3eba958c23b23f94abe434886b1dc14ab60d6819511e23c4483652ab91e64a8c7dd52a981223bfe77f88eca54f43b417b91b2a54b0a1c49a82889fcf23cc7f38fa8a5470bc41838908a5431cec38b91daa53f0cfc8d7529d91f2138c04291c8a01b403447f529b8486090476d52998e761c548d9529783f607fc7d7529585aa0bac8d9529382d246aa948c42f085a3b6a947d179129244a2946c1fb03fe3b7a945c2f705aa064416450798146020483c528991e20b840ab9128a50f100440088f8a50b023447c5283904e20a476e5281846e055c12e527f991e32447458c7718b2318a93ec8f50cc21c6c8a9527b91ea19bc89c519391da465c4949192a4f323ec282816d23a149de66c8ceea4eb33646754f23999e32ac7915273990e3262938cc5f18f149be62f8c72a4db30e4626526b981e308a868cc0f1851434e86990d0a4132dac5c0521196d62e1a903d20716a93df65a08b549ef32d045ad4f659eca2cca864d0c9161d3dfe57a8b0ea42f4324584521b95ea2c2290fd21d243e322290ed219243a31d290cd2192436318290cd2152432313a90ad215242e30ea90ad0cf242a3092867d0cf1efe3de47be8bd6a19f433c6084f7fa41e3dfc9088b98a41f48349078b82a41b482c9068b6ca417481c9058b56a40f481c9048b42a40f3d949038b34a10b256c27084dd21093d967b68f65163d3db68648f6d16153c9e7728d891f0e3c9a864cf7521922bda880c1ad11ea06540d9910111e149a67fb8810a4cf3b940628083047a01ea886c6cf042e4432932c8f50cde1cfc383500b8cda208c77386470c62402a7eecee710521b9c7ee52638ea215fa930c8150af9497e40a85aca4bb226c3bc525b91ae204a92cc8d70af5495e18780d49e33106c0694f0388360162865c52102ed3d7e29080569ed73dac7af50c39ed62a0c86190cb15313dd67b58f751e062a1282ad0551e3148869108f18a44b41549125255a4424892929ccf71a0d494667a8d06a49f33dc682524d99ea3412925ccd519c9492666a8ce2a48f328c784524599023252921cc7f192949066408c92a47f31fc649523d98aa31b291dcc5718d548e66178c44a46f30c462352359ece306a799cf3318353cbe5c68f2ea4672e3c7975213971e484a918cb6116ed48be5b18b78a45b2cec5a650d5a1aa2caa915d0d516513d7e5418f749ed73dac7af8a5a9ed7295c5374f859ab23e127b4cd571f093dce6ac8d5c9ef7355c6ae5229a4522c4a78ad2291621435691490d516293dde7bb8af8a45348a478a8f7b1ee63da47b58ac0a4533ddc57e52279eee2bea7c2cd5b1f093ffe6a68ffe9e3334f478c52259a763c6288ccd392231488e69b9118a0ab344c82a52219a22415286bcd0f21ad433668690d69eb3342c7ac4f0999623c227adccaf1eb540fe656903f219a32e281fd03f1989487e638921d98ba486e6259219986e485e6109215a19e30327b3cbdd1ecd3cce5ef8f669edf2f6c7b74f7197b23dc2868cbd51ef1433e7be90cf21a22f4c7998be4a1a343445f950cfa19e3002797cba11e5d484e5d18f2e9f072e7c7c15109973a3e0a7c0cb9b1f01434e5cb8f7e9efb48447be90d3172a44245d450d3a1a62eda908cb7f241f2da4906cb5324172cfc904cb31240f2c6c7b2cb071edb43245794f75952e430a864d0cb21923dd47b68ab9152a3d92864d0c915c9432e5408f0394ae29aa7aec9ef1eb93c6e4f68f5c9f0b3e1478d8f031acd3c6e78d8d6e9f0b3e148658f031ac9432e78d8d6ca0ab415469390cb1a39415682a8d30a1af435c69290cb1a35435e82a8d2e9eb33d6469190cb1a313d6682a8d2c9e133c248668cbc9e1340fc6644f5b9eb6433465d4f5ba07e331a791cf23219a32da791d03f19853d9e7b38f231e662fb2791d0d117f53d9e8678c089edf3dbc7b38f3317d53d9e8688bf89edf433c6034f719ee23dbc7998be89edf43445fb4f71a19e30127bccf791ee23ccc5f34f71a1a22fd27bcd0cf18053cbe7978f7922122ec27bcd0d3177d3e0e7c18f7922122eba7bcd0d317793e067c08f7922122eb27bcd0d317753dfe7bf8f7922122eaa7bcd0d317713dde7bb8f791ed22af47b84f77a1922ba2861d0c31eee3dbc7b38abaa18743245734f5d9eba430c7918f5b1e123d6486b52058856209447d52039a3e43fc6905201905218c4371916a9f931f947e44e77a1da39da7c6c8ff09f23e328ffc8ff09fa3e328fecee7035205a40a851fb91ea067c87551f99dca020403d51f791ea1cfc38351f591f613e487e50b79dd242da859c8f10d9242ca8f9cee5017e027c03d51f18e0e23d2840c28f02b2420483e50579dce415a802cee5014601ea83ccee520f1418e0b19062a0732194433903920093fe67728083072a01ea7efc7231fbd3bf677e8ff8a3df43b43a651ed91fe0e847c851eb91ea0b447d94f999dce3e627d5cee71f5543667638ecb21b240a28f4c6cf042e2a4c54886070c0a443409c88ec9def123c77b8455070612c28f3c3d312ce0f5285fc0c91dca02841ca8231217d47966e88dc507a1478e1eb893107a1478647685d713163e6a8efc8f520c2253c16151dd91e207344a081ce9fc33f847485059a0b223ba7dcc82f1f71476e38588f4a3b33bb405e51d78d7e23ca8eac4d511fd474e26688fea3a3112447d51cf9de61d628e6c6c311e5)))) (q (q (ReplayFast.packedGroup 6 0x23c457893591eee2c345905413a4064c82910d2032441491e94392469e474eb49438f229eb3480c7ac503fa50e40fa913cf1b244d434e9a090d2a19f3c6c9a08f5d219e30a27b8d3411ee1483678d8f5d241a2e1a7b7d3411edd48d69a092349e2b3c6c78a54119e363dda864cf5d1e364322914cf1b245148667ae93411e36486463952079e363d74903520b9e363d74905521d9eba4d0478d921ca42b3d7478d9341242a3132a07cf5d1e36485a907cf1b1eba483aa06cf5d1e3648345c0540b9e363d747b24f6d9e363d747b64f759e363d747ba4f6b9e363d747b5522da45648b292ad20324a941569019054a44b480c91250d7a406435a866d2032199492e9d6924aa4934eb49244f5ba50e3d6a784d287194a3c22a04d3ad19a1501e9d68cd2a80b20148ad540391da049c01d9196a80305b48d553ff91ea0be48f54db1a25236c48ba53fd834e06ac76d5105a20a23d29fdc16f050d4fe60da81b71db54fde8b7895122c94fd673a8b72a7d323bc72a856f211942ce47890b30ac21b249f453f39fee202c47b93f186820f329f7c8f105aa067c89453eda426385c76f53eb91e2472c9f4c98d21254f9e47e849b0362416a799cb6505522d9a909c3e707de24227c1d341250e4eb49018b511cea3df45b7921117163e0c9098f6f1e66305c91c8c2b2082310491f8c53248e319c9248c7b249a323c92a8c9f1ffe3d6c9d58cd3206e337c9118cf11a0243329f2c8f505a2477a764c8ff09fa3b229f1ca930c0a2a42861c8f918b63a2c86153e18a0a05bc14053df9e3e18e413253dd903e4abc41f53db91ea06b49ecc2f722914f5e6808d031f4233a467653d58ede3b829e9c73122b94f4667c939719f54f3e47a82f90186452a9e6cf5d1e363db48358f65223e2c129e5d17112e645b29e4c8f505aa067c7e053c785c246529e2c087052209929e1c8f305ee4f060b790f8a77f0bdc7e053bd983e310c9ddcc272773302c60953b7987e302c93553b59ffe488c81b93aaa76721b422f88faa1ab3fdc8ab53a9893623f29d8c723011a23b2915cf1b24564ec458193af275243529d8cf1521a94ebe9ac8aeea75b23f4665920519993c6e55a8f1f156d480e90188fc9ebb3d749b088ed0ad23c6a943cca9194e4a1c40388eca757357c7c253a99eee48a29d3c19f0926120a9d2c571259d4e8e88f8af0a74323ec1a0939f892647429cec8af115646f29cdc8f90b421f9c85553998082367c8c8539790fe21f4770539587fa0ffc4844fb191ea030c7d8504b91ee0d0482553939fee202c1eb53918ae23c129c7c33907ba478a9c6ca93025a2a429c5c04d11ed4e263b48838a70f012c9c2c03923214e0e72e9142a7033b8495d876d1d961eaa989c8ed0bfe158c989937f931246d29bec6010c06242a989d31311d9409647a81ad05fe40929bdc8f1111218e47ed53798f4a3b0c3d1537791e6013447984a102de06ac7955375867a46ba7f2cfe511e54dce04b932ea6e323d416a819f1fa14c9e6288c6918f64c9a99ed33d0f554dbe1c28edea6db13ec26c532d91ea0bdc996536b8d8e3b829b4cced19f94d9e58b821116314d9688f8b052435430e6318f1d98ee322a7b5cf6b1e3a430a9b1c13b22d14d8678d8f131eb94d7e6098c26a6bb2c5c36c8b18a6b733e443f8cfaa37346e46d79194a6b32c5c1018b18a6af320c1f98c84a6ab336c676535391de02948a753519ef63da29a7cb170daa2c629a6c34109f20f5a9a5ce91212e3e527f8cc831fe232129a4c23b047a3b6a9a3c22f04623b6a9a2c09923b14d0e58b86cf16314d065e7877317a14a1e653928719514cfe31b8fd2a64f491493f9247193e49247ad9326a67b26143d4533b95262a4409c813d1dbd4ce68b58edca66b4cd447753379e2223c299ac2ff229d4cce633933198f6323a997c07d23354cb60d68fcea657124c8b24feb85f23faa994c6311db94c9e9268cd326424c9666f932399e23402990d255219a3ffc9118f7b206e3da27d8c8f505aa3ec298fc65f0cc63b7298ecb4516b14c6e2ae8edca63323b42b187a51cde39cc4c490829d4320e47508840a62f23d47e7894b22954c562ac8f04a627158c2ff9082a62323bc2fe85b1228d4c3e47f823309c64532984d30911f94c362b388890f454c2e47687ff0ace23b42d18731236d4c260d6849b20b54bc639192f0a60f14140b79114a60b0be48a74e6f9ce639bc8da530391da17f42ce8f9ea6034abc95d52ff8e364bf69688712a5f71fc43fe90309cdb20fc9578e6d1ce2458297cc283128a0a1297bcedd25b63c1297ad2a321f14bce38d92f18cc21c4a75bc1951d6d4bbe37492d1259e3fca976c8ff09fa409a975c141027e2422974c671033e44e2973c8ff09fa4032972c8bd11fe423c115909ca5c744e44ca91b2a5c3156c78252dfa10e0b3c8d952dd851e058c95252db8cde19b476e52d983363b6a96bc0a7014a450a96ace7d227a39cc95752d385ee0b22968c6690cce3b72967c55d1e094b3676d9089258d4b2e0ab92c982d646aa963c157031e46aa962c291013a0a0a743c8ed0e3a17f42ce87f91f3d39fe73f8e87228d4b0e466877110754b063339056a57f23b42cf85fd1f3d4af647687f50b3e17f43918f9ea577210441f876d0c6e3b8295cc83f1d8e20e295bc7ef0fee40c295ac82110463b72959c2050416) (q (ReplayFast.packedGroup 6 0x51ac818545f811a5184a34945f11e151f619a83d6a91f3c7c44488a71071523624d8f2aa8d71c7c442915aa50b1fcc9429482a917023481e5489a8e6377c28f84bb098612fc26384c5116223b43fc9489291623b4a4488f528d646ac7858ee70e3a1cac394825d1dfe52340b688fb0f923f2c434886b291e40e48458ed728fa23baa47c8ed0ab6420aa46d48d1dce49ec7e5548da3fa23caa3ed47d2739522e89691fd11e5522647a88ed21e63b9ca2f815711e1521e47d849523a1461e47d8495230d521622e886d11f551ce4579472a29f453c49b9150a59306a496454838ff61fcc8d254819e3e20daa3fc7730ee251d2a3ecf3123c551ce77394731f9551ee1e9896307a151e68ba8db1209d51de19a8edea8eb23e48d18929234d51ce4539472a0db23d4968906ca8e7392c7238ddf0a3e23d425f84c7098a12ec26188b128e623c496891b10f8251d2843ce4b1c8e421c47a547591f24ec48d3877328a951ce0cd815723563c2c3e488ab02da470479891e311de49948fe88f2a033013c80c54719e620d04a37c8fb238626448e0541591de512605283d29bbf377c3e088f8a8d723d40d4819b11e623c4391912c9bb723cc6ed945991ee23cc023849b20a636e48014fe1808a3f82a25c8bd103e5152879c72302ae23c26fdc71d0b4646da77fc08f1dfd37fe9cb8eeb1dbd51b60228edea10f1c6c96891b0a8ab20ec4c68840a8733bac1f68edea89b05ac8e854539e6250aa6efcddf08e2514ca26851f11ea144c28c84bb098612fc263943928aa23d4370908728ce23cc24d88f6a10f23c4843912d0e3a23b401d946ca10f23cc24d88f6a8ab515447a8dd904ba097c8438dff28c623cc458912ca8ab46ac0ab88f128aa37ec97190ed21e5515647b848b1e0150e647a943928a9518e2468f00a8ab3ebc47a94552356054c6f888f125c643b495254398dc250e47d7546d91ea23c4a32946922fa1b84a2082dd225a3c0424688f29bbf514ca26851f0a26146425d84c3097e131c6ef847528da23c4773946311ea1c8ca2f5463a8da23c477388ed28c623c4444944b1f5e3b9c47a94591bb23c7ca35899511623f2c971855d289250548b182231e0151ae773945ea8b346aca2c826f04bd518ea3188f51bb251ac45892e2a8c746aca31945ea8d743b413f545d850e24bc14152a991e6463c49090f8a897512ca1cc155235637ac12f544b91ea1b840af91ab1bde5124971546da8da512c47a86e107ba1c74a1c912d1f5e23cc94681692551512ea2588ed11ea00eca32944111ea1b8495488ed007637648bb945d11de23d4370946728d64b8aa25d44b28aa46aaa36c8f502ae46ac12f825d1bd637fc8438faf1e020874a368ee728bd51b68bb8da7116250f2a35d0ed218951a60ab82e104b9376e02790349bbf23d46ef916f0352066c6ed88f311e219c4a33825d0e4e517489d943b11dd519e47a86e10e3644b2a32c219043a3c02954c8f5289246cc38e92a92881377e6ef916ea8c7377c6ec88f528c21c6c3908db122ea37a47d7546185ce0972a1dd0ed2875514ea26851f11ea144c28c84bb098612fc263846b08c6514c478946128c637eca0a92e2a8c723d47808e2b289222c49715415a8923804a0a5449a1da43e439f943b11dd37ee37090f3051a37ec1305461a8a623c477388f51bb25184a2988f111ea1c6c3708dd92891518612e908728bf23d44588fcb0cd246c2a2ec8f523fa23cca2dc6611f994e2676e92832711516647a86e10e3644b4a2888f2a8af1fec3f991c8a8ab057c7d75453890a055c78082d9051a099aa1dc0a504fd51466ec91fca55300ec476544d8a3e144c28c84bb098612fc263944d08d6118c95488f5116251449d8943b28a6055c8d5543b811a23b4a1d8faea553147c47a88f1255202347ea5453890a23d46ec8f0104320b7c8bf803b11da1c741468262a8a340cc89690ed11e651440b490f8a8a307f494683f907ea41c2a27c3051e555116330915ea89344b48fe88f2a89b147c25d84c3097e131ca26851f11ea51249d888f103365112a24c8b1255202344768fbd225a159c2b491b111e623c40cb9448a89b0234476943b1f5d3f5647685671fa9512e0a98faea88b23c48439444a89307fc8ee5447a25a46cc8768fe8a88b055c6d854439e3e45daa20c71b0e4245f2a1fc0a522a150f6819912d21da3ea2a1dc8f528761b840aa91fd051e057c4798263235619c4a0a943ca87723d4a1c88f10e4646c48968f11287623caa1ed087227550ee0aa815d235550e647a819b02a646ac6f5815d11e644b438e872b04c550de0b0819b235550d679a8dc7229d50c6a188f292867425c76f543191de049404d911a9f2323fc11f8f90a85f2c5c58c8217285b087c76f542b882250a605283cca11717f48455427a25237bc8be54258ff21fb2a11c25d1be20982a10c12902562422a0fc15502c246aaa0ece1f1dbd506e39f92f29ff3028c7fc541980a623daa0bc19d22514e367b58f75271a29f2a0ad0ed050d46a647c91a912d64722993c8f907264eb627191c89ecb323c9248c9f249a3d6c92a94071ffe337c9d58cf1206e34048669222a42f23cc0b281fb231d4c867778ee0a407480c679925327ae4c829b0cf1b160623b49b08a69242e23cc83593a31ec94a1e9019287275a310c6298c3d264d3dde78d8b0511e6) (ReplayFast.packedGroup 6 0x49fcad4d11318dd569e477804f1e19569684788bf04b9568ea4293b31dbd481690288fcab4315c4970532d91ea4f6c49c932cab3f2c5c36d8b18ab3b39d45b7559b99ae336a6ffd3b31bfd471647d91bd134e47128afcc33186a3c3c9b7532b91fa4cac4a69068a397472c4c2915eab1b3e64ac6916aab333d7c06855979de23b82a0dc6e1283537fea428dfeab2b0be41428deb04fd4e7e47d939f092637b48c455938926114aac8d50b2845532604394c8ab1f0be413f539fa73e23eaac6c8fb1e164e7aac5cdd30509521e47d816f290d5626785945cab0f0a4c1468908ab0b02647fe558391ee456449190dcab031b8c3728edca0bf30cc82f8c34aaff23dc250957d809e455a7dbc8fb09423edaabdd53911fd55e647982f7035a3eeaabbd2a5051e4292abac8ed2a66260495f52299726542c5c8524ba49648a4ab98b0ca45348a45925573962e2c645828955160555c662483970f8a23e2ab7d283267155b631c87712ad720dc4d38838aad3423c45e91a4aacf23dc19a83d71c363f1aab2c6070c1a3b82a86d50d20b5558e1c288f6aac3423c25a9154aabf089c2149400aabb255c12d555b91e23c4c170917eaab336ac6d3917eaaaf383c709919eaaab387c70c919eaaa71fcc3fd94831c2e4722aa8c333235d3ede47d84fb1f6d553e3c89314a6571094995554d83464e1aaa5d48f1e4d552641d899b107d536610081fd1211533676f905d01165334a6794d923b1551e6338d0118f633c464794f728e555165788f7f11e22c8459193591fa32c0c90d505191ea41447e84feb9fd623d2aa1c3931e020f52969c22525a55506a6a953f991632348898c6f24dd54f647a82d120ea4182807c8f10d8e18d48af5419a832403c477553b811a0972a9cc3970f8223e2a9bc5690f4554d63b4930caa6723b42cf85fd21054f5645e92af27ba512c31a93d4aa63098ca97c92d04c954b60458edeaa57081c1078faeaa531814a4b552796ca0a945b3552591f2467c49691a2aa4713a477d552191ea418449d91489df3231477c522fa45e2d445ae551f8a3e41cc8e9551d917e20e2a8dd1b51d0246daa8cc2d12a2f08cc1645515847e4f3a9dfc8f5035a4efaa89ca7d14aa3daa7b8cc330f7230d2a31c49928c54bd647983df07b64a5c97a5407a062242c462883aa48f491ca034f099e12501a924cf0924913e067c08f709e2b3c54592524ba4522c9aa03d40724955446a038ce09ecf40fc6438c9c9edf3dbc9a08f671839543e7b78c18a8133dbc60b503fa07e50227adcca11eb5543687f88fcaa170b8c47882e70e6e23b281ad459206953be72994eea9e7362ca7953459b2e4d127c4c505013a3e246eb83d0a86f054ca1b54519bc251429d2c66327494fa672993e8a70f03049c353c78ab623b42ae855f278e23c275bceb711f94a6694c88f4a597063c96552a1a54223d2793cd831e4d53e61ae94f8a9bf0124a6f54a3a94623d2964c42925914fde9fb88fca23b1264180911ca5c74b8c47a4e1191f6384470e844aaa131b74316866722d53d3e77f8f4e9ea33bfc7a855078ee623941954f7fa44e3dfa88dc8ef0132446aa82d03120721cb47cf4e9191de3a4449d9150aa0723c42b388891fb5540621384291db553fe96d8712a9fb0b3483854fb884a23eaa7cc42726e953de64f8f5aa9eb01348c854f3a5224dd2a78d3791dc153be9578637107553b6318916aa9d70bdc0b48288a9d3232c8ad54e785a20982a72c0c901963b6aa71c771261953869239248a9bf03040c99384a9bb531ca618908a9b73db4a05906b26b22c0aa0cd4190ae623ca7fec8ef2236248c7fe54d99b8a372413054d799165356a048c9b207d534e58b821316315346098860511dd533e6e88dd704c153366e68dd304c1532e4768f9f1302420a9b5c6c926d552fea5f9110a993365c6ca8d8f20ba4d129ebcd971b2a2a4c548933b026223b49f188eea4a7335c66d8cf324a649547ff93ab206e488c9eb90cca98730cca618c34a98f30d4619838911ed53161c4838d1211530e1c688f6a4e749cc79154c18f8a0e4c47c4eb38f223acaa5fc04f11e552f647f914d12de4752a5dc8f3035a5232a5cc12d0c2623b29c6d38d14aa3dac53f8a7d27c6030c5338f74a71b23b45348a55271952de47782f9223552d60cc819d1db552ce70d8edea96309746e78262a95f2d645b753d391e2159c9e9518791f612548c28967230d52b64768a69271952ae8669325a80e4c927b2d04118a648fc633924718f63d92863d0c711e552a601d81ff03a93f5e45f88409fdb3fb47eb8908a68b3e549a2505d851e4172a53c4e309b152963e387cb1db9528e8a489391f9d528647d881f255e46eaa4fc22520f5527647b90dd12c6414a815d02b11dd526e4768731292d526617c829309e60294142529f884e4a7aa4bc8ed0ff2159c8da549585ce0b447e6cfcd11e9524e47882d522f9524623584631f513b566d98db723314a1610c821d1211517e050919aa91f02fc0608edaa8ff323c6808c9f19e23d6ca39d40719bd377e052947aa91352246ef84bb098a22bca39947f291e055c4785473a91251cc6ef8ee70a3e12ec26184bf098e13143e088f928be3b9c7e588b1210e23c40cd91ab250a3b9c7e5816d11f63c2c3c887c9114e23d43f68ff707a60f5c798939d1daa029447788092532))) (q (ReplayFast.packedGroup 6 0x3ffc81b9350a4773e2c85b5223a44640da75cc2f30509587ea8582cf236158eeb1d961eaae355c475c923aa7573ae49d5559b9d725444acd9202a9b758ec52a94daa07f55c4b1d8a55207d48a6ab88a552c7648a479193411eba3c6c90f8c989e5f55c475c8f2ea4a73ae49294f83aae23ae47c15287aae23ae4943536194aa58ec9b053cdac7629549e654139d72504a936d57124d9433eb1d8a552452433a906ca552c76483291ed57124794106ab89040a19329548645219aae22954b1d92292431481e52a963b240d482e52a963b24154876ab8963b14aa48a490e540f94aa503a907ca552c76483aa06ca552c765032a05ca552c76502a7b6ca551ed93dae52a8f6aa0d758ec835522dac7648b2915d63b24562cec5a74fff9d723ffa81bceb9206d59e6ab88c50acef58ec59c5675ac762cdab39d57118a559c63ff8569236d59be01f9190acdb422c2ef566b8132454290ad63b2ae2295460f9214a76b3ae491293b49c73568c7769396a9cf423cb2f91a8accf23e43b88f611d2b3a3c74a8838aca705b4a1d502791fe409c11a8f8aac8b141415c82bb11ee591447e8493056a031406396530f82416c893901306820abcb25927911f2222c1a0881f02da564c8d5886d1c4e3c7cb33883d211e22fcb2f877329ce46a471c83fd2b0d59a6b2f95a4accf564c8d5966590da598e78f9548acc33ebc47c5645ac8a23f2b2fc8bd011a23e2b2ed5a32315596e2829486acb358ec52a940f20d64ebca0556579e263c12b24cf7d242348447c0565391fe594c27c964911f15956ae287c1233d594e47f84f90726547ab28d08f0ee22102b27cdf1254959366ea8db72965592e2079136ac931f04a6091d2ac8f05bc95256458852109c83a564382a646aa883cb5f220d406680c88f6aa5743b415791b2a5674acca958f00ac834b6c39f87129f373e7c4c18f9aac7f23fc8aa915b1d5d58f615482a51dbd58ee596822d165d4fd65a88b5d27e958e661987b1186958de09a9150ac135064a4e54ada8e633c2763cec7295a582447f56359bea3ebab19cfaf234d58c64348840ac5f23d417c94e522954b660d192d8ac5b4204aff562ba412434a933c0a3072a499ab14c8f505f2539498b50479db641d47c59004ac4b1fe43c887ec9bdb37b46fc92a4abff417476f808b04c952b6a5695fe9f1f21a4a2a55ff9d963b1c47d88ed2bfe3f2c7478f8ea95b1f0447c808d14aa302c3e78ecb045a2cb476394ad11f63b1c47e822d1de23e3c4348f1f05a22104a2a888b11e24fbc01d86f12c4952b647a8b7b0dc23fcc59e8b512bfe39d491694ad2462489caec924b246a2ce45a48b5d16e62e24aed9409116234cc6849046ac4f0f5449a83d6ac4b41741324ecb9d7a3b2ca37562390161f748a15621a03e4b82b0fca55223e23c4a1793d729b558765b2829b16cd586e59e8e75168a52bab0cc2f9033e0b54061851f0591585e17093c49ecb4084a3750478f8223e47458c971a92396472a88fb208e339c66b886928de3af460f8c35247230ac6208f64ac2b222c8b6561389fa44527b2d5390f921f046248c6f18b63d92b08d05d2549583e80f930911ed3d4652a88ef14fa4f8c7b6525fa0ba0a227baca551eea52b2833cb4716b25672763cebb1d8e51ba822c4fd2089563e052958e9eab50246154ec191f21ffc2d190aaac13396447d8e552c124abca375609ac1208b447d8ebd0eea3b0475f88fd11625834b008e591cb6515441d8f1f1d1e3d54833863f24be3d42b06c4fd0726138c7df89772019582e05183ccac133b04378883aac0f1fe44765605874e0f5ab01c6dd0dbe3b727a8ce472bfe3d44b00c8f9134242aa7bacf751ed64f8c53f55ff8ab61e443fc87a8abfb1c8c89d55fb8a3e23d29d2c791274957e60d692d2a89b23ec9488341289957de78f8838a1c723d416788f50466438aafac1250262532aa0bc8f10072505a990c3ed0fc64c82af9cf130f5157c647681272b8d50a62829428abdf0d04282942aabdb23d438e912cabd723d4370912cabd30294aef55e79f022dbc5c255e587223b6aaf1cdf51dbd57866f1827eabbf0f344b583ce9f6723d41678fb2abbb430ca6a55479f5e4e3c1e9809b1dbd442678f9128a07f48a481f8f1b26823d7490f8c9c9f0348a47c04f2fa45248bc5af8f2f16e648d45c4923922124104a04923f18565384620924d18a6551ca0950d3a452434aaedd229221148ce9149232abb348a47975215a45248529bec8b526f9575e31b908aabab141404e83d0a6434c8476f55d387220cc48d755d1881604cc0914de99bd2379c8ba4fcf91ea0bdc7e755cf89b6137ca6c51d191f60d048fa8ded23a1573601d821f29253bee26f8efaab9723d428f932cab933e2c7df54b791de0294a5b55c791da00ec8c955c5872e1f1447c55c39fee4e4cadb94b2ab8323d433691f69d4f23f4212916ea573552495c8ea71dc137066df8dc104fd56fe0b78452ab7b36fc6e183ccab7737ac76f55b9a83215c479555b787ae372c1e655b589f2141c8aa55b3859e4b4a992c8ed0ffe159c8db523b982630b4ad8923718a648ec633923f18f65384647924d29ee4c94a0955b1985a4ef2ad7c7c111fd56b63e488feab571c7438951f984720e7c05091f8a757318c63e924529c2493492a8fff275640dc91190cd1a0233c4a3994f7191e) (q (ReplayFast.packedGroup 6 0x138c0468260aefb58ac868559b984e59dcb7e8c7b2b3549d666e8ced1a06433482a8fff1f0a5b547ac8cff19ae49d2bbdcc0b2ee155069389540aef34b6cb54577787263c041e956bbaeda5aeab8bcb3d168a3de4b8b577598fa323abb9cb1704362c62bb8d0d12cf2307c935511999fa4462bb7cb3d241639d4b15523d9b2e02647fd510da21a2c5a7b7ccf91bfe33eab40cb172d022c62b80cc632e0151366c48d852899552e6c48d8b2a9548ce9198f6eabb357647b75235a46648d27b9d5d924693ffe7ff8f729ef73ffc7bd5673ace648f2bb6d67318d159deb398c669e2b3c54b3b524ba49659daaedcb8b2bb559d65919674a43f487c4765047a692411aae1c80b2b85588eb1188eeaa3f547c47f5703844e5c0ab59d6b311fd47868f088ecad535aa447a5163a2c623c2791cf2311d9586611f9618acb7596c47d5671ace223b2b06d60d11fd59464459650a08b411447f55cdab9a23c2ad0c66f2b415456a8a88f4a9df395ca7753459b2a4d12bb5d205086d53a639994e89f373e6c47657698f224b828fcc0bf23f1574e19495d2a86f10a4a1b54519bc651427a5d4191e95434ea0c88eb0ae93d5e7988f56a407480c8615733ae665002904d20921a55d9e2ad85de9fc323bc0938fe0aecb15bc89e5763810247cab95ca9315225cac99d4f35808a04d479a5761a07246b4818575f91da40e4957859f1f3546be19791aeaebb3e5479a575baa160b548d856bf812a5afaad9c1912b655d660c9818f1db55036a0690d2ae03323c63b9700aeaf30ac620575581164762ba9c7290e3240c2b5cd4e1191e5ae2a74c80329d159ae47794d12cd55d4687682f922715d3e5b79210ada72d448334f819e3e0972906d20d1f0137ee6fd88ecaa4f5a9c93695272da55d3684084e329995d2e47a82cf04664522ba4c64724015086a109192ae8f48fc63d94e1191e53dcba2cce711f6335c7d09322ae8741ac7bc574191ea0be411f9316a413481c73a9208aa0b5414476573f8ae23a62b9ecced1a0233f49a8d0cd1eb24d42b9dd47319b633c46768d0119fa433488c57399e2644a2999d673266653da78ecf1d1eb557c6af88faeae6f45d448e9176ae6b029c8a34f779eee59d2aa2d5452ce959e661f9678a06f4a34a215711a0d65c4458c56f995262a44b7c933aa23341547ac8fff22323dcc81b8f84adcf1044b7357339e3e20fab98c2ff05915cbe0448edeadaf59ccb6b572d9dde457ab7dd6fb11dd5c46578971111e158eeb1d90d2a8bf020ca2f572b9de25592b94d17f1e3e20e28a7d14f11dd5abeb5788eeae4f299c4768af111e223bc53e93e329b5453e0528305229d5c96a888cf09e9b50647a65723859a0b22b1dd6db24115c165338af12e0a41ac778963aae43422c815571f89de3efab8ec8f3160a4d64905571baa263dd47d88a66ae332bc447888f3160a4d64b7a50eb91ea41d48754fb385f23ecab8bce7516dd5c5626384bb04b95c4e6418c8507d20fc44845711a0d6536c8f48b16ae1f00ec8bf559b991e318ca7b8c771e12535cacd570d9712576ab85ccf92b4633eab84cdb929655c1e5909674ae0b299c4768af111e241aca6d934321815b9e1cf96e6ae07055ca005701a9ee322ca3994d524a544368868b18ac170e7cb0556ff813a0a2aa79cf8b29e63b6ab7ecc3d2cf15bee1828f42adf33bbcab24f399e724abab7bd58725f15bd690d906aade708d411c8edaade30bc48b456ef9b92375ca3d56ed82b245fab75cf130f455ba66318c76a7ff23d406193feadcf02841e656e592ae0a02b71c169222951fe620923f2ce65384633924d18f651fab70c25f12820982b6fd06b168d5b7604e92f89e933cc47a456dba0d63df2b6ccfaf21453dc66198c351ee21ed44855321990632149ab9320adaf48f494356d5a23240dab69cf3322bd5b4660a8c26a6431f9c99056cf9efa58aab66cc772d9730f4b3c8c62ad9330cc1c28c34a76f4edcb3c56c79baa0f52a09cb17163250bc7769680a8ff51fca0956b7a8e634d4b5b56c598ee535a851c3d707a60cd485156c3970a3e02b60d06b168e2d62b5fc07f233550761eb95b728395af60529594ad7731ec922927f29c25ae6a7b924d28e65ade6788d01219a4ed27a2d4191e895ad619d91aeaacf559c76f56b389de137484e520fa41e434a991d24d28e64c8ca0956b199f238e467d51638d8e18d48b1520398ca31dca9f9203191548ee91d8edaad5f02948a756adad4a49bab55c0c305a244c2aa7c56d2a9d5aa639f9105133244eab53cc0b24295a96935926cad47453c47756a1a5ba4292b4fcef1211547862b085ff23c15a5e8209696ad3b23d4b0195ecad370bbc1659148a1571dc48555699845a08fc8d85697a47e5382b45cb032d1623cab4ad0971ff55a2ea07968aad1303a4b445693a0ba0a0ab48c8f5044a4f6a9a8d05522324d42b47d3571dbe5a3664183ed19095a2e83593a329b54ede60f8c15184e4edab44c0e5225150e66418c8526ae50e47f8564382be590ab43ce531cae18dc9ee56858ede58c2b41d58725495a0636786d51dc1557e0ab955eacff15c476e563d96ca58f45b3567d82ae46aab3dceed1dc1487ea6590830ad244a278dcf1b11e959be6cf966e9e370b3417691489ebb5394477534199060fa46424f238ab646da914d2732452480e7458c58a6a3) (ReplayFast.packedGroup 6 0x1a62c5cc0a7014a426ac5bca69241162d6673884919d162ce47881ff00765ca2c58c8fd032a1234c57c48522d93ade47e84271d6d62b680f87a8a81b2d44a065737ae6e23c2c55c8f722ce25a47e358a9884a23f2c53c7c311f161361c59182a6cf360c7c3919b810a466aa17cb17163250bc478911f11e64d9cc26511582c64452c52c509014a425ac51d53907ba51d2c50cfaf28e9627e0ff80471fcd627647f851f261d4f3e47a82d1044a4f3ac4dcb3d16a239d490c56cf967a2d4473a96ceb1333dd49138b0d2e0e486c8359717167a482c73a9210b12f4fe4b5558958aca4faac49c4f906825b9c893589191125f4ac47c4fb1f7d623696897f2b117104479d50f582de43d2992c59b264960be3da982eb1131cfc97858198f8a1f04c0c536f871e4dbac43d6ef05095afe76d96f3291e5afac42c7232361566e8af959ab107207c47d5881845a0894836587fa08248fac3ec22b25f161ee3e091ecb0f318bc4118838b0ef08ac278829305095fe66c48d8d08665fe2c3ac1631dbd61b6c3687c111fd6076a6c90f8b0db61b44bb981cb0e741741c39586b0e3065494681f8b0df553476d586db0da1f0447f586db03a109476488fab03b1dc43e0981c9d9322243f9877121de1f043e192b51d9161aea1a9034b0d318bc759583ba5a260eac33c63510d642b2764c7c50ee23b22bd1d6fd2f465b24787963d2c5561961829122b0c713dc20c9136b0c3159cc1d585ba8224d94b838f7530b62c32aaed50b2ab9617e77f8feea9c71ffca71556d919a55b2c2ed2af107e5a1480a556d911255b2c2dcb05202229a2c2cc5032c95615e89e8e7d1e715f96477966b2fc9614e2829852b0ab09c413c8262b0a70d04adf58518e4646c2c27d7f51db601347dd584d84123b7ab5ccc132b6230b4b3b923718f659cc92296b8aabb5574a3050ef8f2243bac25c9092b0e0b6c130584988be5f228a9cdf304b55646ac89152a3b71c8c8ed5847a912449abf8c8ef009e1c6cbf896fab08b5bbc76f5843835a454ac20c3051f755fd60d897f4b07f0a9c1518edeb07b058c145583b8c5e4572c1cc235259560de9b29835a75e5c1a8e8c8fb09f24742c19c8ef009e0c14bfd51a182564682c18cd09219960be3dc890aa4c7498c934582d9e6e3b82c15c04d293960a6759930cb04f18d484558259c1e385486e58239112606ac10c4f51211607e47d84f927413b26444981b0c5e44cc764581b93421f0c7b08eb321dd51367fb849b289960763e187c5303a22244d087c30f8a1fac3d1855d1ec218bcc0d581d9e2e3acc3c8862f3035513647d944d1e75606e86d9819256a44cac0cc22b09fa3efa79cc86510ce3ce2c0bc2e1038e0972c0ac4f52c95604ea0c804f22856046051947ab01f08d411c9126b01b08aca5e91ff02d247f412992a4a6675d14a049332b0172334bce580989f605bc13f580789f656fa9fdc4fb27f5601638d96032361513647d804d008e13e41a0944d23a241bc7c595c2a95f2d14a5796c2a5d745149759168a6cb3dfcb8393652ce9600e5a38f791f055fde6cc97f6ab9313f4ae4575d91de42ecbae580191f613e4a26558591de0494ac257ff9c1e38548b357fd9c1e3854ac157fb91de1044b5757f989364f9cbfa905aae7731bc901927f29aa3d6cb9d57f79c2e428a8f0c8ed0e464af48f092aeafeb06a476d57f38dc21c6c8d857f1857646c2bf7c71d23615fb65b795daafd709241298fbeae3f1374b8f564dac9a479abc1d4092f054cce6159332aae33164bf4cc2b246e41046098c27250e5fa4ab88c33186a3bbc3dd8ff0afd330ac91b9041182655c4613935722be4a1abf3c8ed0ac617fc8da57e5826a3b7abeccf752fb15f8e847909caf9f23b43ff97ceafc3542c8da57df8ac646d287fd0ff11f95f7620494d8afb73104b395229a43248a2beccf7f2e0d3bce7b88ef329b95f5e28f87c111fd5f5644597d38ee21e8abe8d4192ed14dc60619370af9f3c8c7b057cda0e6404abe5c66f1ec15b5e6158c272dad5f268af8eed20bd5b5ead896d6af8f3ad476e570199ae59dc63d924329c25c027c2d3472a795c464778a7d2e213ffe7ff8f84af8b13f47c584d8af8708b437091d2af83156c95a520d96a24832bdfc2151dbd5ef61c9930eaf7722044328840af73055c8fe57b78e323e7ab9fc8f30e7e5cfabdad50f18555ece01d91dca6673104999572dae5a417a8f9c24323e53bee1748efaaf6341cc91d57afa062242c440883ca6734b6c99c5387a70e47e476d57ad833659f2bd5ce7511e25b0c9088b7b1efa44bcb935263a4c6205abafc8ed2ea65d7abd4c88b2179557e0cd955eaf4f138c800c39320015e96b0f825caf4730546059770af4359dcba3579f8c625522a24c4fd28915e7676e92b50c6220e2bcdc8f5033e438c49d974aaf33423c45e94bcaf2f08cc80456e389fa0904b714f698c5645aa897c2cf225d3dee7bd8f68af2b23d4370871d22595e4e27e960aa25f5394897579184660b3cb98d4e52e6140261c99008af1f39d4578941124962cf45a48b5116ba2dcc58688f12e1a576c5bd961b059e59d490d8f6b271a44c453e578d89f2409c7c6578b9526559454857898ab63b726fdc8ed0ffe156c6fd578792ea4532bc2cf6b24355e0e6159781988259da9ecc8f503224f62acdcc2b188259cc91f959aaeff))))) (q (q (q (ReplayFast.packedGroup 6 0x1044a2f98d32fed63ce28f98f311e623d437088ef2b8249947e557f7a91261bac79d46731e61dcc28f88f50dc263a426284bb097e131c28989772fee1f243e088af0f9e1f4447c94df11de639cc7588f9093606548b788f50dc223bcc7384851116547478f86311dba3acc77187ed23ca47f4a3d8dbb290563ae24d8195098a12fc26385130a3263bc4a298eb28f60f849599489231e449c1b883732b7a3c9ac75c0a3013a611ac77d8e309360654bad96d91f5e0dcca3d91230146449a6ddcdbb1db5537e20894deafef1f24bfb586fa24e61baaf5c16330e15fde457946731e6147c26284bf098e25dcbfb8ff7093606543b988f50dc24a6440688092bd6542c38f98ef11ea1c6ca8581950ee663ac01d81ff22fa22fcc5957f7b066519aa6fd8e9098a12fc26398d328be522489394deb1df07ec8e89031117e5524420888b31dd62ce44598b2b1d73fdcb6c87c111f157ae24d819511ea1b84af591b331d643b4bfb975b1dbe5bbcb6e575b83f65d6aa33d8f30ee6147c47a86e131d2131425f84c712ee23b4bca97ef0e3a23cc819819521da519c45787c90ff263d480f835f0fda3fdc7c9851f11ea1b8438e903321da5e54479849b098a12fc2898519009e48eca3e98129f2723bcc7585e5236a397c7e58ee7224e3e4c05198f107a563d624d819522de222cbd498f4a8fb42ec89551c9a17a63d6a8e86311f95519e3e088f8b1e763cca3398f331ea63cc3fd84c509761fcc04691c8b1eb1fe447654678fe623e2c79c8f7098a12ec25f84c70a3e1f043e488f931e623bc20898d32912519c3e088f9097e1f2426298f311de23dc20898d32912147c0ca849b009e63d44769813251a4a5ca3e546791e65e54476947528be449ca3358f591f263a426284bb098e51d4a6f835f284163ce3e088f90fa21f3c47b851f11ea1b8426284bb098e144c28c98e711e60654c79901f08d21fb4c7a947507c24acca44957d224e4b4404191a931ee038c7fc58f7a2fa039c7fc58f591e6126c0ca88f511f21b84476871d206639dcc7585e51f3e3bfc8d392b32eb63ebac79c51f0f9e23d437087d131ce23cc47b897721b6147c3e788f50dc21f44c7387c1114e22bc47b84c50976144c4bb98f328ea23cc24d819511f245bc24291e4b1e7639c479849b032a23d4743931322de222c9804fd781ea03dc8be575b82c643e2abec7cf0fa2639c479849b032a1f0447c91f121da43e4c7198f182c63eba8f2c8f309360654c7192f591e64bd47d7532f812a4cba91dc09b014248ea9a5d34b11dd5086263945f07c248eaa33d8e9098e147cbca88ed28be4b6447a86e10a2614641f083df2912523c76d80392cde3ebc89694672a161214a10545f8142552aa6fd48f29be517c76d523ba9123b6ac74c97731d248eac77cf1f0c7245d291dcd8d1b0e362c91d88f6b1d3147cc7487c111f2131425d84bf0a2614644bb98ef31d21f0447c83291c06147c77484c5097e0eac8f288f6b1df63bc47c83e111ee1f2404e947ab1df23dc7028e030ee623d43708ee931de0ca47028e030ee63ba41d288f50dc263c4abe879111ee22fcbad88f520163f2abadc8f3032a126cc7687d12f3955f6abe912d2f2a5d6aabec8f7273e638c76f58f191ee23d437098f111ee126cabe88ef1fae521ac78c8f30f9250ac47787d131cd63bea4198ef0f92478ac77c8ef27261fb445787d10f22639c76e88f30c62065424d98ed2a394d169a28297053a2422b75c6e11dba4a0c3189338aeb7542c47688f711f64e7c2498edf1daa00ec86e8da923313f5e1ed83df11ea1b8494c819531da4a3445f881f1fae5474318863922de5d6c24290710ff24adc4768745101a3bf416e91390d6662cc97a8edeaeb71e8c7e5855b1cbe23b4bad96eaa5eb058c97a557d91ee1044abe56ebadd65ca2c76c88b22dd3f5e7eb888b22dd604e47a86e10e3a50f28f2c8f50dc247943e491e2a3cb23bc3e4939323ca51ec05387d131ce23cc0ca928d09363f9c02398131dbe43b40b190f8b1cf639c47a58ebabd6638ac74c7c111f2131425d84bf098e147c4bb98e9011a23b4c7587731c060ca41d598e111de1f248f158eb9b1a361c6c58977247623dac70c8f70ff24e4c3f69625115e22c44538fcb2b8223cc0ca849b1cf2222c41c8e8d2c3e4204c7194ccb1cb43b402390631dbd63a63e084bb098e147c289851912ee63a4b7088f91c06381419488f731ca23bcc7082911dbe104402291571f8e122cc3958e99b1a361c6c5923b11ed639e96d91f6b1cb22c4b70905d31c657049328fcab1c723cc0ca849b313d638614796e0a84f23dc0229427071661caa13d0530916561aa33c8f50dc244b4a33950b284d637e16c8262b1bb43fc249849b237a191c47958db8c8e4ce2c47d88f11fd60663e0981911fd6366479849b009e6192a5fd1b3225a52fac6bc431216d37466e88dc507a537566ea8dc707a553d69fe94f4b03b23cc0c8981cb06f489c4798b05161a60dac6acf0b04fd634e6ca8d8f01363ebc1e956c791de026cb638e90b1a323b42d187f51f3d373e6eb8dcf234d58161d19604b19f4b3c76e58cd87c2026c09291d8b197506479d58c9868256dac63cf1f2a163c4c3419128b18b3dd49138b0d2e0e5b4ac61cdf32315630647d833f084e596ac5fcd01276b43349da58bd8f8223fac5dc5671112) (ReplayFast.packedGroup 6 0x3acc3c892830f821e3c7f9901f1f4262cc75398e131e6622a8e8d1d12a8e23bcc7390db11e5549e47d8ce71f4262cca9394531cf223d47f980a531be51eaa93ce8b18de2cf447a87910f1e3fcc8368af12822492c5a48a671eea55149fa922d245e2decb8692331a12307c47b8c9711de29f4b9393e331ce5c5c4798b052d864d64bb7950f1816335c60a93b724d630acad8976d246e59cc63d924129c24934b9d8b512a4d551e47b841131160114aa358e199ae325c7458c5b16f62cf447a87910f1e3fcc8368af12822492c5a48a671eea55149fa970d18165024916922f2466307c6159237208248fca708eb31a1223dc4778a7d2e4e4f8cc73971711e62c14b6193592ede4ef49db926b2cee430c63d94d5191e336ca7b9473249e33cc68090cd20aa3ffcb6a8f5919fa49dc939926f24da30d4b64879331be6382a29d45331b963ce773804b009e63cc76d58b3a5b20654c79c08511e65e94c6d58df87b60f7c242907123ca561cc6d8f1f31bd5e9678f8e8d2f495b76a3384c5097612fc263851f11ea14643e087c90f9e1f4445888f92dba1dccc7988ef31ce62cc47981952892147c3e788b10fa263cc47798e711e6131c26287c90f8223e4b6e8773114e22bcc74851312ee1fe43f688f71fee20344048dd107c24a5ca44957d289a23bc47b87c111f24a5c1ed8809101a1fe445388b1115e0f041a088fb287a3b6c9b3929d01d6100c0669257080d5136a2684bf2c15513676d9127287a51326e8c4bf098a23e4b8a88f309363fdc0ca98e90976469c6e8808529124a3476d938b1fcd5126476808d2efe628ca3a94231b9e0f7c1ed92971dbe00ec47b849b2afa011c9688fa923ba37f4838543d91ea126c0ca8ee327163f2ca1e8e8d2ea65522b8ac3dd066a4e4ac79d6dd0ee61f243e088f9098a63cc3fc87ed1fee5c541ee9448ae2b12fc3e088f9098a1f24b6e877331e61fe428f88f50fda3fdcc6994890fa222c43e7906d28ce63a425d84c70a265c54a8582e112824b7c89690ed11e60654946949111e64a340ca82d911f2093c8d39463218a56eaa48d6e11dfe02148db8edb0ad20124a489176ae2b1f0447c96dd0ee663cc3fc87ed1fee519c26397152e9a12fc3e088f9098a1f24c69948931d2021476d8ee325b21f4428f88b10f9e41b445784c70a2614646cf803f2b125194a245589a2fe477478f8251090a11a48c8958911e6524417a81072eed5c563e087c92dba1dccc7987d10a3e23d445887cf20da12fc47c84c50ff21fb47fb98d329125c5447c946731d2131425d84c70a26146404691f928ea5084a479423264e4b641ef83db1f5e4a14b3784691fad5c56a3384bb098e144c28c96e12e2a508c99391a71e3e3b7c7109465203a11d40ca847111e64b6c974943b2b0e3c2cab7855b1e0a23dc1c59608a03b3b7c7fb851f11ea41b43fc98e9098a12fc28985190806101480e923b090a561a91dd1dd1b4e367c6d7923b079a444489c92db11e66104c718f48ab7756ec954558991ea562499c58f38f8223e4a3384c50976131c47682e1011a5dfcc5194231b9e63cab6ec8f72dba23bcafb888b22565b7447795f71112222c25f87c111f213143e4841131a6229c457946731d212ec26385130a32611c78f81592a92587c96c84752dce0284042833528f65b8476f83db284d587e28f88f52dba23bcafb8889111612fc3e088f9098a1f2420898d3291222c4457946731d212ec26385130a3225dcb0f923b1db651ec1e69097010a0f7c1ed8faf06825b84942804511f647744368daf22a2509c6fe846f309a3c02c23c4bf0f8223e426287c90822634ca44946731d212ec263825d04c6611c04292d91db636c48ba804b1bea559a895c51f11ea63a43e484bf0f8223e426284111162144c28c89772a164b7c89690ed11e6065424d804f225645bab94d1f930dd587e3e887cf1dc60d7c7e598ed2a6f126c24988f331b623eaafbc4bf0f8223e426287c90822634ca4488a711621f443e788af28ce63a425d84c70a3e57dc6dd88ed0ff241b441c95372c3e3a3485e8fcaaa6f097413198472a6e02144a684631db61e8c3d5804b0ad25ca48298df526dd44aea1e90bb06be48ec89555379b7623b412e808525b254dc89456dd91ee5b7428f87cf11621f44c7388f3032a23d43e487c111f2229c4579467098a12ec25f84c72bee21046dd88ed0ff223dc3f68ff723ea542c73b92dd31de3c9a8fac809101a3fdc47b84c70976519c3e088f91b7623b428f87cf11621f44c7388f3032a63a447a897704ba52c40429489224e3b6ca26804d2ea639dc81a56dd9116147c3e788b10fa2639c479888928ce23d426384bf098a1f243e088f9316641fc4428881032a229c45784bb12ee126cc7698471e3e055caa49127010a5b84b7796dd0a3e1f3c45887d131ce23cc24d88f50f921f0447c8977101a20248fa873b23661c64c7588ecadbb1fb43fc955311da4a34bd9d7b31dbd47d6485903110f647d2c23c4bb098e0974a588085308d62ce47982e125be23b487692dd0ff223dc3f698e31fee5b62793d4592db136ee170953aa8cf519c47b54dfa03e1fb2bfbc6392a39508691d84c5097612fc263945f28423b6c1e994891fee02243f68f170ff64692a33c7c928cd63ce7ca98e929123b7ca4795c6a8cf1f04a3398e9098a12fc26388f931e6)) (q (ReplayFast.packedGroup 6 0x5e8c47b5851b0a223d2ae4d5c911fd5e36bc688feaf6f5edc476566f8e4659bac52c8d33149627ec4f88f2aeb75d6c47958538942614ac45d88b11ed5fe6bfc88fcafe75fcc47a5865b0ca23cab8fd71f11fd476e8ed88f4afdf5fbc47a57cb8cda5f2a77dc3ff1df55e5ebcb88fea013402447f57b9844e5ee28fad0ff1131559e21782412801406e47f901b23a54a7694e88f4a3e70e6c8f952a9a03e4aa2c72c66d31c94cbe05f932eb19b0224c6658d7873a635abb1c2292ec555361af954caa4f549cc1b5365a6ca5512a13c8f5047e3c6ab0fcd931b1e50bac23cd991b2a50ba895d08924bd57de479837106de0cd4946918eaf6f1804bdb521f9f3e542c90f565fa11e22fcb2f94689b5b140c27994d8a60b02949825159a2b236b48ab4f4991fa416c4a69164a51f4a3c47858418c565522af0c81f117e4c026e8c7231ba1444644388b92221471e44991c69bcb3794af0537d91724df2b7ac77122655a2eb4596f4abc743e492b95e29f8f23dc7e3892522b1444639a915a9f031dcc1d48f81107148ee47b8195203e126c82d560991ea60169689804a297542c391914aa5d33c7c3188262a03b190431593389c4336cc8bf51bb91f6191cc6d88332375461647d9189128e4612a91c4872a453f5e1fd94d8acdf542cb4854218dde1bac7cd4dcb9bae372c1404ebb9d76210284cc8ef0ae24262bbbc19511e1562637088bf22a9367e0238fa8ab7723c431693d2aaa30ca4aa850c5a5c25064a5d88f6a8c723cc0d6849b05ee61d2a48c22b2b0e098ac79d8f311f561d67f390f9008e61d2b05c773233d495e87c8dab1e554a7689d8999227146064a49180a6cf1c748da8f9f0ac61674957543d87c24692a26c22d0dc241f2abed423051e4f7c8994ed591ee011c76a98aab06f60dcaa250b391e21c8c33090b29ba323c4330900ea89361b447b58dd91ea1b848439804b1bf54e43e09524a3e7020c8f9545391de10448a855478c7222fc41f53fd9db64ff402681f8a5533cc48ab58f3866e3edab67c08b2dc149de63e924529c2493492a8fff244643346808cf128e653dcc0bce8b191d3eae3178faaab6306548b658e1a11e138c8aa5537844a0b3c84054039b1a361c7c584fd07995afe44591709b773fdc3f65595ab2a3b7aa93d707223e5512aa5c19f0ce223d2b6ec4310866132c87556f5960623cc4788aef223e5bd2ac8d12720d154ee16884e3046654eabaec23309c6508abf8d3a51f723b72a47c8ed0ff24c4abfec22d047e3e92c74c8f709260cf48ab545da226316a817d05d1dbe40bc6f3945cb1cb1b9c7cc58a3b18a5b0a77aceff011a3f52a2fc16321f237d495253b1814a4be2c1ec28f3079405ea8d936aa91346e47d75885b0da23daa33d46711e2131425d84bf098e147c47a87c1115e1f3c3e888b1114e4b44c4288ed2912639c477901725c61c6c47c93b128c23c7ca2f943b1e16376499c8ee31db64a84c6b88f6a02f147c45887cf0fa223d4a3388f125a246c2950c773111220e2a44c51f11ea519c47888b10f9e1f44968988511da1f0447c88f3011a1f2426284bb097e131c47b849b291223cc47b849b0a3e23d4a3388f111621f3c3e892d1310a23b43e088f9011a229c45784bb097e131c289851912ee46c495091f12fe6405c39294612efe436c78f82910f8223e404694230e8a23dcaa48889256e40c441c8ef510121dccac387ed3146407ca6698e531d15226477804f0822517cc699489224e5ff48ab833b291e5fc4bfa8edb2eba4e6487695911dbd63a61c5949ca09f36e48275467a8ce63a426284bb097e131c28f88f50a2614644bb96dd0f221e3c47b903d0f82552c3e89526aa9723b4534954b11da36ec78f82e1011a508ca3487910f1e3fcc47b901f23a25534a478ee52d7e500c9418eb31dbe54dcbfe554b91de552c1708cd7192e23d43e48e8b18de1f0462d88f7011a508cbbf96ef22be307c59e8f75244e492c5a4901f0f1e1e447f998e12b620b84c0b825d037645baad8d54527ea48b49178b7b2e1a48cc91c9041247e53846848fa10fa2639cb8c971718165b0ca048c132b62309cb3b96fd18f6430c93f94d529ee336ca888cf3249e340486690551ffe5b547ac8cfd24ee49cc937926d2d9e49aaaa5c7d111ea23bc7f998e721b623cac70c08d09160a34ac38f0107fa4692bfed7fd28ea386c7099582b1670e04ac351d1811a51a4c3755278a3e23d481e96dd0f221e3c7f988f728ce63a426284bb097e131c289851912ee3acc773952723a2131ca33903d12ee147c28c8513097e12ec26298e92dba549c1708cd7011a508c3c888f50f1e3fcc75997a52efe36ec59e922d20da2bc4a08924b169248bc94187c118b6342460f88f716f6325c7d098b331b623cc582935909362c3473c8c0b2e0e06fc7b993f52e1a502461592372082638428f88f5098e12eca338ff3011a5e94c6d88f3093663a4c598ee730de552cc7992a904f6400ac70ca7d0f923dac63796ef2e323a2c8af9717247e3104b6194e12cee304c63d8c27191e5bf4a7b90c328e653549278cdb19e6340486690551ffe5b547ac8cfd24ee49cc937926d2d9e49aa8e8d1d12ec661ba8e8c8ef31ce436c47955279d661e4494188f50f1e3fcc47b87c91156549c47a87c90f221e3c7f988f7203e124c8e888f50f9223dc1a0849318de) (q (ReplayFast.packedGroup 6 0x3b9c7d597491ed2191c74588f115e22cf4a9b8ec5273a486c9fa8b452f9221a46998b512f1e48d45ac961b28123e0cb5c906b2826574c83a97aab34f3ce43f654df91f6591424988ed20b61fe4a6f59a590d619147624eab903e1db479b96311e3e5692b90c0a72e413ce63e7881f11e60ad415787f90fde1fdc4cf88ed01861f4447792db0e7e3bf49c190311e7239f42b88ff31f961c4c3238eab23994e0e477873f28de3b14284864721623b749c192f6b3475434ccf88f305720ad480f835d0fa21f3c3f692db0ff223b4061907511de3b9c97b8edd2e7e1574785967d11e1543640f999f11e60aec15c82b52a1a225480f835d0fa21f3c3f687f90fee23b4061907511de3b9c39f92f71dba1e742ae8e5d11e239f4b2f8f3910815d9615d82b523d93ce647792af1e725d92b09c2b52c265392cd0c33b2bbd667e15d82b5333e61ec47c599f91fa23dc15d930906ba126cb07999f11e25ef415787cf0fa21fb496887f911da030c83a88ef1dce3f2cc6793a52832448abded7bd11fd667e47b82b5057665fc47e960726114dbe38a936ea03723fc7c8896f2035667628484fd22a9666e0b181fb1fd1666614892a4ac6b58d4b2a53339a664054999580db01a23faccbc16b21f206fc8d5599582d24a4c0df90f8b32757842fe9952b31323f4cc4849b02d26492cc8d61323fd663e3c89390a61f1ef498788f8b23f011c0ff81f8b01305bc92b93fb30123724c8f4df19be237d48ba59538e3a654ac2ad67d02ae6152987c7c90f9a4c3acc1d98311e545768ae88f0b31b3c2c1018fe8b31723ccc6c99269cab396472a93011116404acc4d01311fa649c24d91ab31b263ec78f90f3037e540acc3c8f3009e6616479816b33071284795598191fe13ec80d597f82d24b1a8d7c329235d65f6c6c94e49ed3190c7b44dd19ba223c2cbdc2030db223c2cbbd4191e161ad4a5d5979b2f21f24cbb59798f7a23e2cbbc8fd056a5832af1d4b12bc6098acbac76d1dc165ce94688f0b2e329f4477965931125c9acb7cde31e5537be6f782651bd637d47f4596d91ee307c8af9238aeaf23dc60f915f2ead592673a9648b2d721044c7883cb2d326943f659678c721a62cb2c7f93271501e78f9406b2c7481c73a92109b9723cc7f48dcb251965864459300abaf2334b4295d721593ed61478fb4b2bf4d64c4c595d96a2419acadd68b2c9165662849560b2af578c9524e0b9c16369476d59558a1251eaca9c59d1f3565462ce8ee0b29f23c496893d3911218e49e9563791de010cb1b5147814e422c8a3594d91fe0aec15a84f92982474ab27c1632c9d652e95998749bdf37bc6f38fe8b29323cc0ff8d9eb28f36c48948faf1b3a3b6c6e18dbf28f556ee47886672b7545762b3915cad3f5a7c76f536f8e761c4a8f8d0ed05ee47c2b2ccb0511e623b453393e32cb14cde7a4933720b54ab60d692ad11e95b1e47784112d8e4dbcc555053808a0e3c829543d91f20224a1e59459dbe4a3401d94929ce739cc77059438c72640aca0c2d705915cbea3a840b07fa46848d28e152e5d63763e787d111ea4b44c6e561382d2584ac9fc7d10f9e4b42c46d88d11e962fe678924f317d3f066e08fc0b27b23e462d8e8b2d7164ee28f92e2b2733acc3f65057818623bc78f917f0c72415c9d28f611f9623e4a9d88feaa470ffca91593791e64a5c7f455f3abe61eac445928eb26b0e4c7d783d8b2671cfc8768f42af3723d428f979a9feb13e47fa59319dba3c7c4119338b25f23f480f916f092623dac48c55d31214dee478856726f564b67238eb3259d64ae80f92ce9dfb225477e592991e615bc3648f96a38f1edc36991c6b24f23f489393089bb7376c47b592591fa449c82d4fe991e643e44928fe8acf74d74b3d942eb247146cc0a592186720f741e8591fabc6059476f55b19082515444595b111e15abe17c96aeb23b3c7ca9d591b9116404a999d5db266564667738fcaac67508cb19575d811a5d72c8bc4e929b1645644497f6ab2b423caa45489a9124692c52c509314a634caca5913814a497ac88c7c111fd55fe47b8411068255fac87c7f32fa540565a890669d874abca2a93dd1d864052c86cf1f2cd1642e6e392f8adcb5b9413f5909a9aa4ffe7458c8aa59f19a49675607a03e449c3f692672c0d5d5604e9754a79f23d49e7895127fd5e1e47f97872139641e15a82ab04c1641647784fd014a0c1484b91511baa3b7ac81c8f125a24572a8bc2cf2a2d4f9e47e835f27cd456e3ff88c7110a1ca48ad590191fa12542129172b1ff1b8438e92a6b1fb23f4214905ab1f70c1402781f8b1f3393c7268f1f2add5706ae08fca9ff316647cd53c191e612549e058f79f9623fac78d127293960862779820b02713f4851547d91f60d0493c4f938482090c89358f59b2e363c11290a6ad173dd4b4553c5844a0b449e253cda79a536c47856619b2a363ca9c87c12cc251eac75d12d236246cc47990ed009e3cac788819711e13c9e2b387230bbd4bde76e857125ed6316a85871d20c146ee72491ba9e2b3c5458b924b28222bc4577895316315e9647988f1032e19ca862d5a12189606ec0d88f89f030eac7c05875b0ea23cac67ceb3319d636e72498da9d1f3a3cbd257e58c0a5f92c27d84f11e55e460c89790a25f0894897540ba8166312a7acd8729e9628ea0598a2af47) (ReplayFast.packedGroup 6 0x3b146f592af052a3bb482c915f2196427c35491cf192e29f47b5922714ce23bc47693e32192549c9258b4b27ea48ac9178fa10df61c74cb88b3d168e3de46058f82a39f473c97d8f9ea387470c8e28869211640ac3e7967e9cff632c47f82af056a537c9ce96b911da23bc39f8893132239fc2848f19014e37949be902d227a1ae4865909e9e33224c477873f2056426c81686af0e5222a43894e7fad722644c658ce729be4e744768a7d1ed6489c925922b14ce23bc9f190c92a4e2d2c917873f27d23e84902997918de335c8e0886b10d24abc8468e7f0d722d449fa8b672d16419caed92331a6623fc6848c970f82562459e8f7d2422543c605993ca19705e48658f1908725dac6c58d87019d4df639487d10f9e22a4b2058cba73a23bcb5c88ff1dfa0abc15a94df11da23dc9029979087a10fc22098cb11fe10fc32398d5014e42647e558cbb196214c44988ff0f8223e4477873f0f9e1fe4b1283971fe61fb43e88fa5203e590445a88b926fa1c64485902b227a029c86f947b0f6a46b2c65c8fd29be0abc15a939d2d7223b447b82bb087a10fcb25842908861104477873f27d2481415c827f1b824a9405398b91c1640acc65916d21be17f4204888b1c524abc4318dd111164a1a6e8d08b1ba2121cac351ad87c646b2943c76d11462102b5cd39d11fa537ccbc8c6f05760ae415a82af05565ae447f8433086241d464b88fd11fe109469a92052cb25b4eb0688f8acb323f447988f7093629f47b59227249660dc5a588ef2cb22d1c88388ed27c6299c915922f1a1261b447899492da6576c9198c0b2ce25024caf8c1f185648dc9de967311ee339c7d08cd718165fa46098c59184e4a1cb6483930ee223cc27e999b25ca5d34a7797c8ace323b43fa871d1d0e168c98988cd255e59c4aa49961221137a66f88de92549495e92b9610b2bf2c1447988f115e2657ac16ce872bc136567778edf1f5e0cd4b1359aba116654ab5cd6b9056a0abc60599ab1b1e36546cb90a4b3574e7453e8f6b244e492c9159837169648bc9fa8b5111de66acb2c90672bb648cccbc82bb0f82316c60f96b929be0ae41579409185648dc8208f6b306e596483388ed27c6299c47988f70f8223e47458c5b11fa126cb258c1f192e2c14684920518de1f3c1cb96250ff21f447e58ff30fda407c8b6888b305a23c45789359329262c4243999b25ea658cb6c915f1dbe5d5ca3d8c1312c610246df8c272dfa5c0469984bd20e6368c795900321ba09bca6c8e1d1e0d60b647687f91faa4b4439190230c5e3a047b497e7305966aecbc82bb11e623dc3e088f91d16316c9ce8a7d1ed660dc913924b16964fd447e849b2d723424a6f8c6f05720abc06380c52c8a41cc60587cf0fa266b4cd792d12afa382c77391232832633aabec2af05720aeccbc8c6f1a123dacc1b922724962d2c9fa88f311ee1f0462d88f91d16591447e80c7018a41cccd699af0fa20e5c99c849b2c96325c15a916d2afa1fec1fe83ff32723b9c7ee99ab20ea3c2c70392a521f251d471a8e00aafb0aec47e88f311ee65e4cd69837244e492c5a593f5245648bc91a80c52672031c8398d332c8a34249028c6f056a0abc15588f9011a23e45a899ab2caa1dccc8a957d2c3665b4aed95609c0338047158908b35f489c925922b306e2d2c9179235183e23dc64b88f319ae23c4b8c999b22be65b4b4b9332b35b0274b3059ab87ba5a82ab0d6a11b2e4b7466b88f918b63a2c820923f29c25d14a7b8c8f18f659dcbab8c0b28114ce647988f709360ae4157804724ae448c70599a8ad734e7453e8f6b244e492c9159837169648bc4778fa129be4814cbc8c6f19ae1424260843f2b1242d46998ce7167a4fd4b5c88fd11ee65e4a6f84c10a1242d447c8e8b273a29f47b59837244e492c5a592052b124fd462d8d33087e325c915922f1a1231bc66b82bb05720ad415782ab011a37bc5a8961b2bb648cc99c82ab055e0ad415c920509821424ac488f7011a37bc06280c71bc609c47058edb04c2381cab086e90dce66a47d796550ff664e299cd99932da410491f94e12e8a53dc6478c7b2cee5d5c6059408ad73596480a95db2466325c6848b511cea3df4908950f181664f2cd4c8f311ee126c6c78d93008e518c827949ca73b537c9ce8e0929ca3b9c47e80cb019241cc47f80c3335223b29cec0c329be23f447680cb0192540483988ff273a481428496b928de4ce406188fd0196537c064907311fe23b4b5c864733514ce63e796251fe61f4499c8833333966a6b128fcaad7323f447996b9093623dab5cd4df01920ae4157996f91e623dc208804f32de455a9ced4df32f20ad49ce94e51c1a3824a1588f6b2df65bc705539d9bc6563acd3d2051e16110c8e0550d89fa09fcac79734b0af615c477557ba40a1304ac488f9011a0ad415595612af658cc12e8e071bba41d2ccfc40f1211450e73e9143255e42c4cd1c50928dd59fe32393e911de42c4284946f10d24abc84685af2cfd529e27c94a6aecb3fd447f54dfa9be23daa40cf1f290226a441e54df91fa0aec15c94df2eca23f415d82b92026222ccd1905b0926667c5818f1524564e349138b0d2a4e2d2c91797650f9e339c15c82bb11fa404c44599a32a1a207c7d08c0b1a1223cccbc8c6f19ae0ad4cd38791183e3fcc64b87c10fa23f2c47c8c5b25b6)))) (q (q (ReplayFast.packedGroup 6 0xabc47b999b332213f447e849b31c6648cc7787c11fe963be47c83931f5e5b64c7783d1081236fc04e8edf261245b483984bd090e368c80194bb293a53641378e1d1f89664647899912c8a23b415782b905760ad447e88f321c25092cc8c2af057223cc47888f7333629f47b598cb1fea207ccbc8c6f057623f4c71968f33221b8445f999d2b5e66b462d8b051e2a23cc478935915e25044586970716965c645a3910718163424cd7599185760abc47b997911fa23c4c7182b914fa3fd4c658fa118de2c1478a88f311e24d645789411161a5c1c5a58f6b2e322d1c88397172bb623dc60594091a1248ac917923333365a3c6738d3319ae325c3e088f918b664f47d799af27ae0a44caf975514d203745335993b32623b2907cb3d1cea483a7fac8fd11fe23cc15d82b51fea032c064907333213fd647e95c51fea23fcc65997918de0aec15c82b5055e0aacb2c92051f2159667c88433086241d464b8d3511fe5964b6956518b46177a7fad8cb11e6537c15d82b9056a212c42788fd11fe12547fa8425072652f447c965122e5632e15782b50572537c79888fd11f623cc870965ab1eb23ec47990db21c323cc87a8dbf31bd509691d9424b32f665c47954df85720ad415794df21c223ecc7a88f321ea36fc47e98dfaa02368c7dd58f5a1c223eca6f98f521c223eca6f98df084a23f2c6fd8df11f963d647f842511f9637ecbc90e111f65914a6f82bb05720ad415782ab0852109ca7288ed11de637c47b88ed11de63d4c4486e90dce6592c7acc1f14ce3dd4913924b245629f447688ef27c64324a938b4b245e1f0447c8e8b18b6325c69988fb18de5c9c5a391070f9e58946848ff30fa2590438e8c0b32ba2cf491a95db281230ac91b98f520b2566ac6fc8f131121ba43739964ab374204609959aa1c323dca6f88fd21c2637c53498cb018e031483988ff32f25914b5c939d1a12481463782b5055e0aac3e099a532f20aec47e98cb018e537c062907311fe3ce43e088f91d16316c870888b31be29a464b9645273a23bcb5c873f14fa3dac913924b245634249028c6f056a0aac35c8c1f2136029c3e7839721ba23c457895451696302c91796971cfa30d4b9692d533465982b4bd33329b62a44b4b978b2df221ac1ee995528dd669647f99a5111623bc77e8d3319ce325c39f8a7d1ed6489c925922b1f42335c3e790dd11e22bc4aa28b4b181648bcb1c94db168e405488395db246a5024c9e91c50f9e1f4496d88ef1dfa1cfc5a88fd9108e615c9008b3d2c913f667ec93830c8e3aca8e2d46f238a191cc2bc7d111de64e47e587f70ae2615ab1cca912f165a5e06b8eaaa667335c5a39107246a4ccc91c96969e7323f487098df14d2632c06394df018a41cccbc9645273a5ae46848c6f05762c0c79c8991183e29f47b59227249648ac5869527169648bc44588ff1a66339c64b88ef0e7e3e8466b87cf0fa21f0486e88f918b623c45788e8b2436302cb888b47202a441caed9235281230acc9e9237208248fca709333186630d4b1c96c90f76504cb7c98992bc25bac2b88e7c9e734e7453e8f6b244e492c9158b03161a549c5a5922f31be29a4c6588fd018e537c062907311fe34cccbc964519ce325cb5c88ef1a123e846378cd7056a0aaccd287cf1e721f443e090dd25b664e447c8c5b11e22bc460f864724023a2c840921b167a302cbe4971127ea600a870d8cb11fa031ca6f80c520e623fc9ce88ef2d723bf439f920505721f3c3e892db21ba438480586e132723b743898fa70fde1fdccc798c70e2a1e74bd750e191fa632c06394df018a41cc47f87c111f20234b5c87cf0fa24b6cb22939d11de0aec15c82b5055e0aac47890e10076038c789998f1fe63f2c773864731f241d4b9b82651c0e58d2870d2db11de1cfc47e920521c24a24c728e0b1dba3acc8b68571262a23dc87f849b22863a6286ed3a51fe63eac7e558dfb19623f406394df018a41cc47f96b9240a0ae407298df0f9e58943e88ff31f963eac87098dab1bf537c47e939d2d72632c06380c520e623fc2308467111623bc39f93e901c203ac072920505720ad415587cf1d5658943e88fcb1fe64b6c77398db0c8e4804315905720ea3c7c770908d1c0e382413298df1dda506486e8df52e11632e605939d056a0ae415d997929be5ae447e98cb2a1a0aac47e8425240a23bc39f88ed27d24abca378509192e22ac76488fd084a4814477873f11da4fa4957946f0a12339c2188433183e23dc53e8f6b244e492c9158a6727c64324a938b4b245e34247d08c6f19ae5c9c5a39107246a402447c9671167a5c5caed940920b255c2764d0091d9223e282ccb512f5555c669a90092ae223e2a86c8ed11de1cfccbc82b9056a0abc15585fd2056543405384fd1e160a146f588ed11de17f481585af09fa029c39f8e7d0ae2506482c8eed11ee1fe48118f9b1cfe420c37d8e4f0ad257143f6993122fe44a4a3d901f08c25c24a4e4e7fb2ca23b2c65c2af056a537c9ce96b911da23bc39f920511fe632c73f99a5238614249ce88ef11da537c90296b90e7e4fa4c658e7f11fe3bf415782b526fa44f481c8fd90c8e450c2b88fcaa27b65e447688ff0f8223e47458c5b29be4e7447796b90e7e4fa4c658e7f19ce3bf469982af056a307c47b8d0918de335c815913d014e42c46f2827f050a) (q (ReplayFast.packedGroup 6 0x54e4af75839885e60e291bd237183e30aab97d8472c3e23e404683931f5e4694a3a972f07fe6084c698efca9ff1f3c3e894feab57013c24d9156af7f23e41948f68b23b23f424d9924a8071044052833b280546ee7ba921ab0af603c995598382de660aa32c0f11e193bf675a942eacd323e404483f707fa467a960c1250136048aa27c8f302de513aa3fd409247230ac820947ea0af3d8447c4fd19fa25c127b4cd991b26628447c54e78eda21a4cb5559dab3a5b0a75ace0f1c2e0f5a7abcb0d2e0d497647c8f0128e940767248e4d1c9e1b9c80e545ba8b623d27a9c8bf0a0a23ec40f999c9eb708fc9ec581798de316c6318c7d302e49248618f5b28e6493cb9d57c791da422c2eb4ebd85da0bec4844ebfa40a207c7c8518591fe0cec1c884112856589c2848faf2b1254dabcbc8fb2f2e4612bf1c2210d9a23c2a6fd55f1db55e5e24988f6b00323ec2509800a4174f64581920a9ce72d745b9530d90ee21e4485550391da1fe44789503261a159ca4b86350eda546c73987a4b30323fc11f9980b1eb0ae447e82b5055e63d447b4dd79b92375c1e953e9b2f223ec7fa8ff711ee0d0428295bd321a23f2a86d5a11f9542666d19156b21b23dc2149501224e368c79d4ff591fa3fd4c8688ff213210cc21894e520ea109447d950d1a12643447f9099086610c4a728a7d1ed6489c925922b20ea23b447793e314ce4324a938b4b245e3fd439f93e9192e109447d8fa119ce4814cbc8c6f19ae0aec15c82b505564abc5a893f509fa5e5cb9390672bb648cca6f8ee118165f8ca048b3d20b223dc60f9570a9bf643447f9099086610c4a728a7d1ed6489c925922b20ea23b447793e314ce4324a938b4b245e4fd45a897972e4e419caed923332f213f42128d09192e537c63782bb056a3afc75e8c85186a307c91c8d3519ae302ca048c2b188259cc91f94e12e8a53dc6478c7b2cee402462c5797b21a23fc84c84330862539483a88ed11de109447d8ff50e7e4fa4957920529be0aec47f84fd11da3f54444979711f2166c856862f2f8d5f8e47f96710c6e23e4aa483932fc55f1e75995a12f8d426615a82bb321a47b2a14d8a72f39632e78f9708b21b643437398cb321a1ba4cbc942911da59147fa80c311de1cfca6f8ff3213215c473e8f530b6a497447d881f115222947638f56b21b50a447694df1fea030c477964511f6643475a90dcb21b23f4a1488ed2c8a23ec40f80c311de3fd4a6f82bb05720ad415588f71d6a54e43e8990d0fa2537c75a88f711fa65e4a1488ed2c8a23ec40f80c311de03140638ff505760ae415a82af055641cca7399790f8223e47458c5b18163da47fa866f0cda3f2a7b4c8f7271a489c925922b2a8a2d2c9178af11a1250a4476964511f6207c0618a7d14d2325c7fa8c6f05760ae415a82ab01c6036ccc68a9131ca18c47b486472a5e4f3460f90571bea5f2499954e7a9ce1dcc70392c120ea59a44228ee710823accc9c879f25ed539e3e088f92a7223c440f94e71f4a14244229549335a3c7c77e8487090a1184c2c952507ba3c04a32917f0076036482e91689dfb23e46f48db122523ebc06f919eb21b646cc8687c111f21f4475a88ef11f63bf440f873f10862114c2b91bb31ca18c4c8e8fa4b21b64343b990b720ea3b9c75999390f3a4bdac86c83d321a2102a32c3dd28ca5efaa14c8fd05560ad43e088f92c4a3f2ca1488ef1fea1cfc3fc87cf1fe61f4496d95ab25063e24c6d952f1e3e3da49c69227249648acc449545169648bc4788ee70fda407c6848c1f11ee65e41cb8c0b27d23a2c62d8c9729be3cc463782bb05724204be4959b2e12103c149828d20e25a24809916d32e2124c999843120ea23dc7fa94df32f20aec15c82ab09fa229cbd399472a1a222c77092af1d7554be78f952f25d15c26b1383e11f5e5564c5597091c41566e20483db2c4d3e26605938d244e492c915942911de3fd4b1287f90f9e3fccc449545169648bc39f87d125b656ac59e93f5246a23c47e58ee70fda407c6848c1f11ee1f0447c9979072e3a2c62d8c9729be3cc463782bb05720ad415782ab11f65914249906932e2416c6999717084e576ca048c2b246e41647c4959aa8531f0447c94df1e6265e405294292c0e1ba43739964a85323ec28295df082223dab03d979014a03243e088f91fea537c79882b50556581c28495df082223dab03c0a51e6254e4b039429082223daa14c7c111f20f74a9c881f014a3cc4aef942932b2667475a87d132ca23dc77398db2376449c97490ff22b24172b03c3d5082223da960ce07018e0314b34907322a966a67558ee0b31b1fec3e89938acf7567cb3d5669856a0aac83a8ddd2cd1664683997a6b197392c7e54ff5855e0ae47fa98cb103e664447b94df1d6a663447680c314fa23cc06287d125a223f4c3688f918160aeccd49419008e633c77386e72582581cc93957d10aa55eacd4d9911fea23dc47998cb11fa61b447c82af0572207ca6f8eb5331a23b404680c50fa254e49d482bb297642ec8918f0b2c0e649c83a8fdd3352381cc9c8faf0ff6467a803d2d1200e3fa4a0c8f0b1fba633acc6c7d125a2222447987232c4a65947f9862f25824574cc698bab32323cca6f8f3105760ae415a82af3322030c06488ed11ee4ea4cb79988b32323c47fa88f329be3cc4cbc82bb0572) (ReplayFast.packedGroup 6 0xad415786e91fe63accc89855b20a61e92c70d15531c2578c7e5946f106242f2cb8c8ef32e222f4b428433317965c699c83351c120ae415a82af32e241d43e78ee71bc650b4aac99471e4a655aaacc8fd2672382483a8de305760ae48b68335056a0aac15788f1090a121caac597185720aec8b688fd26720cd47048f3127d20ad415582af11da65c439188f1090a121caac872311e21c7438c872911f63fd47fb82b9056a0abc7858809101a5d4ccd38ec50a123abc449953728b24292cb8ca671eea489c925922b057665e447687f927c6316c15c916d1a1223f46058e8b26720cd470493e911f63e846738cd718de0ad415582af2fce664c59e8b49245e325c3e78c1f32e21f3c64b8a671eea489c925922b167a2d249178d0911fa3a2c47d8cd71bc610cc6998b51254a666473a828f24ae2d745b9923532da410491f94e12e8a53dc6478c7b2cee5d5ca0495db2c364374aa25971a9ca3b6c53e8ee31b4643247f9949d2a4e65c49fa9717246a576ca0492371856410491f94e1249a38a45a88e751efa4844609993d277a309c6999677098212f463d8c8f29ee51cc6788d01219a41547bd96d51eb233f46768cdb29aa430cb7e8f0f214a4174b024e299c523cac39f92f111e2121cc2c9873254964ae3e088f8a6c3098ca5893609dab36c49b0cdf11dbd369647d88fd05720ad415582af1f9619bcaa7973911da1fe4862855b11de563c8aa946f0df6546c9575739818623bc9d29739272166163e088f8b29b539447796858ee22104b428ff520ea23b4ca68809101a5d4aac7c5092b1d655eccc9956b28f0ae415786e90e0a3fccadc98ce9e4b1f44b20542da672382483a8ddd1bc63b9c19a93e911f60ae415a82ab1fea0abc37e86f90fd63f2c95299992b723c14c968f1311e245fc9468df5285a3e5aaf1cfe9037e578aaacd2a530b24174c39949d1b4655646ee8edab04f23b4478915d304e408a6d4d949326e3ebc6f596059bce098a99ccb512672142490284c12b122cf49168e7524624e34913924b16924fa485a8c5b11f265e449a8ff51fee31bc15c82b505560abc15d8c972c0a4ce428492050982562485a88f932f224d47fa8ff7056a0aac15780c31b5224d47fb8de304e253947058e0d1e4a589c1f09947008a661476f4da9a54a0a3c6d48ee71bba36940228faf2a720f526d4cff729ca382c792915924bd58164778a7d2a72589c1f083dd2b323ebcb0283dd07c2307c745922722be3ebc8ac8dab008e36a480f8e0b30ea2c0c5488ee7161a5434a938c0b1a124d82b02d0d522ce382c6d98db91dce3774c3a917f274a3f2aacccd91051e661492f4da5898242d447c9979126a3fd47fb82b9055e3cac6d288ed1fea3fdc15c82ab055e0f747d790d5203e23f4a8684671d2236c4bf28723292d3696a9c83d4b28f3fdc8ab5339b2f20ad499c958f2856378c70694e4a67323f47fa88ef056a0abc99c994711de369437087d12b3136966d288ef1fea1f0447c95392e294ce647993392d4255dea9c87c12e2a23e2accc7cf2c8136965a88a7d1ed6489c925922b1cea48c459e8b491a1223f46d28ff511de307c64b93e91fee65e463782b505560abc15d8c0b2b32407c70587c11dce378c6ee88f918b65434abb8e8b11da29a46c88f0f29164cec12e90c92c0a549c76a9360ab333fdc8ac90a52aee4174acc8de71d594d869b093329d5b522c1324da59fea3fdc6d2907311f9651e7fa8ff71b4a651c7fa8ead1fee369483988fc9d5b1f0462d99791fea3fdca9c83cd014e1bec37c88ef183e20344048c9714fa4fa415a82ab055e0aec7568ff50fd665e47fb9539079a029c37c86fd11de0ae41578e0b1dce378c6ee8fcb2b72451478285cb11da3c4c47e846732564fba756d0d522b250648a28ead07ae3ebc47d95b71b2a3a2c7b59227249648ac9028c6f16a2665cb0e8fa70e3a1c6cac4871f246223b45348af12a8a3abc5a588811ee258e46058d0931e9651e47c98bd20e623f2c7ad3cd2665665e1ee8faf2aee4174cc2cde704c60eb4132594d91da1ffc3b892bf2fce3a8477053e9a7d2124c47e53e9a7d2653421388fcb29b0aec9f48d8d1b160ae4c9250999b1a361c47f842d1f194fa6cbc83411fea3fdc9f488f3094242649f488f309420d047fa8ff7056a0abcca682af05724fa447984a11fea3fdc15a82bb1b1223f4c869985332e404acc2c2af05724fa46c48ff511e6661447e8ff7321a506477382bb11e24c24c958fcab29b369476d8dbf21e9426647f84f92b7a4264217994ca1333fdc76d8da59b4a42629f4d3e931ea0ae415d88fd328e646c3e787d1283e63d4b44964511da5b1c773950cad8f23f49f499791fea3fdc15c82bb0682651c89385052b79507e477941f29c953fe38286fd29fd651e249905aad1323f424993e905720aec80f905aa7d34fa4cbc83411fea3fdc21f95bd321a23f2c7ac8ff31ea109447e58f591fe13e415a82bb2982474a9f4c2b505764fa4c7a88ff09f253048e958f5b1ea5a2415d82b927d236941a088fd2026222c3e787d1328e507e96d953932f2591447687f9203e0d0415c82b51dce507c7e595a12c42156ca0c96c70f49651ecbc8ff51fee3b6c28295bcad135a2424988fcad134fa415c82bb20b5566686a8da30212079c7a29599019d4626a0e91889f13500c94d4efd8f92))) (q (ReplayFast.packedGroup 6 0x3c3cb64974d18b14b9e97388f8af43335cbd052e791fe0e4c973575f91da5d7cba997e6a223666ccc25613a67223fcb098a7d1ed6489c925922b222255145a5922f27ea23bc60f997909fa2d449f488fb1f42339c66b8c6f05720ad415582bb11fa34242188433181641d491a8c972e4e419caed94092b4a2cf482c9570ab4b23f490296712c1a23e2888d339056a23f4c36960d11f166a61ee88f8b30b13f4cc2581589466052740c09d1bae0a12b09d9792806584acc2c3932db13fbeb5e88eeaf1f666c4794e0d86763834b1353398f9e4ce487f93e911f60ad415593a911e65e3c44486611fde1bec3808ff31e7a553c9d288ef018666147ea94971dea3a04cd44fefa67248149d488f32f1e198444488fd27d223ec7fa82b505563fbcbc79339275223cc9f488fb1f56030c47793a51f953fbe4768fd51fde1fe4391856725e23bfc4779111292e546c3a087391d56032c0648ecf20724dac83998bb1e3e18d4ad28ee1238e58fabc7d339275223cc87f88fd08c21f3c9f488fb1fea3fdccbc82b9056a0aac1578de92f1e030c06380c511de41cc39f8ddd317a23e4b9c900b1ea63c947e595390dfa15c4b6c95cd23ad5ce6902933921fe23f4bc780c7018a41cc3e793a908c23774c5e88f9057265e415782ab056a37a447888f327d223ec7fa8ff729161f4496d97391c923b9cc72864731f23a3c83a8db132b23834b6c573991e6030c477873f05720ad415582af25b63b7475997389bbb23cc06188ef0e7e0ae415a82ab055e1ba437387051fe63acc3e097398ae25cfcb9c91d71e163774ae692a520ea094c82e8e0d2f7d5e3e9c6922724964ce49d48b03161a549c5a593f516a223cc578921b2f1e29fcb8290672bb623bccd08e75167a3df4908950f245648bc91988fd019603248398d33192e65e49f488fb1a123e846738cd718de62f4605993cb34365e40528ff51fee1b847a9998533423792bc7c8ed26724ea447987cf2f1e1b8438e87d12c815e3e476938d267248149d48b0315e2486c4789227161a549c47988fd16a265e415c82b51fea0aec59e961b1cea5e3c9088f7d20d65c9cb0f80cb019217bc83990b511f2461482c8ee71f9619bc3c892e0af1f325c9c69227249648ac99c93a916062c34a938b4b245e4fd415c82bb2f1e48cc60f88fd1a124fa466b997918de543c91b8c2b277a59ccb5d8a7d019603248398d33216a5e82b5dd38d244e492c915933927522c0c5869527169648bc9fa82b905765e3c919950f246e3fd460f8c2b277a59cc64b88ed27c6299c47e846132f20abc15582b51bd22bc46848b5127d223ec7d08ce719ae31bcb5d84c1310e457c9229577285d491690793b72eda31ec92294e1249a5cec9368c0b24d55aee64b88fb1f42339c66b8d332d764edc907961f2d1e48fca70974529ee323c63d96770f82316abd0c8f918b63a2cbd04fef91da43fc47e88890ace126c47987f90e7e19848118fef1e7a422c77f8eaa9bcb0abc0528de529c94ce67fa9339019223bc06288ed1b8636fc6de8ee527d223eccbc82b9056a0aac15799571fea4ce406488ef018a23b46e18dbf1b1636246c1920527d23fdccbc82b505560abc39f946f320e1b8437386fb2b321424456828504fe432c6f58f46ab335664a0c88ef11da23ec435886921164514b4a84c12ed6432c85a843b11f23c0c77580471f6a3d1c95290c520b93baea0c886b11da23bc434908b228a3d1477592af1cf63e6ab4ac8fb10d623b4477886921165a5477592af1cf63e6aaccd47107aa5e4c85a88f907ba0f84acc8edf22b2407ca86546fa6723fd406488ef018a23b46e18dbf240a4fa447d8ff705720ad415582af32f223f4a378f31255256f41ea91672f261f04a8685091c36562447c86e731ca5664c4498caa8df0abc7fa82b527d24ce46df80c511da032447792051dca202440688fb28de3fd49f488ed1012203447d886b10d25d4c3fc87cf2f8e59042ad8ff2a8df51bc28488cf31aa3b14449992b1152382acabd45f32ae6524478872311121fe43e78eab25a2609acabcff732ae1304c439432b2af3fdccab86e12b5e3d4c6d25957901a202447692051fee5a5428490b511f23ebc1ea8f31066a3b7ccab94cd1dda669ccac92af10d621a4ba987e90dce5f1c2ab8fcaa8bf517c4794da5adb223e2862cfaf066a0f527a3c1e71e8d641e7fa80c911de203440480c511da36fc77293e9056a0abcc838f311c1623ec38c97530e5251bc7578509112663547625907819223bc06288ed1b7a3b949f488fb1fea3fdccbc82b505560abcade999d1ea66564ad299070fd61f3c78f827111fa4b6cc6d90c51f95382e3e79640b2571c64394890ab10f027426084c9310d581684788bf117a23e482e960529994ce699c83351e6248149f482b9056a0aac15782bb3256222c44488fd22da407c70583711dce378c6ee84331e5636c46d2908f117e4d82c95d339066a3cc490293e905720ad415582af325665c480f8e0b06e23b9c6f18ddd1e5623f421984671b4a423c45f95a504c652c477a8ed4b2e34ce4704920527d223ec47e997105720aec8b688fd26720cd47048f31240a4fa415a82ab055e032c06194e520e623b47738de30f9e563cac498e1056a3fd47fb80c311da1fe415785670fd61e948299912b1c323c4c708ff51fee030c47687f91dce) (q (ReplayFast.packedGroup 6 0x5ee49f488fb26725f149f3917d11fa0aec15c90131116656c73a8d3318b623e49c695271816342440f8c9732f231bc15a82ab16ba2dcc7ae93e722fa1c0ca7f4f5d9eba1bec39188f115e25514a9b961b2bb6502491b993d20825e848358b172c3e06fcaff8d972ead41ae835921b26122c0a7aed7c527ce4e348be933905760ae4809888b2a4e2d749f488fb0f9e656c73a8b7311f2302c15a8f5d0ab6159c7f98af12a8a1c4cb0d873f2bb623bc53f940901860324cc48fd132793d769f488fb26725f149f3917d11fa0aec15c901311161fe43e7995b103e65e415a82ab1fea3d7484795c50fd61f4445288a30f4659043b98835106223bc881915d28e25394c2a942aaf732d745b99234a6134c24bdc9907224d3d769f488fb26725f149f3917d11fa0aec15c901311161fe43e7995b1fea1fac3e887a30ee6440c7ae9979267223f4be287f905760ae4809888b1fea1fac3d1877322061e94ae293e911f645f440f93e71fee0ad415582af2a9e5684bb488ef2832030c05294e51e46546c8da95031d22055c77f8ec320fa5c24bf24f5d9fe63f2cb208ee71eb95c2619a9708b2b71fe440f82b51fea0aec38e900b32b65a1c7e587eb0cde553cad0855b270223bc061951aaa4f489c9258b4b16925514a938b3d0e4619842b39967161a1b8438986a5160564f66998c5b2f8a45f46058d0927d223ec64b93e71f42339c66b997918de0ad47fa82bb246e64f482092112f423df459e900b0dc23d4c7e599ad0fd656847f79756b0f73fccc44517da6720aec8be933905760ad4c3d517daf7a23e26d3cda71b5645f2c06d31333254f9e4799339055e0aec47e93e7301a307c15782ab056a0ae4cbc989d11e623f424d962111e236a499c82bb261257147fa8ff72e320dc4b13580d91f21f04c065719857223cc47e849b055e5884478994905560ad4cbc989d1b524e34b8c82bb26724c24bde95c50f82316c7458c0b192e404c6848b051e2a48acc1b8b4b245e4fa47fa8ff718de42ec80181bf2c4e0cd41b18edf186652c42719332ac434ce415d97bd2c4223cc98497c511fa1f443e7835d0572404c44582b505563fd4157872325a21c4cb9892d10e46401c2f581c530c2633ab98c8ef009e5cc4a2894baac4323f415d933911e64c24be287f90f9e1f049c69837160a3c545a5989d167a4fd4915922f181648d41ae8c97093634249f4997918de0ae415a8ff5055e1c144588ff316a234ccb10997d2c36506447795db22464ef42f1907520465eaa6d4d9491f5e36a44968deeb13b23f415d82b52672656c9f488fb26725f1415d82b932360ad4cca989d26720aec15a93e911f65f1415c991b332a58e43b9910311e6583c3fc871d055660b499c82bb056a4fa447d97c50572646ccca96390ee61da4479849b055e038407587d12caa653c1f0929707ba61d2c16d319305a5784477859d2e623c8cc8c589d91fe0e4cc4e595ba11e22fca5e5639a7d223ec99c97c505760ad4cca90bd2ad618c47e5933905765ef2ccac8f92f321dc43df90bd28515f1615a82bb267247b4be2999511da1f3c3e892d111fa030c47780c527d223ec1578969224e3b9c86e98cf2832448abe2cb5126720aec15c901311163424cbc8c6f27d223ec53488ed018623bc53e9995192e5f143e08f75244e492c91582b50556416c98490ff11e62c0c39f941b0cc22c3459e8f3d2a4e5e9c73a8b4927ea586c69992312bb648cc9de963932b55a2eb458f7caf8b1f0447c59958f8223c447e88ed018a4ce415c82b5055e0aec809999511e223e415d9339181623f415c9013090e12144458d0932f23a2c62d88ed018629f44778c97018a031c53493e91fea3fdc63782b505565f1447888f905764ce460582b92026222c68499791d16316c5348f75244e492c9159545169648bc5788ff511da030c4778c1f14fa325c9f48c6f056a0aacb2f94db2f4e23e2a6dd4db2a6e65fc0ab8b032c2e486c8af971126655f16c929075092e0cec1c890b72c4e566c1ef83a907565f14c2588bf29b56656479992709366652a6dcf75244e492c9159545169648bc57888f111f6207c60f880d0dc23e9cb4387d10fd21f3cb1c964128d6536c38a8f7126654ce699c88ff2c2623b406380c520e623f29decc5b183e543c91b8c2b20824ef4bd05613ac264ce447f88fd086210cc83a8a671eea489ca728a7d11de4f8c86495272d163fd4404880d240a4fa415c82b505560aeccae97e9329a4164b0688f8a0b323ec3fa90590e3a53a42d198d12a0a575a82cc7f527c623cc39f8a67160623ec82c911f0cc264a495e91e1313261748568aef211e3c7c343985f04b9416659e9058b29b584c5818f1524564ce447f88fd086210cc83a8a671eea489ca728a7d11de4f8c8649527169648bcb458b47220e0ad4cbc93e911f66574aed92331fea307c404880d192e342469a92051f42339c66b8c6f05560aeca87923718564ef4b3997a10fea65348ad908f119a230cbaf90ad1e3e097477f97b71ee25b5c6058c12afd3584c5818f1524564ce447f88fd086210cc83a8a671eea489ca728a7d11de4f8c8649527169648bcb458b47220e0ad4cbc93e911f66574aed9233183e325c6848d35240a3e846738cd718de0ae415582bb18162224a0488f1246e5fa447d92e72ce22cf482c57e9982664f4b6b96712fd2) (ReplayFast.packedGroup 6 0x53baa93c8ed0ace546aa42ccf919f621f4a428b171632587cb3d96b111e21b548e8d35911e55d5614883e12ea9537e47d98c129bd5bcea6094c5aa7223faaa1c4e324d73efca33842509b1625e28f9896acf359e460f926ab02b0c1cc0a517591fa06dc834544f91e6013c250944ea7db23ec19e8fb6b1af4044b5fd86d11e55156317945523f71da476e584190d661027ccc4250a3e3e62b7bc49b11f96136476859d1fa94a860279002b03f10ccb3e507d85c241f2a7dd4fb303d3e6611994a6a74323eca8093a0a0f7023483d537fa6fe420a74ec6312585649e4449866b20723c47258e4711121574c8154a9a2fa44e2a53c393294d41868c08f2aa99348dc6059408b26b364c19a99349eb7088490958bfa8e662fac57c48b315d5c6e1849136a71b049c02281229f633ec45788723271a5f149138f6b1eea29f453393cf11f94e367d88aef15e21c8c9c688ff2e3660dc47a950b1eb640ec47e538d8f923ec4578872311ea2bbc47b950b271a23f49f1950b1f622bbc57886890cee1c8ca648a7d0d022c64b838f6b244e432453388f5032223dc83093e32a163ec45778af10d1219dc39194c914fa1a0458c97071ed6489c8648a67295223dc24d93e32a163ec45778af10d1219dc342868b0e46532453e868116325c1c7b592272192299c2e685d311ea064419d99271fee103c204902b014e0bdc74e82252cde63047da80eb0a2e1fb43e095390fa223e47d6998f1d664a0ca6c8f99114a4a8441f90b72a4a21b423283bd1f5e6134b7b592791ee0d7419d849b11ea43cc7e3915903d6079cb48851d0a2e089496054a991ee126c39188f50322542c17b8e9d044a59bc07290750a3a145c0ab92b102d2119423981d52952077c960949ca0c323fc119903b20c25d2c06280c703ca41cc9639926a71b60dc7b58f75271a29f453395fb009e104447e849b21e65cbe118822f20ea53d676d9127007253d2960d2a520ba439e1c198b2a993532447f979b11f9532647b8411009e23d447e849b21e6089447a95fb29ca3b9ccc78fcaa15f049c01d8102abf706447e153658f2256827d8cfb111f966a6ae287c13352589a9f4d5c50f820f541f088f89f633ec47bb93e926ca57eca0890af11fe3dd453385d1299223dc24d88f1032a3dac53e804f082223fc7ba8a670ba2542c06182ff21ce1bf49609157203e1f043e893910f9e23e476e90bf2dd9439e7b58a7d11ee10447ba8a670186013c24d90f311e20654aa6950b268e3f0aa64c8f50fa25324337998ea99323fc3e79582a15f2c0c5869707215e2c5c58c97e311e25dcc47b88ff1eea299c2e887d129921f3c47f54c9a992439c7b58a7d066a10447ba8a67033e5aac112851d0a2e526448483e52b8a589a873d5830cde663aa64cf6b14fa3dd453385cf0ba6532447850af9ed629f47ba93cf14cd5326b0f942f28264174a6498cd07e623e43b790aeab0723d47f998e6addb3b9c89352c19ed629f4208804f258223c47ba8a67066a4a34052812301de5bb47ca50f391ee0cec8794fb1a6ca3dac53e8f7514ce1c8c9e788fca5833dd45338f6b258229f2828c19f20a157ee9f49365282223f4afd8f771f622c0c586970711ee23c4ac18f7514ce23f47b58a7d2a9a104458c8b172fc65dcc80f835d21ce5684b948ee71ec223e4271972ea1cf3dd45338f6b14fa23d406190e70a3e47eaac1cf6b14fa2c6458b97e311e2560ca0196beab073dd453388fd1ed629f4bb998472c3e560c20888fd073a10c419d98d71e92455c2898519021e4fb41ea5583ab060cd4a1791751e9210ccb9455839ed629f420888fd1eea299cac19157022a043caa184332e51550e7b58a7d082223f47ba8a670ba2174c7a485130a32550c47c91f925b245bc44587710f4261dca6256bf91fa125c4788f7514ce3dac53e954d2ee65afc7ba8a671ed629f42199728ad7f5afc28f851322ea11c423188f5285e1c7419a97292de64a24079946909ba12cc25b890907ca478ab5fcf7514ce23f47b58a7d2a9a1744b5f871d11ea030c87391faad7f23f4aa691f92e525bcc96c8ee72d7e51848e8903d2979518627188f90f863accc8751759ed629f404d8f7514ce553428f85130a3223d4909871d29825ca4b79808728f612cca344fb191fa3dac53e8fb111ee1044027833b093643ce1ae91569f6323dc7ba8a671ed629f44788fb10e3a47e447e81950ba2174ca85954d2e525bcc8398ee721e65eb40ed917522fe03cca3084e311f21f0c75997d4a7d323f43e488ff27d21f2447f87c711fa4d943e595270e7e4b6c940851f227208b427e8e9eaa4f23f49b28f7514ce3dac53e88f50a3e549c9b888f0a7d33ddcafdc7232bf6549abdcc1bf31f54a063de88f90f9223fc38e84e31eea299c046872311e21cfc3e68f6b14fa542c94087c911fe3dd45338f6b2c3229f2940d139045a4a048a6843123e661bc47b537191fa23d417c9370aa4f4d947ba8a671ed629f4a08872311ea030c81297c591e62c0c88f8f56b2eb1c8c5be9093a7ea5c32ccdc8f30322666a80bd01721253a7e3de87cd11f2138c7dfd09d12ee3efaa46c19529194ce62448491121137c647881591be2098a8bed17d0f824ce295cd2b91d3e65d4420533991f24ce415d97a7271a489c925922b2f8a4f9c8be933905760ae4809888b2a4e48bc6058e7516a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a2cc4a587598f662569208c8f317f5384a7b98bea6d72cf4c45553faa7e5352ac5c8ef0132562a807c8f11112403c9b598951dc159568898c6f18ed4eb604693acb05b43b4142590b8fa262326e9cdd332153d6e58b8b192ee63d6ca17509191ee124c8484ff98e3a3fe28bdc1ff008e45eab1cc8fd09363d22c83cc13320d594638e9650b1b7393472492b531b53ff63fc937f0ab65292ac5d58b1ff9569e47782ff2b4d650628a99409bdf361494d91fcb35766ac47657ab982a4342c0bd6a5302d4ffe3e287c123a554fea9f93feabcb0e54af253bda03e1fb2802c2292009454e6fc9152aca73df4b6d93d7221956fe24a95beaa973c440d988f12a9623ca8f4d6df16322c5c4778a7d23d2594a901cc6f2405632627c98c8a2bf457c47b51239c4a59cac67cf752f8a2bc2af4c3410a0a1044af45861a23e5e14b6d56cf85225b3aa81cb032a05401eb3d96da9c5b323c63d9437acee389660f8c26a09b23bc04f804f1f2a02fc8264f2991de029479455c391de012c7a1519b81460e548cd58ab866a62aa837c1b72731608e3fc87ecaca75b7c9d18f7eb2fb65f4b7d56758f825bccbb24dab91e606b49e18dab2af14576478888922b961463749850acbb2124b2e4dafa51a3b7c6d791dca7c30294983895727c13dd67ba97072cea55cc8dd53ab98b223e467493aaa0c341844795027adb65d3aa30d08f117e42728e6c76d1f1d652eca588f2a3ab58aca1796dab1175d0c73a95e69fcb23bc53e93e3281d516eb8393af1ed5652e1f083dd329543de87b8eaf22a94596b6d93af1ef94126847904927b950fe4778305287d616e7b5985b14fd4cae47b91272afd624ec49957e9e774a341f283eb29b15cc6759961aadcf13e41a096e6a7e313e49f853338726550ab9fc8f30cde5cfaca1c8f11112650a6d4d17d059142461a084112121484640f88ff09f623dc90888fd10a2208c42692051b524ccc47a97311e76416c995933722ca5ddc478888b11e6516c902881f109a214447e8da92666208c47f88f72e623cec908905b2eee4cac4788fe52832622aa2dc8ef04561cfca2d91d5239a19f4a304fe591e623d447f84fb11ee3f9439f88ef3116012c39f88ef204e594cbc64f3b903e23fc1158f3b11e236a44119822b16762cc1c5905c9e77208c6d48f3b0f863aca79dc8fd103e23fc902882311ee36a4b9892111e7561ceb8694c8b16762ccc394f3b91fe3c5c7fb851309f623dc3f999692de63d84af78fd11dc60d0479d88ef22b24e4c83797931c660ebc70d95c31c4a059ca1b95932f6237b4716950725463d7ab98d01f1e2e1ef4c118ff711e20d04bc9955f224d4cce6d4881f11fe23f4902851f047e47b26d4c81f11fe23e41c98da8ae33658c9fa509191ee449c8488eda9b53207c47e88f92a8623facc0c8ff0a3e6602b10d8472f91627647a866f2d51550e27d822b2a854dee398937aac0346ecb6d571b882a5c6a744ce831d125802ca1c55d32853d060278f409fdf1dc43f987aab0471dc4c115381a9ee4e02908c8fd092623da9c0d47329aa494ab43c5670ff21e92b84c49530e13b0e5a88e751d232d64bf64f6b9ed65c1cb3a95732f09540e8358b0d2cea5f145789784afb323c4577911f2fb147467bf96df15e2447c8e88aeea12748b484959899ef2658c91793f53311605ec0b88f8a223444447958a591a66292864d06b219159de6219676aedb310cbb65673988659ca91bcc412ed9543ea8792369e47543c6165409a81248dac83d40918595b0e5b896c29e2b3c545a458559e2a2d2a915cf152455492e9258b48b2c7492c5a54f79a49648aa9e6d3cd1ef13df69e68f7c9eff4f345a34f759eea3dfa913cf75244d3dae7b58f7ea1bb1f3c86e5633ac6623e29b3d36711d96026c0488f2b28b0644ca2540ba816658ac21c1b330855156a2a9548b1f33924c7c5591ab2223f2906d40b2419636e72798da9e8b3d1447a50aba15623e274fc1a91d3d425684a88faa7d31f249f4584190466102c57d8af11f95236a4688f2a5434a8447959a98f9266a2c0fc19b303d57eeafd88f4aa5f18c4a9759ad8f9266b2ac4d58911fd654eca988eca8d72324a3556afad5e23baa91c2e52a4564b6724992ca8e31f0447f53b18a124ec27dfc8ff09fa090c1cf8fbea28b43b4053811122894dfe9bf88ec9fa33efc47f501d90524072cbfc22732fd4f9e168851f2bf24f9c47b53099e0251eaca1c8f10e36650aaecd3e711ed64f65828f151eee64f45bd95d926125c32849d22f2125414616a9050b3135c34aec5093a1265762984cb4b27e9486e2089430aeaf2d4473a9230b06f3dacc1b506b9ed6489aa89d513244d5e865a88e751ce564f69158b4b245d5ddec369776b107667428298829bab23bc04d8dd522a13d1633691049ebf0cb47af8f44abb73c7cab5561b8ff265a28e5d1cb11e155163238fdcab5756ac47b54ff811a138ca34c23528d157ce0469468a67b4cf4af95137893244daa9fd2712a7d64d66cc9934adf723bc02796faa86323bc05282f92d7a50c27aed4ed0c62211c41f595ba1da0bdc97151ed8f8247b2ac2c8ef01860be4ac2537191de030c7f0518191e612840b7944f060a013c8c050ab919a42aa74fc15502ba10cc8d558a191f20e4cc50509589f242529ffcc5b11f249c49ff5281917e207caf08ee11336) (ReplayFast.packedGroup 6 0x394c72b9300ab771fe4478994f2b761da4c144f4d8dc223fac8ccb51323151feb8c99892e1a51fa931c77332d54c9eae794d909e24272a32c8ff0dc23b367a999aca88b23c43549444abd757ac76f5121adbe3b0aa1ec8fd1e1a1b8447f86df0dba1adc876941911ee126ca1e986d2eee23c489099491d9a3c3436f86dd2e613b36a0c99651fee17ac3e29904a87b23f447b849b1e1a1b8447f86ff0dbe1b7411686b721da1c74a0c88f909fa0e4c76c8fd1287a0654a7698e32b9e1024b9891109db31464c2c5791adfa5db2a02c71d11765012c05c771301553c675994f0a2bb457cb7e55f5af6a585a81ad35d21813c9e6099436b2335b7cc8c5161adbe5d0a748cb451d2139a67348e6522c161d67aa90412f0261d2c35ceef22bd45469eb915ead5b5ab493954d191de026ca689150a86f3c8ca1b5977911218e4843906d256a1da441e56518ffe5942786cf0d32ee23c4c3585e10ff21e3c7938599329d61ae47e8f0d203e65dc47886b721da506447787f90f1e23dc208910130d623bc47b8411220241b481a8599013657d4a29586ba2fa61aa786cf0d32ee23c438e943d0e06637447f4f0d9e1a17acc11543da87a23c2786cf0d32ee23c435b90ed0e3a506431c87f90ace2224c81915d2f221c0ccb487ed1db23b343d685670ee61da48368599236e51949934e2d982653dc7918e2c9d9b39ac76692631e993c36cbb88f10e3a168c2b38f0d229e4984bf7543d8c724572c3ec0a509fa61f2930c6671ec165de35b90ed0e3a5064cbb87f524c2407c3c8878f11fa0654a1e88fb119a1dc494785e12ca21f0c3cc979ca51f23dc4778411251e376a930d97724c217ac78b5261b2ee1fd473386b70b46453c7a692610e9e36ec38e94190fda3b648f7514f8e3a39842ad8f0d2fdd47be8f7914f1d526342733ce671cca5942947c09b2d464544a6898d0b2ef5bcccbb8949251e505471194190d6e407c47e943d11f623dc24d949d21da52347858791100e51acbef87450e7617ac3e592b50fb21f5c3ed91c110ce60bcbb057dfa8321adc80f88fd287a23ec47b8791100e43b438e88ef28ca1044bef95ab206a0f2c776943522a24abccbc94d12fde46d47fc8ffd0f321e5c95a8e8d1079388ea0c86b71292407c47e88f70936527471190ed291a23e494b81ff237a506435b8949203e23f4a1e8ce711f623dc24d949d21da52347858791192e07ec0ff88f926b22c14915881f21a617b453e906b1f962c34a84970715e261549fa97852dbe472428192a8a3932d445ac8c0b245e48d46378e231e16307c47b8d0911fa23e494b8949040207ec4038e8b18b6472471b94671fda36b469997ed335a50247aa928d22be4104bc08e1d247e31ec67c8c8f19ae62fa8e4c7911f9623dc80f881f181623f424d8c1f1a12316c91d961522da335c8e4980d090e48047d087730f263fb43819475186a2dec25e8d331e5d46f647f911109fa103ca3d95cf04ee3f42954c40f2db1434e47b88fd203e43b4a0c88ef21a610449309035255222746ea8509238246f47688ed723e950f68768fbab2a752e4ca957ff8c7262eaa0ad41511fe65dc0fd81ff251e201ca0c99690fda3fdc2f59904b1573fdca0c98aaa82b4a3c40388f932ee4a5c7a999690fda3fdc2f59414b2ef65dc47e546581d65192cbbc6b721da5064a7688f6afbf399cbef51a391125a1a947c8fd28321adc94790ed234623e4a0c86b732ee3974bff943d1eb24a5c84788ff0ff23f2c3e787d1105e4554769946b0c625494aa4877320724d9cbce879b0f32095c12c933ca3473eec47d4f59a1da23f4a7688f6a87b5ffc94799771cba23e435b871d287a3d6494b928d234a468c70788fd11fe4ec42848eff21da50646d091e311de17840468f9a9eb323f435b90ed283253b447b558991fe207cac457ffaffe23f424d88f6adab5b546848f58a87b23e41f0943d23495ffe47c84e30e3a1adc8769419251e3ea447c92970ff246948d1943d251a5ffcc128ff7277950f677f90ed283250f46e28dcd1f361784a2988f6a51f065c0c897eea76323fcac487d125053c363fc90ed28323ef42ef85e111de04b40618f0ca9db0654801594d84565832cbbc8fd32ee23fc38e97910ff265343818e6111f243b4a7681ff252e54948d28773211e095c126825504b24ec48769646a76323ec40f98dd1f964724ac4995929de5a8414293b11dce222c7788329014623bc9478edb00725f1aa76d94d032e1adc8769419200623dacbbd97711f95e463fc90ed28323bfc7de85df01c203b42f08f0cb2ef23e438e9977252e138cbc891a4b2ef65340cb86b721da506480188f6af233bfc0468fbcb29b5fbc0c8994d11f623f435b90ed28323eeaca6c8fd329a5e443fc88ff240a5fbc87694190fa223dc8be99771e8653b42f59938af236534bf788fd086610c44bb819121da545cbc88ff50bd623baca6c8fd28325fbc876994d0d6e5064bf7851f2476064447c90ed11ee400c94b95250ff21dccc8d87a2b29b23fc40f87d111ee45f4cbb8f4329da17accb257e99ca6395c72d9280b2bb2df48be8b7aa47b363c91e527dabda1cfc534927d15e23dd2b09d50323d32c0c4798a7d11da299c9f1940f23d158ee5a88e752c755c46bc2873f14fd585e9dd9676a9b739d4a57591996b2625673a95e6a75733a491b93ab18f6)) (q (ReplayFast.packedGroup 6 0x508636f88ed28424d9c9bf97c12a915f3e47c85a32f9d37564778dd508220c1405296369b8337046da8dc111da641447e871d036661b447c91012d321b84b064db5b1ba23fa801c49b11de013c20883052176400ca1f8db52db164166e088fd093623b4add8fd5309a1fe4c718599320a523c95799770dba47ec75997ef2a6947ee4768fd50ff264b42cc91fb305156ee4768fd511121664add4dc191fa126c476871d11e206546e088ff0dc240ccad790ed287a23e4ca4978f1f5e3d4ca9c96d9335a377ca3d8ff71dbe23bc0538ef1228217f42ff92809b8323c447e8195093623b438e84fd31c66414a478e87255e37041c991f121a263fc940978f22154346ca688fc9b8323b447c85a31d3a5f3ac82c8ef009e104418290bb2de664128fecedb20e6054c8fe4dd589fa23bcb7d804f08220c14a018dd51b81565e9ae959f2b2d535640487ef0fd9494e66b8c6f29ee51cc929924f29aa4ed48618d012dfa33c48688ce7241257bc53e59ab9cae66aa93fcc6f24fd511e0ff9446af3f57dcbc952f9813a375c97c54479e76428abaccff71e2d370647780a5060a13f484b9905251a058c88a8dc1045a5d64a23581d88b260729d8d6fd2bb949fe93f8e2518f539866379243247e31ec7458c591e4d3896712976ca3e302741f0947ab02f4824c0b54298c324dfac56cb591efe62b4b6f5213b026484c79d536f8dc24dbac1acb67052a2d92ab7cd991b2e457a795ce511ca6417a72dce591cb6417ab7bcd8f1b22457a953d13f28fe23f447f86e12201582e47c808d2c166452a3fd13f11fe1b84476941928fe23c438d8639254e23dcc19941b2dee1f3c3e88f2b25a23c2cca1956ea8ff44fc47f8d3311da506447b983311fa126ca3f9835093623fc3708f53117e05bc1a099ad0f9e1f44a1482f723e2639c73098e327623f2c941965d2f3d60d63e787d1257e1b847a999ad2de623b4c1987c918b623e46058d0926b2325c53492271ef22c147f38b0d252e4a34c1a947b2e2a658cb8c8e65245e48d47318b7b31ba5c34578940923764104c8c8f272e8d50a6a0c816f0942660cadc86b52dd551fe3e088fea64f23fc3e088f8a57f1ad42b896eaa27f08ac89f574799ae31bc7459746b06b60d47ba5597ab2e50ba8eccc0b2ef64344bb65203a4065352ae7c8f929b2573c946808907f64692732c27504ee4182a35c7f728d539ae7358e650f415bbe1c98faf28f54c8ea7b8d352645374e0448dd3013a0f84b7791d8b15b611cb955057a2fa4a2a89fc8fd227e415c47b849b2eee1dc43f998aca0af44fc82b8ce711f623b447b8c1f257e1ef489f52bfa57e1f0499352bf8f8234d462c84fd18de23b4c3688f12eee4afc5bd8a6915e23dd424d87f30ee223347d09227192e47b4902843329de51fc9cd87c50f7e51ec0519073224e3b8cb0a9428a8ff3fc466b905f1a12302ca3f532791ee60ccc3688f128324c9c80585711ec162b67358e650f4262b4b0a513fa27e23c438d88890c72511447c905711f623b41c984fd28c255ac3b4900d27ce642a89fc8ed11ee60cc89f819511da506447b92bf1cba10cc8b686e1097a628435891f6a2db653447c4e5daf4e23e2c50c8f7093613f447c8393032a3f9cc7181fb252e6284a3d809d01464a348939824a64f411426f849b072606547f398e303f66614204840f264d398e7fa928aa27f1f24ca688f8b2cf1c6c44499669ccf1c6c44492d132cd40e627884d8a2774adca359030a0af23f482b84252f4d415eb3a88f8a5773b8486c92bab203222cc805397a72e4aeac21c8f72f3a13ec47e84252f860d04a4357c3af865e7447e8425308608b48f65843af3a5f0c47e943d0e3a610cc80888b0f821dc446697a92ad618c4ca69056af8723e41c9979d09f250f447e84252f861c747cc9032a24b309cbc84e9d90463a72bced79d287a449447e97d70e3a44ec8d98e610dba3d82892d12511ee23f481c98332f3a61b4478849b2eee1ffc73388fb28321dc4466913f2f523b8c7318e5d2b4245b480987c12ca2638c7f3835d240a23fc2fe81fb29de13f494d90731dc25bcc0518ef1308a4be289fd79d227e1b747b0513fab5e1f0447b979d11fa5ddcc3688f1224a4afc46687710ffe399c2d188fb287a1c7489f86b11e96496433a97a51d263a3474e86f7329a3a2495752bf85ee0b548be823f05914496bce87ff1bf6399c2d188fb0e3a449495f87c3255e4ad474e97cea24b23dc47e979d20721ffc892986d11e25ddca1e871d283223bcb7d8411060a45f4b35929d0d62400c94798d9251a449cad783352f2540e63de979daf3a23da8a7d6152bc15e76bce88ff0dc223e447d943d0e3a50643fc903322fa1c4c73086b1035e5bec3e488fd09365624a3588bf103e142446895391f96453c31894651fce5524946929720725c546ef9734a5fb1f443e792fcb2a35d0cc4a579daf3a1b8447c994d11f939a6981961526015cd6b9a947aaf3b23f4a1e871d2f3a147c8d9579d91ee5e748be943d0e3a40cabced79d287a1c7481988f907261fe447d84fd047e3afca3095b3229f1c744788567111218e48e6914f1cd26544b36579d91ee50f438e96fb22fa46cabffd67918c5516e586945ab3573964cd55979847e65e494557b982d25ee48d555358e3a54d496897feafdf506435482031fcd49868f9986ea29f) (q (ReplayFast.packedGroup 6 0x56bc47c82bb05620ab40d688ed0e3a1fe4ca788f709365bec8f89303301a523cb20928111162224bad8ef11b4d3d0647788f71e824caa97ec71b0dc24bf47e58f0d325950de3e887cf25b53d060508f409d3b3a74a1b87d10f9e6232a1bce9d11fa50dcc6e86e1297e4a64993816f092a109484a88f6a64f4c9c3e887cf31ce23dca9c88bf11e206540b78505092a0d0486d989f23e2566c8c592052b46552478f86311f963b8c9d080a328f63eb4aef92971f5e103cb9b8457090e49f26d3c8f11dbe4a346d38fe6a53352fcc1988f6a4cb0ce4cd4527d832a4a8ca6c93c0afe74d5c8ae5437a86e3a74bf986670cd23f2aa1bc8f718163a74370943724fa49948058fcaa4fb342460f8b7b15e250447bc8e9d0dc250dc93e9963245e3dcc47e94bf31ba4a6447887c111f2207c45f96f319ae57bc53e8e8b18b651acaca8c9726b231bc58297852dbe441cb869409208248fca708fa7092a0654c4f83410a0a1094c8090691df6601c8c78f9310da5ccc70e4fa79a6656247d388d132323dc46098f27184e31ecb7e90c2a86f52fcc1988f6ab2b23dcc6e8e9d11fa519cac487d10f9e3424a358b7b15e25044370959524fa658c9fa970d31ce2c1494c998928e223e4745884911a254e462d8b51103e3e9c6998c9711e206549ac8fa1117e05bc2828c6f068257bc7b88a7d19ae5524bc286370c626464759950f29aa4104757923f11025384a73978b286e1b8438e8e7732ca64dc9c9543794d2482460a943718f6323c6059252ab2b63749f088eea54f5e7495358dd9d3a6374aca5757a4565d5a9dad2db2209565666b8e9d11f6565437092990f8223e47458c5b28d63e8440f8b7b18162bc4a088f7924fa658c9178f7319ce31bc60f8c97276a23c447b88fd0936307c74e88bf0dc223eca5f959525321f0447c96f3310649f40ca935915e2339c5bd94672f863beca3f8a7d0fa21f3cc738b05313e34248c796ef256e028c80f923b2ff212f4839804d31414ade47c8e8b18de316c60594111ef2658c9178f732f0a5b7c883970d2812410491f8f55192e22fc370881f2de6620c8f88cd71f42457cb6c96ef2f023fdc96b98230fda1d1453492b716a26464aa48c130c6e309cb9596fd302d4ed669995891f4e5c644688f712e1a48e47aa90412f0248fc63d94e1191e4934a7b947319e2340468493b4a31f126c0ca81632f1e07ec8c7804d23ca028c13a907323fa3634c8e51e5a3e251ec8f298af2bee0dccaef5595a97e60cc47b51899dbe0ce48c44e9d91ee23fc47e8e9d30da653447c54f3911218e438d822d0dba1b7c7e88eb3211e55ac3b4960325a24b3cca1855d032a5fbc34c5007a00e58aa8d0c40b2341412e67c8cfb26b6117cb9552c390da65aa74ec8fd11fe3a7496188f90726550a70ec4f9072647c421298532dde3b7c0518e1d1c32449c825804d29e537be47f84251b1a37bc1208f1f2b2a623a961c8ff1d3a52fc47b877111fa109427c849511e206541a090db30a6484443692c332d63c7c44595672e6e39e40fd97590f8a5e4ca0e9381a24e456274ec8ff11fa3a74ca688f89df7121c77d547f89fa0e4c6ef9403252e126c0ca926102d263eabe1d7c328fd3a7647b8e9d11f623f4478819509364e0480f878f0f2258543e1980aa7033a7447e849b0fe64e043b888cd11f623c40ca91d32b621dc447d88cd11e24e0474e91d3240a53bc47e88ff08661f14bac849b09fa302c7d08cd719ce065469a94bf16f63e4c89387c31a123f443df80a32f26307c73a947b212e0dc41d79779273556c690295b12c2a3c5ca6a97d30f861efc406980b2276397c39d929ca3a723fc3e288fd09fa474c7c99638a7371fcc9cd905f18b22bc4a088f7911e23ddc7f3996303f64a34a1c972b07e64cbc7978ec114fa29a47bf4e9d91f623f4478819511fe25dc47b849b1d3a407c3c7879131da1f0cc054e9d91fa23fc47d938111ee13f424d85130a3225dc47881952eb21f143df8e9d045a580c7e892f91dc66274c098771119a222c378956ab02745bcc09835d2f3d3a7647f88fd27021fcc3df87c31e2e20343e294d511ee5d6447d84fd093651ac289851912ee1dc447881952532639c8188e9d1ec23b8ca2388cd11165f54ab58e5f0dea46c2a23d16f06ba3e4c7e892f930265e7e0b1979f23f9604ec7184fd09360654c098edf288e38cc19a8eb507ca387c70d97932f62460c0b492a31fd149f693e8f76a70352fcc1988f6a713222433386692711430e64790c327014f8618293e0a26f140c89b54bfa97e637447e8dc111f623fc21290db11ed52fe47b88ed1b8223c4a5f8d332c9a1b8438e903321da5e5447e819511f61254ca48b7b14ce489c5788f7532c64d6458291bb2dbe441cb8690c7327a335c3fc8c6f183e53249db99872afd4ede4778a7d27c6523cc518b512d625ed42829209335a30549db8c9722be448c68493aaac9b370447f88f7297f23f447d842521b555fe208804f06821254abf916726564ef405094bf2a7259326e0cdc111ed3cbe6378c971e5d5f3eca992809b8323b447e8dc12f2a23fcbe7986d329a23e2be7c8ed1b8257b436e871d2f9e370447695ed045a5e5447e88ff09fa1b7ca608fd1211e1fe447881950e3a47c4a108dd51f9a4d94a478e8725b64ad495787692a926584a7786ef21163ef47788569206d) (ReplayFast.packedGroup 6 0x304aad3cc351e561e543c995a69f773a7470199692c3629a49e08ce7183e664c47b98e3032a126cbad98051f421f2447f997916f62c149158a7d20d64d64586970732c648bc3de8c5b11f21f2cb7987c71a6a325c6848c0b1ee63eeca0c97ef308653b4b8c970d29923d5482095cf2ade5e048e58c632dfa309c609991923762bc4b04855d1ccd573e47f85130a321fec5348e9d32f22dec47c8d3526b24cec76f95cf281e02241fb966929062bc425994f3210d3eee5bd8a7d1f762bc4bc296689f7764b4b0453c1b00a23dc24d9993032a3a7470188ef0f7a23e4b7987c911fe202c908842527823eec10081fd009a48ec74e9993032a1f2447f84fb02de601490888f709365d6cc7187bd11f25bcc3fd8def09360654bc78edf1b9660241ae8eb7011212e4a41523bb2d24ef491d98ed0a32601c89f929b1bde623c26d9394b00f1094908849b067a53e4c038773258537be47f8425093623e419b980710da555470c8def010653e4c27566998b648ac8358b0d2e0e658c9178c0b1ee65b7c883970d2812410453488f916a264647938c132396318cbbd9209267602342719552b00b3a743e488ff11ee23ec0b794faaf1f126c0ca913eb2f3147ccbc4e0391fa3a747019993032a0c1474e87c911fe47cc47b98e32f1e5534c6c92a1224e61bc8398f87040246bc76f8f950112601491d85190a261ef4b348fd726896016b0d9969093606543f987fb300a120c28c85132cd2573a701c7bd11f159a620696691c0656aac02c1c303824662843d0873009472e66b9276b32723c438d86391d3a664c33091cb0d4a23c438d863932061f1cb0192f2b3273a74cc988f111fa1c6c31c99031d3a1f1c3e593e72c11664e3e488fea5fb22348b7513fb3066024026929ab087610c89f515da2ba318aa14c8ed0ac650a274ec8fd1d3a4bf4cc98f412b6a501421288ff240a64543b888f9084e10a4a0d993f21da499cc2788f6a80b23f497e92053326109447f8f412b6a23b44449405322a1da445f86392a92159ccd5949b291e4bfc95d86030c021d14986593f8e36109447f86e1327e1c4a97fc8ed0dc23f542cc92feab6b23f497e9993084a56bc47c8e9d11e256d4b2284270852499ca7a88f6ab6b3d0447688f11d3a23f497e9993084a23fc37087d10e3a1f3cb2092052b5e23e4a9c88bf2b6a109c21488f7035a0bdc0b7984f326e60427a0c8fd25fa664c2148e9d084e23bca7282ff1e81664ecc994490f8223e2a24d993289247ec04686e125fa481445f96f32f3a4a9c47d88fd1d3a06b447b849b22fa61b444497f70ee65f3ca0d82f730b2613425e84cb3282652c8d3584db09a3e92be7d7cf1d3947eecc992fd240a22fca24979d254e47ec47d579d91fa664c47d92fd240a3a74b79851f2b125e74a2495af08da145c28e82b1035a23dcc19941b32961f443e792d10e361b8438988bf11126134b058f5d0bd66632bcec8ed2f3a4bf4a24999311f6481445f91faa89323dc74e8c0b11e245f468495b31d3a23f4a248c97329e23eca32849b33264bf437095af1d0e1f3c3e896f31ea63e8466b82f711e20b5462d8d3326b2339c0d682b70a3a145c2328de9328a0cd41ee971507a261d495f98b89d0f5124c1988f6a893653ca2488ed11f6664c97e92050ff23a1ca47980d117e5624a3592af110240b43e887cf2a924dfc3189788a8933a7447b97cfa2fa5beaca7ce9d329e23f4cc994671d3a56cc478599391fa664cbe7944911f1653e8be88f6af9f23f4ca688feb32723c447f8e9d25fa23f44bb88f711fe0bdc0d6917d2a2d4bf697e90db11ed4bf647e92fd092a664cbe7994f1d3a06b49088fdd25fa3a74add964511fa653c0d682f72a313f76ac488492a8e222c8b952fdb3265f3cca788fb254e4bf4be788fd1fba653cbd34fdd91f261b447b52fdab1261363e787d125a2207c45f86e111123d74c968edcb3275f3c47e999311f261b447b5993b29e5ef474e55bbaf9e56ec47e99932f9e653c91d88bf11da18e44448567309a1fe497e931910523f7495d8e9b2a9147ee47691fb1112159cc26949b2602199c7389966b327653cbe78e9d26165ef447c5057911645cabe7d7cf21b623da9c4c7c111f15f3ebe7938911e223dc74e88fd329e06b482b823d0476647282bce9d11fa653c0d690573236523ccc957cf91fe653c74e8f91047e0e4c8f688f8ab4f4abccb5538991e24e24ca788fd2476569cc1988f6ab4f23b43fc88f7103e22fc477994f11fa3a740d6917d3236569c72a93192f9d4e26477994f11fa23c474e81ad11fe3e441ce997f225d653eca790db11ed653e47e8e9d0a3e23fc45f86e1035a562440f87d10f9e653c31c888927123d7476e8eb332864b3c2ae99672fde126c47b594f9d3a23f44789359329e147c47f95392b121424ad78c5b11f23e8464b8d330a2e147415b82b119ae06b447b849b1ba6342460590f732925d6cc3a8edf2db2339c204816f303a614a87bc8fd1d3a147c47f994f30661f3c3e886e12c82402c38a90f71d66535287bc8fd1d3a147c47f86e12b5e23e4ca792672a725624468881f28d622fc15d90f722765eecaa487731e3e42dc95894f4b0eb307c47b8af1282223c47458c6f160a5d6cca58f772eae457c6ef971914fa48d4bc2996d224261d2ca7c8fd1d3a147c47f87cf0fa254e4ac485090dc2)))) (q (q (ReplayFast.packedGroup 6 0x408cbf09148a107125cc2c4e8391da422c7708e832105446e88d8f351dbd53c6476856711ea1c8c3fc98511fc6549ca784fd591da1c8ccb287c11faa525c3fc95272e623b3c7a7926924b616aa9a2c8ef008a04d4a295151aef65bf48a8940ca23723bc098911a9faf304cc355325a64a23b2c35cc1f184e61aa961cecb0f41623e7778e5b2181601ec03972c9bdf2cf4bbd96fd2ade396c6f7513f91ea089417c90f0b00f395c8604eb7983e3d52a5ccb03297223cac04d7812c2e55bcb7b963d2bcd372ea7295c2ac032c0cb0088f2a9e7299ca7988eca10f2c0c4798a6711e22bc48dd9086af1f5394794521594ce23b44778a7d2429573e92094d729c2573ac35cb3d14ce23b4b7e97a31cb65a2c86093d730d537bea09963a9fcb299c7f288ecad9b535cbe496cca4772a4c54893d70c265cb27fdd5df066a3fea8eacb3d26ae5a34c1a91d4a7734ee48915027967a55bcb7b8e5b2c7a504c81354b9ad4a55bcb7b8e5b282658f4b538a9315224f5ca5c972caf7323ec67397b8a10f5b6c9d19652a9e723bc53e93e32d15588e637927f18c653dc63b96b7295a4d6cbf78ff12e0e535c7ff8cdb2c45520e73a97ec9ccf29fc477988b29da2a4c54893d729724432b00c8f115de447cb0058fd836a63f28e5d4c32ade5bdc8e555cf99b6573a8e5cebd214d3ece7d988f4aca7299c47696532db540062719467084a4002937d33129ee3c24937927318ee535c93a5215a7c6485293accdd2ef263cc7d08cd719d25fbc93a51739cea2d4459e8a6711da58ecb159653a6863df4b298e5921814ce6838933922e55cf647f851f0466138c82255439a1223f481f8cdb2a865de447d8ce72fde3e84b9e55cfaef263cea8898f2a9db6254ca893a327995fbea3992511f4233a281fccdb2ef240fc7d094732fdd40fe47d8ce91f32494467692551a0640fa7cdc5fd1f35633e91398ceb08753dc78495112e4a5fbe92a8d01207f40fc7ff56098f9e23fa7ddd85527e94f0682093ecacd333b47ff8d03207d4fb66378e8b27d93e369118ffeafe7304c730927f1f6d4fb691f93eca49f3d5463796171826398461394e1249e52b4a7b93312fe649fa874c431086643a2909c1ff03f608040fe9212b00360047c650e9a1d223d2c02d47319b65c1cbbc9804a1d341d487455cb9c06572c47e5119a95a3404866924129ae538466d951119da44627d4d6f726424c8ab25c4a32c95367e20880a527194ace9598d9f1f5d592e180964a9e0323e47809395233d3f0e0618fc2b2f765ec7d45277a0ea41baad3d20d29554ebe9d78f74ac4733b4c598d032199572e47a823f2b955ee6a568fa12f71586e82f96caa9575ed46098e61184e5384b7e924d24fe52aab56d4d72c564944b569274b27b433466e97791a015ee692697b8a7db53849f65865b0ca449c6ed58f3a4aa63ca9d7d3af1ead5ade9218c7729c265e4b5b575b98ee3cacb654f7b9ed64ebc86456b7a49a53dcb5b5323a47e4cc4a709322af735c1c68097b91ef5493e928924ea09b413486654abae0e53dca558f7ab00b34047ff97b9a19a62caa55d4ab31654fb699893eca09b3404b84ccdb29494fb692694f724aa52b4c79cfff1a0240fa7dbd4e129ee4934a56924fa4aa34047bd903fa19a488a90ed21d191a40fa7b3cc8b1ecd5446a88924eaef354446795473a8e6493aa52d47319e565e663e8c90a48731ec921523198f632427bccf79246148b69169230a45f3de4917522ba45648bac7dd22d245d49566999254a44b34cc91252239a66488ab83cd3524a962ce69a9222a313462447d5003a00623caa44d48911f136be6d788f0acbb1424b2e53b5a76a23d289bc307226d3b6624b8ed8b307660c47953ada75a23e2ca1ce473285439e87398b2abfb57f447a5851b0a223d277dc5131df56536ca688feac27584c47751e9a3d223ba837c35f20dd5c6e281971aa33708a48cd53cba79623f274fc2351d3d4f367bf93ccb03f08d4c0f4f7f9eea3dfa9b9d3731db5432686497069df3219c77c5993a0824902701c8fd1c06664c74e98fb0f92402c47f9979294a60cc47b54a5b13a5292c7dce0333263a74c7d87c911fe1f1c3e599792ef163eecc988f731f63a743e488feb1f723ec24a816f032a23bcc7d81fb060a013caa684251f6e63cc9f69709209a4a6c04c986f2d465ee41b68ea69c0723f447b8e0314fa41accc99359160a2c34b8399631d3a1ef462d88f90f961f1c3e48d3511fe325ccbc98e316f660147d0975b21da4a749688d0915e264f460597852dbe441cb8694092082586c3c892b5183e335c7aa962311f25bccaa1562399ce588cad3956f2f0249dc63196fd184e6464609561b9d3a380c3de99930f9223fccbc87c70f965d6c876929d25a223dc5bd8a7d26b22c1457897851a1260147d096f31a6a325cb0d99692cd23a743e488ff2de61ef4aa188f8acd3339cb349623893606540fd8fe72832588abadd8051f423a74cc98e030f9223fccbc8b7b11ee126cc71819514fa41ac9ac8b05161a5c1ccb187bd18b623e43e587c71a6a325cbad8c1f2782339c7dd8791256a58246848cd715e264f460597852dbe441cb8694c91eaa4104ad3956f2f0249dc63196fd184e646460955a796f641ac586970732c65e14b6f91072e1a3d5466b8fa11dbe3bb4ad3978124ee318cb7e8c273232) (q (ReplayFast.packedGroup 6 0x23f487890ed2f3642b4c338a67244e2cf47ea8c0b16fa3dcc476924b2e7a23f4bcd88ef1cde3ec4cba94090d022c645a2868511f622249f18a7d11ea0b3c40f8fd318b64104a0796911605503ea07988b1e6e394c72b88a727b93cde4768c1f1816304c61388fb103e222479b8fd319ae3d5447b84e3192e1fe47d08ce71a12422ca658eff28465f24b7e87c92a21619e2719044a15b23b43fc88890ace23bc47e88f929c654cc80f88f7207a4c9439a86770d0a1cbc34090ad30ce3cfcc1450ad8ee22224ab5908f0ff2159c3d090ad240a52f2856c7712ad6230c3fc88ef215a3cdc9578e6b1e5a20348465829a40a3d22992c8ed29c61e443fc85672a661dc444497e7264a4abcc1492b50c5e42b2a88cc6f1cc249fcaee94e129ee54449ae4e6f89c623b43fc88fb1112159cb9e88fd2f3623bc87888f5059e46dc77f96e104ba3c7c73788ed0ff2549cbf388a727b939be1c9826d21395cf647e973d0a3e23d4c3488f91cde6532c1dc8f10e461fe44448567307660a2bdccf0919ae5ee2961c8f1111223b42b390170eda4b0ab9ed73d11fa61a473788f909c64112c34c8ed11e21c8ca7198692d7e23da800cd0924825dd4a7b9000ae7b23b4478973d11f223dca71901f11ea23f47378dcb084a124cc7e91752f19372e4768dcb27c6325c6058a67244e2cf49258aef27ea2df4b8688f12e7a23e460f8f551faa48d4a048c592082538c68488fd1cde23ec6738fa1320623c44768b05160659bcc345903b20623b4478973d11f223dca7188f511fa5a1c93488f3222661a4a01950b2d4206d4b175269ae7a23e46e588ed0ffe23c42b39533192e302c5339227167a492c5778f7527ea2df4b868c1f1eaa23dc7ea92352812316482094e311fa39bc5a288892d0e23cc581911f30d246ecba196a124d260247888c1327aa458cb0d590394fa4f34c8198091826309c7678c631d624f52b0dcc272c354f5668492412eea53dc800cf0919ae5ee26e5c8ed11e25cf447c88f729c623d447e8e6f11de5a1c47998692a165a840db81b52c5e10c48ff4eb1a226335c7b3586991e222244768567264a61a47ed573d91ea23f4737973c9ecb23b43fc88f12a4e5f9c47d92af1112159c7b297c69cdf39bca3388fca6bb52b466d8d0126a24da647d8ce71f424da2b53caef11e2302cb5396a5308e4d74be452c59b1e4b12be3d7c711e139be66b8c0b14ce489c59e8fd524962bbc7ba93f5246a2d14478888911da159c64b88fd0ff240f47378723292e549c6848eb111ee307c6e593e30f925f9c3028c6f27a25d548008e8b2b2e5cb447d8ce724724f5462d904130f623cc582849b2376520c7aa9781266253dc88c8c7718c65bf46138c1332a248345bd8a7d05f206b485f8411009e61926e5c8f711da23c4391949711de104447784fd1b9602947f1993511e661f418295fcb0f74e94c3d4e6f91ee39bc6058a67244e2cf492593f516fa5c344768c1f1eaa4f8c7ea9235281223d4478903d0ff223f464b8cd711123e64745839311f63fac53e8ea5320659bc60993b92fce525ca938c270c0a4f54baa8c5b2e5a3c9cb7e924118c65384bba94f72a8657743e48c6e9d4b23b447888fd1fd629f41c988f509fa302c5339227167a492c5778f7527ea2df4b868c1f1eaa4f8c7ea923528121fe464b8b4511e62c0c88f91bb3116304c9dc8c270f9239848f894e1281a3b3caba927f29ee550a737c8f5207a372c47e4febaf4e10cc21888f5217e4fe47f557c7af8e18d47ed4feb91ea53947f54dcb91de0be4bd390bf086210cc6e59990ad0f23d447687f911e222242b381ad0936013c17f90252d42032c064952720e6583cb4393791cde3b8431a8ea51d2e3a8c8ce8fdb32f550163fc960f0f455a86a8587232a414b166cb92c5128a5a82b01ca6714fa3f948b2577d9cea2d4459e8a6711da29f47a88f7d2efa2cf4b7e977b2ade396cb01569bad3623d2adac2f7044a4b7272cc8f529ca409281ad6f7307e53729ebca6732064f5c59e8a6715de3dd45a288f1311640d472c9596a06b2cf45338aef1eea2d1447888ed320640d4c45554b835a552c8ed53c1a8123c9c9e04f418a0a4b12c03c2f7214d5e8e60f8c0b1e6a304c6138a7f167a299cbd1980727ae3df2c03cb3d14ce3dd45a28b59181623dc47696c32dfa3df472d9806a7cf0b3c0c8917eabf757ec47a52f3868213e422956e9abea5ba2b7fc505044a0bdc0b782912dfd624ec4988f6b1af635c5785603acf658eac81cb3d15de4f34934525b809a4d1a934ce752bcd5a7eb529202a42b2d44b529215222b44548af4df1a96223b46f88db12d3e487a7a7cb3d2dfa5decab7942f2c753b3eb7e977b2ade396cb3d976e9ecf31bc6058c1f11ee4c8c6418c8526ae60d43f3972d2bce52aab61cc1f2d864d7cbd1521998ee5bdcb65557598de302c60f88f724065774b5295752e59487690e921918b23a2c7b34f35967a29fcbf05483967a520aafdc2cf2bf5520eba19482afc33dac5a28b59306a579ac47d2dd1dbd459e19a99a89c27384c8b355cfaede5a92ae1c0cb2b853f56925922eb0a34d947e54ded9bda3b7aafed34520b93f8e47688f5202219847f195fd30a21d047ea5027abea409cbc056e998264cc461394f72dfa5ba4ae75151aee25bf48a8988f2edd45466058c13184e4542811c8ed0ace) (ReplayFast.packedGroup 6 0x421c6748fa119ae51ccc029707190632149ab8fff0fce4434b9698b324524874c9e54c18f7a424677788fd28ce653447c562391f6339c7d096b6a10f299c9138b3d24964fd4b868f2718263c8c60f90871fae588ab73d4032dce557c848562399ae588ac45c97721b63e845339227167a3f54605851f16f63dcc9258f7527ea5c34a049041168a126c0ca935918de325c28c851328ce2c148dd988b1e4e5adc631915114fa10440278fe72982484a826ca67244e2cf47ea8c0b1ee6492c47e986d15e23dd49fa970d281241046378c1f1eaa2d145ac980924864d6464b8d0911da60e4c498a7d1ea23df4c458cd72d86304ca70927f18c653dc63b962319d23e84a3998052e0e320c642935723aa3ffc3f3972d2d4a62cc901904cac4731bc6318c7724fe53dc92194e12c465adca568e511e563dbc9ab8f332d5949c69389908ab233a2cbba5805a482535ca709804ae070b3cb8155b396f66574ad94f679816307c7aa98091ecd45466058c13184e2cf4533915111d95c0e8be95f89feb3fd4afc586796f65b0a777ceef2e7a23f4212986721325d941cf92d911ee5c0cac8586791fa10943e094a711f13bbe47d88ed1816299c9138b3d1faa492c47e8d091dde619c5bd8f731cea545c5a897a12e1a5024a5590ad329a316482093232bce2d645a28f751f624c9457850ad8f7a52ae77788fd2c1a23e2991ccd718de23ec7d08ce7192e302c79388f72646320c64293570fce5cb460f94aaaa2f39d4c338b7b1dde342447e8a67244e2cf4925951711f231645a897a12e1a42b447e8c97167a299c913911311ee5c8447b8a67244e2cf47ea8c0b1ee650248208a7f11fa3c9c8008c632f4657647eb50ad99ae42b4af38f3516b22bc45a298852f8942b66378a67244e2cf47ea8c0b1ee6502482088fb1f42339c64b8f2711ee4c8c6418c8526ae1f9cb968c1f2955545e777960d11f95c86af38f3516b22bc45a2986d2f895766c368af0b0cf23f4c33973d059e576447e973d059e619cb9095f922fa23dab90c8fd1dde5c84ca68c5911f239d466b8c6f2e7a067c1678d0911f63e8467388ed30ce325c6058a67244e2cf47ea924b160623dc9fa917d246a545c89890ed11de29f485693e315e24f34bf694092082307c7d48f2b269e569a7d4cfa931324d0c6058c971ccd576647995d92bf1399e53392271faa492c9fa92352fda50248208ff126463c9cba78b5129e562ee36386350cc262ea7d4cc5911f231bca558f271f515c86b908eef2c1a23f2b90c7bd11f13bbe77788ed30ce5cf447e9721033e065447987c903461f3ccc88e671dca4d94ac14eef8f8223e2b90d86711fa23ecb9e88ed207a5c84777912f0f920e4c27e923d30ee23dcc7196d91fee589445398411f9548f6476973d30ce40f4b9088fd225e1f244798e67203a6142897d7a7086610c489788ef11ee45f4ad988f3203a4d947e55721b0ce342447e88fb1f42339c4768c972e7a302c5339227167a3f549258e750f9231bc1c98e8b09fa335cb908b7b1ee648f49ac9877160a4ebc5a293f52e1a5024c1e88f7183e47c4c718f5531ae0c142089110b1af3f949b58c132772309cb1d8f4f23b249fca7b911918ee318c6328c5b31ae485291ec8ed2e7a619c47e87c92e421f3c4798e6726ca1f44ac1583d89fa0e4c80188f6b0ef23b43e78fe330ee4d943e89582b0ef13f447780a5060a0a14c3b983d2dca48f414681e903ce5c6c47b88ef060a029427e83930822377ca29993507b641c46d74e6794ce489c59e8fd518162dec7b9924b319e4fd4b869409160623cc7f18af123762d1447b8cd71d1631bc68488fb1f42339c64b973d11de29fc7338c131e46448c5a891732ef6476493f94f7223231dc6328c1f29715c86bd38431086613f41679537225e23bc47b917d2b66466c479999120de6614ba696ef1fee3bc4b90561391da23bc9f18a7d14ce2d147bd9612b0cf2df45339227167a492cc338af127ea5c34605973d11fa5e6c53e88ed11de4f8c7a8995f1f32316479388f90ee23f547b9940918263c8c89193cd11ea067c68482cf192e40f4988983526b65c74b15977b18c65ee4212930f2f32335c47b8f67323633a49088ea0a623302c62c8f27182623e462c88fd21e243b4bcd8b7d19ae59d464b8d0911f6339c7d08f67192e444c9888c1f2c364002bdccc131e46342480091131cc249fca7b97b8ae3b5c749a1920a9f333e642719044b2bf2bc47bf8b3d29da657a7ccd73d1f3223ecc3388fd21c643c447a819f059e207cbd394b110d61f249a88eef0866130447b84e31e3e54c412e8085224e41cc6d18d9d225245fc230949d1b7209acb775351914e5522a58d7a72e7a23d447e979b11de23b447b8cd718162df45339227167a492cc338af127ea5c3460f8f55192e3e6447d8fa119ce3f547b9940927c629f49e68f5121c643c4876819f1a120b3ca5881592f925f6c3e48c6f1d1648fca70924d1cea579c6098c272dfa49fca7b94ad1a024d449b48cdb24065a94b1591732e3952c621984c9098223bc47688f70ff2138ca98825d29623bfc0428df1224e41cc2308da31b3a45fc6fa87c9293a36e476f96ef1de25c548a3531191de202c9885867ae7a23d447e819f11da619c7cc88f920d2538a7ccc8fd1f3223d2987c8fd084a4c3a834d01f20d223dac33c8fb2e7a))) (q (ReplayFast.packedGroup 6 0x23fc9c488bf2bd2124c477948f262e3bbc7fb9823203e54748a74eefabd223bc47e84930a0a0d0447695df01463bbc249835f224e54040b6991b08a621b4b994eefac2a416c980990d1ddd4c5e476930b1f9e23d49bd88ff271257a4477948f16a2307c47e84930a0a0d0464b819f1a121fe445f8cd716fa302c533922719d24c5c7fb840f0812608c80f951d315e4f2cb0a93d1090e4e5c7f6918b1ef205bc0b38f731606633c8f48fbb16b25c34ace94091eaa304c9dc8c272fe6493cb7e8c5b267e417a98bd5e911de23f42498505068223d40cf88ed2bbe028ca4d905b321a4c5cc62827b2606462cb0a9396a93714141af912702da4e827e7d30b1f9e1f2447f4fcf91ee4c2c47f8fcf11f6207c45f88ed29364c2c47f8fcf11f65fa447688f511e64f4c17b93a928be5f245be8c0b14ce489c58293af32c648bc7b98fbb2e1a50247d08ce72712335c9ac88fd1a12325c89280a531b2013c20890f3266a5394a8593bea66b23b460f90f31eaa5394bed933502464fb430298d12f01449664b8b7d1816299c91388f3160a4ebccb1922f1ee63eecb8694091fca646460f8c131eaa448c892549b91e21cc447687f911e218e4444949b2a4e39b27e7c8f5261623fc7e7923b11ed3f3e47a88f305ee23b49e9930b1f9e452447b950b0a0a23cc0b788ed11ea4f4c3fc88ff117e513c1a084a111de523c98193dd11e623b447a93d305ee05bc7f49983068214140e088fd20264f2cc6f83732b794f764788639111223f49ee93db290d48ee28288f302de23b49e987f9117e513c477948f247623b447993d3289e23bca4782f726ee0d04282816f271222fcc9b88fd1cd26044232888b2cb6207ca8e9300b0231414c9795012de6604291dc8f10e6218e4444952727ba436c91d92709cd357149c99822a7b7462c91dd205272d5886b7e962124754f4e0d7819127a5449689293eca4e323ec1a084a123155176a6b945d24e14c4e98988fd11ea4f6c0d6849b2a1639a2777d8c51f373e6c476564785ee591a98cc8f314ce489c58293af1fca23b447793e314fa47445ac95b32bcd4ca63b49328aa37546c98c8ee09f3716747cd58d1b1a2316ac24d8492df94c2e98588f6a4d7136c276926aa983422c9bf4f1d98de3a2c78e530ba6165304777901b1bf623b4b4e88f30f7a3a72b4ec7bf2d394c2ea608eef20361ef46fd88fd0a3e3a74479967511f6402c7b0501ba9823bbc80d930b11e1406ea6087c129821ef447a901b0a3e23f280dc8f511da530477788fd033e59d447d901b298223b447e8eef2cea23ec7d08ce7192e299c9138b7d26162bc47ba998918165c64b86940919ae34245a884fd086610c4b1488ef14fa3d449f191d116b2402462c90411ecd406e80d991b3329530647e94c128ce23b447c8eef117e400cbca937b033e52dc78d87c92702207cba088ef291e628c3c8951d255e55243188fcab147530447688f911fa519c77790032f2a4deca5b819f0f921fe43e78f1b27025d044778c1f291e4f8c53e8d093146207c1c988ed26f65e540cf94671e361fe424984252bd24db41a09057207223bc26f959b24124c0ca85914905f64ce2c51cce71f42335c27e839323e23a2c6378b7d192e316c6058a67244e1f443f688ab2fe25c54578942f1eea3dfccb19107245e48d4b8694092082628c40f88ed26f622fc9ed928d2a164c0c94095e1255e1db4765888b2a92443ca2158a39606628c6098f27184e4cc4a7b911918ee318c5a8923aaa3b23b43fc87d10bfa3acc9bf86310f321e5ca8e574189fa0e4c0cf82f91bbe5d04a9080cb01923b641ed83df29fa5f329c0c39311f610949b6834120724e0426f959b081e4ce2a5bc8ed28ce400cbca937b033e1fe4370917d1ea61f241c9964111de57bc20882f92856029447d94b726a63ca4c6a98a532a650a41b894a0ac831b84476871d0f9e1f44b20500391e622fca3388ed0ff2400c47987c91d39400e47a93db035a542c3e4839309fa400c8f8948f2606583440f92811de24734cb99462ac1b23ec0b794faa70313f48f888fb29f6124c1a0816702da4624bc99380a98323f4ca688f8ae473af4b918908a073136c81c520991da1fe427e931328c24c02a50c8fb2bc2528487f9614a6f74dec47853d3a7a623c291dca6711da5bf4bbd923b24113bbe47b8eef11fa519ca60960d18b2302c28f8b7b14ce489c59e924b2f425c3473a8b512122633c5a28b592bce3c9c8438a7f11de3f547b99409208231bc64b8d092e7a5b9c7eb8c6319ae588a848d4c1210e23bc5339227167a3f546058eef11fa147c5bd8f7324965e84b86940928ce583462c904118de42445a88c9712ee3424c3693e121b62bc46738fa119ae3cd479396b72f46318a843ca67244e2cf47ea8c0b1dde23f428f8b7b1ee6492cbd0970d2812519ca60960d18b2410463790911cea2d444768c971a125cf49f18c1f1eaa421c6058eef11fa147c5bd8a67244e2cf492597a12e1a424460f8f5511da4f8c7ea8f732812519ca60960d18b2410427e8c6f1cea2d4464b89771a125cf4c36904d21b64b145788ce71f42335c7ba988b168a2d64af3980918265adc6138c631bde5bf488a8f50a10f23cc58198cf20762d145788b592376579cc048c131cc2309c6f7927f18c653dc63b8f09210e31bc64b94672dce335cb11508794fa) (q (ReplayFast.packedGroup 6 0x448c73088ef27c61fe4478930b2cde5bfca9395972ede5dec93f88f3092a36acb7f970b11da1fe4478966f2fce549c64b957529ee3c24a2592af1a124332a25cce91a12610aa52d30b0f9223fa85cc8890ed242e2ae7cc0b2b2e573a866cfa118de23fc66b947324aa3ffc91190cd1a02529466d95dd0ee2512a8c4d27f23113f0647b930b11fe1f2460593891cea2df459e8a671f82633c5a28b5116b2579c609922724964fd4b868f23192e335c98588ff11fa53cc77e8ce729da3e8447a82cf033e54847d98d091faa3dcca0491231cc2538492692551ffe488c8668d01295a53dc93f82f92932147428b8c1f30d6309c79096fd186655bcb7b94dd21ce4b048b4903d2eaa413aa76d30b11fe53cc77e88faa9e74e24a798fa11816299c53e88ed11de4f8c59e8fc1319e2d144798b7d16063f94a768c13244e492c9fa970d2616307c7aa8c271bde49fc7ea8f732812448c7308c9729ee3c2466b947319ae3e846378c971a1249547ff9223219a3404a528cdb216a5772a79cc0b14ce29f447688ef27c64e2459e8fc1319e2d144798b7d16063f94a768c13244e492c9fa970d2616307c7aa8c271bde49fc7ea8f732812448c7308c9729ee3c2467488fd19ae39d45a894f32c56389447a82cf2bf64204684969f27d957ee81e88fead3f40fc9ad969e9f8323d447e819f059e3f04a9095fb014a147428b804f0822126c87994e529d665fc873847320313f0698588ff27123f0447d881f1f42339c6848c9711fa23d41678b7d1816299c9138b3d1faa3dcc92588ed11de29f4b0993e3220e307cb868f5528124f6428b851d16a256d473a82f716b2579c60993b91cc2309c66b94e1249a49547ff9223219a3404a5694f724fe5b0cb7e96031efa30ccab796f71e56457cbe48b0515e24b04776886b0c6a1b1c32288892c0a4ae48ce53d991ea0b3c9ec4fc191fa23d47e095fb0192032ca8092cb01924caa7e0cd0911fa126c6378c9711ea067c9c48b7d1816299c9138b3d1faa3dcc925930b11fe584c8838c1f2e1a3d54a048fc11f422d44ada8e7505ee05bcb7f8b5922be647c66b95e72fb65a3cb7487c118b53f061a088fd093623d40cf82cf2c8e56d417b816f21b64efc9ec8505051a647c7e085170a3a462c8529135081264328c4d4f72bba4622b58d6f71e565ac281ad56f2dee537481a84e72a625b840ac952ca27f0d048ac51899e1251daae7d72d2b9d51deb9298f2ad3f5f24b4f558b85f223ccc6c804f29ca048acbed97d11e55af620896bd2b1651dcaef4ecd9d9a23fa7e7cfa130853dfe7bf8b58a7134c2c47f87c911da4c2c47f93891f9e4814414881f11fa46243c88fcaa31323ec28288f706824e7caf488ef0926608cae299ad1fee4fcc8c480a3293645627e7d30b1f9e44fc9bd88f511fe4e2447b87cf26fe1e44b7987d12b014dfe47687f911ea44fc7e7930b11fe325c9bd88f7117e4e2447795e911f61f3c6848b511f425fa46738411014a0be453f8cd716fa302c53392270fa21f0462d95392b02156c9bf9345314a3e9484590c12a3622245788f751efe5c64cc48b592b3a5c349e0551b91de23fcaf488fb2fd21bb4a8d558191de57a447d8411014a0be447f88bf2b023b747a98fa51dce50acc52833b2f1d4dee47a88ff11fa325c28e851711da4dec0cf93891d1631bc45f8cd716fa302c533922727c6523c3e788f7183e53043c8951d2b0256bc68493d11ea6316ccd68fcb2e5a44343189549255e37fc47d95e90682124c53e918b219205bc0b3971933122c0ccb6970d1fca41046cd54c1983e23b43fc88ff0f9e325c9c48cd71816299c91387d10f82316ca6088ff11da1f0462d9823101a3fdc3fc93892b8a1f4460f88f70f9e523c9f18c9711fa3a2c63788bf19ae302c53392270a0a57a41a09265335a39a453e942f07be0f8c864971933125c34a04904121aa5fa47d097f12602342457888851ea26464b748c351cb63bcc3cd8e831df1530647d8ce72fd23e84bf893011a122bc47ba971933125c34a048f5520824fb4bc08c351cb61e6ca604d9bb2325ba277cc8cf1df1435628293f3014623dc24983411fee526c86a91592db2059c9cf918b2742119422f8df31bee3b8c6cd945522ed44fe47b88ed1f9e4dec98588ff271223d447e819f227e481440f88fb2bd20d04282849311de49e482d9925203e0e5405193f3304544fe4768fcf26f623f489f930b11fe22fc98b88fb192e23b47e7937b11ea23f40cf8d090ff22df46058a67244e307c989930b11fe23b460f8fcf26f6523c9f188bf262e23ec7d097e919ce325c47a88fd033e34243fc8cd7203e0d74c1194e71112646c57896212c5254846f1950b2b1e4c0c7d28ec7250158866058b7d14ce489c7ba97192e1a3d54cc4940912d22d4447a8a7d1efe2d64ace8c132772309cbf996fd2c4230ccab7905f2f922c0c1b38eed02c60bdcc385313a6262c0cc678fbb33125c34a048f552602222c442888113363edc2ce951d1f3617f4c11872d243e20344049406a27f44fc477508b9d8e3e927dbc8fb1f4223fcbf48ce727123a2c6378cd720be5f6c91f8fb726625e043e08c5aa603523c45f88ed2602539ca8e9822a9cf2024406948f2fd223b43fc88bf29ce4c048458f9b0fa24dfc39687330ab640c4aa4932932d54c5e4768fcf26f623d447e819f2616) (ReplayFast.packedGroup 6 0x1c8c44495271dea5f9c82496e0a7a323cc9c4930b27a223fc3e48e9cb09331bc47c8e8b266248fca7b8f0919d223ec9f6977919f233ec9ad98492bb94f4647b88fb27a2302c533922711e62c149d79963245e2cf49fa9235168a3b0ca048b5116b239d40b788ed2616638c8c088ef14fa3f949f191652e9e304c79191231e824c2c3e488fe9e833d04b8598bd18b63c9c47c930b192e335c6748d0927d94f4647b88fb261623fc77e8c0b14ce489c4798b05275e658c9178b3d27ea48d45a28ec328124e24c348c5b208223e46848aef237623b447887230ff2549c5a88b591cea33a498588ff11de29f49f197e722ca4f44ba78f270f92335c64b93ecaef3336cbbc98f32fde3e8492a8ce92cd14fae87693eb201e1a8c34f8ef1204240a48538ec4a71323f447b930b11fe4e247e088f52d423b3c7e78b7d167a529477e94bb11f6342481e8fa119ce325c6058a67244e3f547b9924b15de4fd4b86940916a23cd46098f2322465e8c7128cd727d952ee47688ff11f640f44788d091f42339c17c8e75192e25443fc8c0b14ce489c7ea8f7324962bbc7ba93f52e1a50245a294bb183e3f7c7aa8b51020a2d64baa95e718264ee46138e612f8e56d48af96fd246e4f5abe3d6012d8658acbe353d799ae4fb27e7cfcf294a4c2c47f93891f8223bc767903d1d162df45339227167a492c57793f52e1a23b47a88a7d27ae302c60f8f551faa3dcca048c13224639849f188f1223e325c63787f90ace0d04bb794a5261623fc9c48fc11d9e40f47458b7d14ce489c59e924b15de4fd4b8688ed1ea229f49eb8c0b11ea307c7aa8fd51ee6502460991231cc223c488f8c9718de3424b7f82f70a0a299c9138b3d24964fd4b868c1f1eaa23b447793e31ea223fcbbe90a12c7638948af96a518ca49bc3e08c5aaedf2c0cbb7915123b249fca7b8f0931b255d4b538d0918ca49d4937927318b654ccb96989a9f9f23ec6738d09294a2df4533922727122cf49258fc115de4fd4b8688ed1ea229f49eb8c0b11de307c7aa8fd51ee6502460991231cc24f8c64b930b11fe31bc478977d24fe3f3c3e095dcb1b30f841cb95d49d9f23d4b5089511f8223c476788f3009e0bfc208849b11da636405290f332fa5394ac58fdf2a513b3e98588ff207a4e2498588f516fa3f044788aef294a23bc53e88ed183e299c58293e3181646ec9eb8c13184e3b3c64b9227167a492c9fa970d1eaa49fca7b8fd51ee650248918e611e1240fc47d8fa119ce5db46848cd727d940fe47988ed27c62c1464b8c6f0ff2159c47f8a672dfe335c81e8d09207e480caee95332b9d5a8647e88f7261623fc81e8c0b16fa299c9139389167a492c7e08aef1eea4fd4b8696a1183e3d54478930b1eca23ec6848fa119ce325c8a58a7f223e52947ea8f7328122d144768dab2cde2c0c8dd936b19ae4ee48a897f29b575a846d588f505f202947b28c970822452ca528c6f1d16302c5be8a67244e4e2459e924b1f822bbc9fa970d183e3d547ea8f73281223c444488ed0ace3f6c31a87f92a4e417cbed923f292e4d148db930b11fe23ec684881f19ce42e45a88ffb1e6a5e8c2848c1324fe4b0c7e7931f0b3657727b2cdab26163bf447f514b91ee302c5be8a67244e4e2459e924b1f822bbc7ba93f52e1a4c2c47f88ed183e3d5464b88f12d42447c6d594a51faa3dcca048b4511ea0be481e95e911f6339c7d08d0922964c2c47f8fc1294a5a8481e8dab2bd223ec40f88ed082223c447a804f093659bc8798f6528a239628a5cb0323764dac60993b9184e52ec8a581052eaa335c7a797f2a97723c49d288ed1112159c7ed862f1f955146a28958ead4323dca528fc111da4c2c47f8dab11e223d447981ad2d42525ca5d9025019223cc02781ad05fe126c85d8411014a662ccbe96371c1a3ebc81e54bb91e6409447a82ff021204342f488f72976608c24d960f21e6378c72c4dab91fa23dc7e088f11b56447ca528b7d14ce489c9c48b3d24962bbc9fa970d14fa23b47a893d71816304c7918fd51ee650248918e61261623fc81e977b11f6339c7d08d09183e325cc218c0b27123f045be8a7d11da2bbc5338f5127ae304c60f8c2711e236ac98588fb1a12339c88f94a5244e2cf492593f52e1a3c8c7ea8f732812448c73088ef0ff222242b388f5035a0bdcb3790231fb6549c302863520be5d54b7e963b2f8d610e58191512d4e49fc9019842af8f55d493f8fceaef7302c9c48fc116fa29f44768aef14ce3d449eb8c13294a489c59e924b27ea5c3479188f11b56447c47793e32ef6124c7e088f1274a23b485c87f91112159c47a82f72cde05bc7ed91b72f8e5f9c78f86350c5e3a1486c876d20424de49648edd237e501480f8ee50f62109ca4e81df27f95dee581976f2ef649fc7ea8f732812448c7308c9729ee3c249858c1f11ea512cb53d38914ce3f045778a7d11e2447c47688ef27c62df4bb78e75167a2d44b53544b9a12480ca254dab91e636ac47d8b05294a2df4533922727122cf49258fc115de4fd4b868a7d11da3d449eb8c0b18263c8c7ea8f732812448c73088ef27c623c43fc930b2cde549cbf392af192e307c6138ecf24fe53dc7848d092199512e66b903e9b5723cc47a9389160a52945be8a67244e2cf49258fc115de4fd4b868a7d11da3d449eb8c0b18263c8c7ea8f732812))))) (q (q (q (ReplayFast.packedGroup 6 0x5bf46325943aa160b448d852b3a56623ca99ed33d255943a64bb90e8a937526c47d53e7a7ce23c2725ce4b3285647e0b784a1323d42a658b8b192ee642a2cc1c2f733055f9611e93be9ef73decc674fa591fe22fc9418fa4ab87570c47752ada55a08acbf252ad91da4ab4b9888ff2f2a0894bf25731a55a23ccb9888f5044a5f927f2cc6f1d164cc2b98d7311d394ab695688ff04565f92956c8f70f824ab47f293e311f634247d08ce7261623e462d8a67244e2cf47ea8c0b31122dec7b9924b11da5f94116912d0e462bc47ba93f52e1a50248208c1f1eaa2d141158b5116b2602464b8cd727d94f8e98593e32bd223e2c44c2252fc94ab6bf2822511e94f8e47688ef27c629f47f28a67244e2cf47ea924b2fca08b460592ad311223c457896131ea24f3488392351a1208945bd995f2e1a307ca048c970456302c609930b184e23e47458fe516a237bc73052ad91ea0894bf24fe58f8223f498588f91d1631bc62d8c0b14ce489c59e8fd5249623cc58293af27ea48d47f28b7b2e1a5024820923f11da2d14bf2822d09364ab4a4188f115e24d648dd936b18263c9c9988c972ee208d411c84c709966492a41c8ed290623ccbf2822d255a126c7f298bb009e10443fc85670e4642e4182906d25c646d4c758ee50bce378489394d11bb53f9611297e4a9075f9411288f4b1774c2c47c8e8b18de299c9138b3d249623cc58293af27ea62ecbf29483056e2decb868c0b18b62d147f2974326b24dac793933118263f5491a9409208248fc2638c972ee334249ac963b2ee257749c45743b1765f94a4182b711da08b447890b90fa241b2a41d7e5044a23d2c5dc8fd11da23ccbf2822d255a62ec11a823909966472c5dcc97261623e47458c6f18b6302c5339227167a3f5492588f3160a4ebc9fa9235168a3f94c5d935929065024820923f183e3d54ba18b511cea56ccb0193192d86304c93f95dd29ee3c2466b8d092ef162ee47697e511e242e43e89880ac072c1447988ed11de4f8cb015857b0ae23f2985d7e504561f2447f57e5afca23f2730cf5518de316c82090271cc24cc4aee9389a9ee3c2466b9778afcb5f944769389261623fcc5d903d21665904b9886e12bda3d4c47b80a505f210448be8f292d7942ce98590b320795cc63e488fea07b40f447f50b391ee302c5339227167a3f5492597a1246a2d4464b98bb21665f9498588ff271223b4b988fe326161f2447f4fe3abd223ec6738fa128e2342462d8c1f1fc657a447d84110f9e067c8be82cf05f25264898851d0fa24b6c8b38edd014a551432398db31f254bcb168db1051a0114ae890709dbb614476e97d126093f8e5bd8fe32e1a2bc4a048f551eea41045a28b593012335c9f6573191da4e2498588ff317610446058a67244e2cf47ea924b2f4248d45a887cf192e5f9437486e71fe64b6cc2887c12e623bf4bb48c1f14fe316c63788fb19ce50647d08d09260a2dec7f1970d15e250247aa97e12f4641046098e6123114c168be9304b0f71414249834122b25b62c5dd7e511da4e244778a7d21664c2c47f8c0b14ce489c5a898bb2c821f3c59e987b183e39d49258fd52c262bc47398b591d863d44b29923528123d54ba793b9207a4c2c47f938911da5f94b208e752e9e302c6098c1f1eaa1cfc85993650f9e3fcc96f88f7192e31bc745908131b23e84a388d0918b6614480e8cd72f925ba2c6ccc1f184e23dc64b88fb0682636466b915f2dfa3894c888d09309162ee3e488fea16723b498588ff27125f943fc88f12166159c39188893176198485c9527292e53c480b987b11ee45f4778876d11de1044c1d82f90dd2446c9788d9127d55f9647b88f32fca0654c34830527124c2c8e88e9d014a23fc82488f90936638c208804f25423fec2798503287e4c2c9c493d1209223e48e888f31d3a61a41829307014a5f94c7184111ff6126c027906104e24d6462d8c0b14ce489c58293af32c648bc7dd9235167a2d14761940920822d445ac8e7519ce3e8464b8ef515e246ecb6d974f1e4e342466b93eca87f50fcaf596cf025e645aaf5d1672bd55f964799869060a4e2498588ed0ff202947da88ff209223e44788723292e23dc208804f2fca23cc18286050bce17a4baa954b277a376abf2d43f22ce5f928e8c7c911fd61a66058a67244e23cc58293af32c648bc7dd923516a24c2c9c488ed0ff223fc9e8904918b623e47d08c9711de29f47f2986927c61f249ac91d111ee307c6378e9d1d862d647458b3d281239d48b290412e9e48fc6098f27184e4cc4a7b8f0930ce339c926920f15e21c8c77a95271a120a44b9693b128ed483e6738b512616302c533920f2ee25774b928d01244a3ffc91190d726d2335c66d5869a61623fc47688ef183e302c47993890f923a7473a8b5114ce489c58293af14fa3f949f191d116b22cf48b2974f1826309c7dd8ec311ee658c917923528123d549dc8e6118de325c3fc88f115de61a439194972a4e342447c8c5b0c0a3a2c79397552b2e5cb490796fd2d4a318c9375867a61623fc9c487c918de4f4482488f91d16316c60588f31d3a39d4ba78f27266248fc64b94f71e1223dc7d0834131b2335c6849866a0931f0447f58679d1639d4ba78c1f18b63c9c99894f72dd25de48af95dd2a6e619abf3ce4d1c8e3f2a77ac8ed27121fe498588ff0ace) (q (ReplayFast.packedGroup 6 0x54567e588fea4c753e4c7692629f7323fc7dc93a52a295b7eaf4916b11fe23f4ae588f311e23ee4a8a93a5279e23baa8acfcb11fd45ae47b95e92b9623cc8b5900b2a2a23f4b6f961911de506cbf48efb033e0b541c9851f1d7e08fc27e946124ce45f416482fb05da3f2c479873f07263b8c3c895a10cde4e442b890731f2e3c4c72a919321ca55948a2516b91fa5454b6f819f0a3e5b74bd35515b29a23f2b6fd5e92b9623cc47896df1f7254547258fcaaa2b572c47995e911e223f428f96df1f723f2c9d288ef05a25452b6fd94d11f957a647b8c0b2b962c0c47d95e914fa540c74e96732dbe4fd491a916b15e25e1447e92672936648c0cf9981117e124c1a08505192e23ccae98e491c9a393c773863110521b8c7d295af2a925bcc62d99ad261243f4213950120ea4e64b2e8f0b02ce5bac7d783d104ee09ec9e450fd9052307c47d88fd09260d0467490fd1e924e7cac6845b0a3a145ccb6866d21522df489099192d61574e60f8c0b2b962c0c47d95e914fa540c74e96732dbe4fd491a8b5122d62bc4bc288fd24ce526cc9188ef19ae124ccc0850519d23a2c6378c9711e61f04a9c87d1335a3f2c62d93091d663b8c9d0950102ce05b47a493f730f6457ccb68edb0a3a145c2428ff730fe574c7f69823267650bc5348f7f2242412a8b5c8fb2bd223bcae588f3274a23f4cc092670a0a0d047e58639117e23ec24995cb11e63934773865f10521b8c8b594552b1a3c2c2139501335a49dc8c556dfab962c0c47d95e914fa540c74e967311de23f4cc08ce924ce302c64b88f311e22bbc88f93a528365e14b6f8b7d246a5c34a048e4511fa23ec249949b33021094a7d851f266e3c2c9008fca9c8b64643e08c5b183e5ac66378f551d164d7c91f8cd72dca5ac47225277a4ee568ac91c19f047e0e4c212851f324649ac98493a7090a3904838598191fe1094cc04f7f9efe4e8cb60504b9eaa3914bc0935f1fca5d3ca7b9225290a412c90358adb15a4d0cb60505191fe08fc47e9051018a031cb79951eb24b649447e53098682566a8a2d14526115e1e47f84e304665e1aa06c8fb19ce3e84a0650fd91f6124c87e592589266492b62cc6f1d165b127c6d4f7244b538491255cbab9623fc7c687c111f15dd6bba965532f13e3647e8f8d1c065f9447b88f1111218e47c688fb0a0a499c0b782f711fa125480388ef035a572ca4d93a1009a4ddc06381f9232258f43668f1320855f9616a97e505ee06b48f580c729bd5f9606297e4a4bb023492e84e71e015b96637987f1e4e5b927c6d5cb11fe3e343e08c5a9f1b23dc64b8f8d24ce3a2c6378fa12b9623fcbf48cd7200e29f48358f791c062df46058f7305ee23bc47e81ad220e0b54a13972315e23daccb193f52e1a5024c3f94e12816572c47f881f117e23f40d68ce702de43ec11d842923565994c2950fb99ce23f424d92672b9623fc45f81ad1c06449c87d97fd2de662d4aa486311f963b8c9a495012f2943ee9339127035a0bdcc8f816f279243ec06390752a0257948d78ded30a5502e91294f71fca08947018b7d14fa41ac5788f6b32c64fd4b868f2726b223bc47e93c928162a44b9580d92c9d502ea058a6901ca307c7aa97812c9e5f22a13d5cb1c062df480388ef14fa302c7c69267220e4d6447e849b192e3a2c6378fa111fe207c45f8cd720d63de47b982f7035a2c14b39945b27ea5c34a04987f29c2509c582967327ea5c3488388fd31c60bdcccd8faf09363e8447f881f117e5fa466b99151112551c3b9886d28be08b4c4196f31d9a51ecb6c8edf1cca0f1cbb6542795e25e14c8c8f271fca53dc9128ce726ee5404a13886d2a923c7c9589127309e5794bca564f83f6593c8bf5723ae4623fabcad8ed2d6a1dcc420576d86d64632883cfa111fe207cbf48cd720d623c457788891ed6551ccb193f510da5c34112945f2e473ee4b1e545f992e3a2c637906b1ef23dcca04987f29c223f424d82f7035a517cbe4942719ce4894a7b8fe52f02307c7aa542785ee4ddca809852b15b29f47b598ad11dd3e36ae587c911fd401e47e8e03279d58f647f93a51f9543c6bc08c1f1ea936a6167819f1b5243c2912d4ad28e64892722ce8b18de5e447f294f71e125b2c7224ffb814a10447fd4e5baade396cb1e9006adcb5384b725683844a5a0ab72d24d1fca4954a7b96e51ffd391663b94d71c89489692192251f19390e04d93e89c8b5c9492892551ffe488cc188cd726a95b968679222a6af31bc7aa97812082538492697071ffe62cc92194ad29ee4cc491893572d1a31dca1796e52d955c0e17b90f12e0623da720ce411c8a390ca13917d2e45433ea569242a4573c549154e9db0aa48aab39d45b30a95b969af9895a2c26252b1ed56f2dee58f27dac1631f6a5b9411698829c5b579c7164f7996a239d47bc55c385f2570abffc33b26915eaebd597fea4834904ad49672b247127cc91540b9eda2d447bd991928162df474e8b02b2470becc91540da9ee3c249269707281a3ffa906d20d2d955036a56924331654836906940d182a433a9d7d227275e633aa2dd50320d6516ac18cd03306148966809224a4873404c184f23982a3c8ab83cd092e0d49566849254a44334249105673ace6490a820d041248548feb39923ea48359cc92056dfadbe441ab3cd6792ed95cc6b3c8c64adfb) (ReplayFast.packedGroup 6 0x55c16a8d8d1b1252d46f1958f11de38ecb81989d05ee592c23984652bfe4b04b9b83352fba3f1a756cead25265eb471d83a311de42bc7fd565f96fa23fc88e92ad103e23c45bd822f2cbe36346c494b51dce6574cc791552a723f2c75987052f5a378c9b8928b09360bdcc1984652b72595c944537196f636346c288ff16fa38ec4778411014a0be48b3937122555eb65be8b7b255a57a4117815705aa379ca988d8d1b1252d494997ad1c7609c490d511d8f9223fac96d2ad11fe5bec4798b7d1dce2dec7e5992d274a506447784112d5d5bee47b88fd16f62df447f82f732ba069c24d81691dce5bec88e8fcab31f1f4447f4e3b91e61cfc47b917d2bd238ec04682d1293e06d447f822f1dce1f443e78fcb25b615c47cb998f11fe23cc77393a51f95663e478900b02ae54c4cc7828d1e264f1c87283fd272a3af428e9082a967409c7c6507791fe41dc3e08c5aa0ef57a471d808d05a2307c83b81b5045e2cf4a59816905ee4a94148915f2f0259e447b93a902d223fc773911d1f9559e65be93cf14fa41ac92597a12e1a302c7aa54b391fe3b9c47993a51f954476adc992ca95f39d459e8b7d279e5c3453e94af2be93a4673a8b51167a41ac92597a11d213e366378fe51d1661fc7c64e3b91fe1f0447c4ead836a57a411782d111e2055cb3e82691d59379e47f87c111f137ae6f58de72a6146ce6f58de704b5380e70192aca95f516ca57550baa160b448d951939b6636dc8c9564bac9638ec88e51599f8e4564a594e919ed63a42c4ec03b03fe4f9aaadd6cb2d8957ceaf4822f2be54dce9a39372a017145ca9153bf844a4efab60cf75263a5b0459e900b237545e678988f105c245e4aad500b9c062c0a94ecc0b1e4d476e8dd91db14d14cce04682e509d20982701d5e91c0623d2c18c8fd2bd223d470188f3306223bc99988f50e7e5f2c94e533391f26534af488f51c0623cc999900b306223bcc4e8fcaa66723e499988fab06357a447a8e0311e660c4336866f1ec257a447a96790dc2653447c5679abd223d470188f3306219b43378f6111f259e427e98312bd223d470188f30cc223c447b8efb2a9a47cc83983931bbe0f7c1ed86711f12500c93096431f5e00ec91095ed26964a54af8810b30c64a140ab917ea69700ec0228411014a57a447a934b2ff60c24179952b250a41c4a205831abd2488494e5679acf21ef447c5251a95a4944b838fff3166490cc188cf919f64d6c9aa93b32d9959e63e4994cada35b44b3c5221abd223d470188f321da1cfc47b9221280613f4052841132665fec94d8045287660b46f584fd305a5bcc84b5221a4421ef447c522191ee57a447a8e0311e61cfc910940309fa0294208993307264a6cc9a8e80acf3302cb3c53bba77648fa910c7c93299618e28c849730c56186581986111e545e64a691789ca73f947295725ae4a4882a2ed45d2d8948869219355244233f4b6a8ffe9d0323bc20880a521da60b4a1d97fb1d0237aca364e53a6be31bc7295933abd223d470188f300960304c9955c398165eaa90dc8ef2436570cbff942a9ca75d6c7299230b0c323c457798609b3f030c17c8d9ea0f30e7c83c4f5b87ca3d6a918cc6f18b223e4998923124324c8284bd097308953ee92198311f4233a49aa55e9abd223e43e088fd11fe53ecaf495cb11e6147c11f946b203e23dcc538eb31dce402c47d98a922ea47faa35c8ff047e147ca7d95e911f21fccae588f328d6629c466877111ee45f4b0c95e911f208fc28f956d11f662a48f6561991e20b540cf9619059223bc87687bd1e2e5bcc3df91ed09fa59d440692db240a10c421988fb29de5eec8058f611dc615c4a8f90471f2e028c77f947b1f9242aaa7dd5e911f253ec3e088fea9f757a447c87c111fa08fcaf4851f11ee53ec28f88f909fa55b482888f0a9f723eca7d84251f3a42640b6839f27f2649290dc8ef0186486c477575b98b23c9c9af8c5911f24cc4918975b1fe157a6af487c9329a23f2af4d5e924ce572c47988fd22d623fca8a86e120163d4cb798fcb1c960b540cf940111e623fc40f900b1f9619bc3c88e4b0fa25624468960928d622fc7dc873f0ae24bdca6a936f1f2e3c4c7579031222e598c8bf5401a80223daa8ac8fd2a2a4f3c477540191de030c2089401047650c2a8ac8fd279e335ca8a8c0b2b962c0caf4916b2eae2df47b98a7d2ce6540c9fa970d281223cc7dc8af12f0a51c462d8b5111fe207c45f8fa11d16325c28485051ea6422c67386e32dca3f2cace9919315a5a0453486f30dda1fe42fe9766aa2b23dcb7995151dc6391c72495cb11e6302c93395e91f4245ac47f881f16fa5b7c53e950316063ee457897852ce64fd4b8697571ee650241128cd7192e3a2ca388c5b18de61fca7097e911fa067c5a888bf23e2659479396e51fca339ca7b834109265404a3992551ffe488c921970929ae31dcbd5954910d221b4bc5959302da449c76d916f29f255443b9942f2f5262daa00d42b067661baaa4d5010926552478f9401224e498c76d596596a25674c8c98ad285e29a4b8a9964aa2b45aca388c5b2de647c460595cb160657a48b5975716fa3dcc53e96732a064fd4b86940911e63ee457897852dbe335c47f881f117e3e847458c972a2a393431886e32e923e94aa498b52dca646458c910d285e1a6c34e97151cf9))) (q (ReplayFast.packedGroup 6 0x4c2428293c32a0256fc71795869f8723ec6738fa11f863e349679077283263c2724cee31c9223dc24d88f9011a0b44701825d323a08c49a38e091ec6381ca2b8dcf28ea4bf4c9c50bd9f963b9c85e88f7093623e484784e92506499cb25912721ce5274023804d1f5e417476d833531820ca4a2a886d231942f6112825ca4b723e404688f71f5e3b7c8d397bf24b6609297ecff722b16476771849b035a23e404682d11c0609741178231268e449cc8e910325fa0acc3b990bd21de1feca4457d79c061f0447c92ad011a0b441128264ac97140cb254db39b6636dc08152319fca48c292fc22524bd4eb647e88f7044a4eb4beb8e310f821ef4b7988ff09fa23cc88f88ff2d6623c46d48fd109c22c6458b97e3223e23c4bb9999f308e587c17d90a31eb63af2af9d07b27294eb69568225275a57cc3e488feabe723f471888f3223e23c447c977316322c5cbf195f309ce58ccbc3850327295e1eb1985092be6423c71888f3223e23c40cf961f11f2611c7d793ad11fe5e1c40f96f3011a0b3c8cf8773290a3bc4434908b2c6250bc41d8447087e11144458f1f2356505c9b98e0527ed5216b7988f9011a587cc238faf2c6657cc2738e3111e6447c478900b275a57a4a428cd726864d3c77094131dda555c2828b5119ce140cb139573081642a2b19c8f92be6139c8478e3111e6447c478900b2c3e611c7d793ad11fe5e1caf4881f2de60234167977316322c5cbf196331c6223cc88f88f111f2402cb0f98471f5e5bccbb98b19162e5f8c92e8e3111e6447c47895f311f2139c80596f32ee62c6458b97e33042667c47b525daa4a497428e905d11f238c4479911f11e2067cb0f98471f5e4eb4af4948519ae5bcc58c8b172fc6365cb7f8ce716a25aacab95633aa623c7cb1984e71c6223cc88f88f120165dcc58c8b172fc60ff49ca851d1d7a36a447b5633a33e1dcc41d886928263ad4ccf88f6abe738c4479911f11e223e4805961f308e3ebc9d696f3011a57a4bc382cf16322c5cbf195f304c2469412e963307fa1fec78f81bf1f0a1474ac34f859c6223cc88f88f1033e3e140cf88ff1dc6361c87598e51f953e167c28e3111e6447c478900b11fe2c6458b97e331ca1f4475987ed1fee60846fe8da911ed3e167c28e051c0e45c2c10ceb51bae50ba9d6d6f311f20234af497871c6223cc88f88f1059e5dcc58c8b172fc608cca7f84e32a764eb478f81b907fe0ff447e851f3042427426c96dd31ca411c7718fcaa08f10c48235787ade65e1c95688fd290a335c71888f3279657a467488fb1b8e447c47888f92016587cc238faf011a4694273942f233e38549c792c916a255ce6059573167a3c549fa8e75223e23c447c9573167a48ac91a8c5b15e2611c53e945b2f0a4c7460f996d2fda3d5464b94b2a71f587cc238faf271e14048d090a89b8f38c447992ad223e23c4af48b171b8e06f49e24dc79c6223cc47d88fd223e23c4aaf8e3111e6447c47888fb255a5e1c9e588fd11f20234b0f98471f5e4694273900b059e2c6458b97e31b8e41d419f95d49b8f587cc238faf2ee6040c6e391e7333e23da9e5c8fd11f24ab4b0f98472f0e3ebcaf488fb1c6223ccb7993cb11f223ecbc38e3111e6447c47892ad2c3e611c7d7977316322c5cbf18e172dfe50ba9e5d3cb11f2023488f88f1059e5dcc58c8b172fc61474a4f9394a7974f2ca67834111ed4f2e47c911f11e2067c04682cf2ee62c6458b97e3272a139caf9826104b608c40df93cb224e23dab7fc33911f20ff41ff9587299f14041eb840f11ed385e1538dc9272a479c20788f6af0f1f24bc388f9072623fabc3c8fb11f21f2447f97870a3e23f29d6c8f909c602349d691a51c2e533ca175225916a23fa718ce3111f938b63e488fe9f87380c59e8b7d1f865c3453e940928b661fc98e8e2d244938c671888f9255a5bfc1ff83fd29a62c6458b820d30b2242470182d1011a527ac2cc51d06021264c2c88f6adff0894b7f88fb1c6223e4956808d2c3e611c7d792c911fe567c168935911e22c6458b820d29a63e3c718839711f13e3e8d2919f211e139c27487731f1e59ecaab832920ea0bdc47f81ad05921f2428e96271212102447b56ffab3e587c71888f9308e3ebc956935911e2447c9f0822505ee5bfc2829579300e43d4acb94190672029c9c9938b2bc94e4e47788f9011a467c9c98329228241d42fe86071f45567eb79935911e2587cacf92ad05a238c447c808d045e22248a68eab2cf655bca428d851b12611c7d792c918b606b4ab9919f2ad255543b98169230e54046738e0319ae302c59e8f15245623c4bd096fb246a5c34a648c9721e21f247c65187a356576c8c352c991f2138c1c991a4a29b08bc47f851f09c610cc1c9914c9d571db475588fb02d610a496491871c7252027c7c81f1f1d38c647b935930da23c27e1c2d11f85667e204999eab5723dc20895aaa6e741d4af293729cb72cf472d532da0e25cda6c1cd831b163e12c00d80111f53fd61688ff526594c6e98d92f69cb75b2c72d95c2b12f137427887c12139606e444987930355d8ebb198969bfb37f47188e3d121164b6c968d8d11f623f4aaf88f09b1b23f46c68d8916f664b447894b532ba23fc5be911d255a0b5411781571bce522caf9965f0a123ab42848b7b2bd223c45be8de7045e54dcaf984e72016) (q (ReplayFast.packedGroup 6 0x557c47b834109265ca44778a7d1ed6307cc3994db2bea4104a709819073e028c7df97932e3e4fcc9fd8409277a1e44854953f2ccd606666b8c9711fa60c4ca688f92bde2bc4478955f11ee5ca453e8f6b0a3e2dec59e922724961fcc477987318b25e84b868c1f29b657d482094e1092625dc28985190ee213f4115912730323ba46c3839d216e5724b8f908f0f864ed4c748ff727f61024c9c90a92a7e3a52c74cd8731d244fc75a90a72a0e07ac7af581991fa557c893994d11f2124c4bb8edb25b23b8cc769667303154fec768795032a302c61a8b0326be394cb65978529ee58ecb52953f2fdf5c24bf794fb2445599e47e994d2abe5ca4477851f211e23e43df87c32cce4ed2b94d2ad28065ca2af7c8f72bde222447e994d0e7e4e94c9d9011211e599a808c8fd329a23e44bb9818abdf23bcb7995eeab23302cbd58c5b30da23dabbad7752b2223e2913d411244e41ac8088af0a547531ca61915f2546418aae0cb3d312a5702a34c2e1010e055ca3482650966375a8d4d4f718de5a3c9985993af224902ad4d4db26bd4b1611584fd2589410682095a933253e06b1595c2a41b45f447b57259ed6536a959d4e1266253dc926525599ae5d36a7b924924994046534901114fd493667388fb19ae3e849265677845659dcbc88c592ade5bdcba657078ee2606aa2ecc7728b944ce62d88f91d16664ab88c8f115de1984b8854db96a2536ab6dcb51275a5b6c73a974ea7bf4c747095983b30623caa11c08d051e508c9ef9132a7f73fdc3f6515991ee12848ac50eda1da4fea6c1cb031f624eb47ab4e13abce5d3c5bd93ad2db5386e70d8e12a19f4174999984aae1f0b840ff970eade30a34b78524da49a433c91151cba98e472abf3c4fd2fce23fa6c4cd891b0623d2911d2232e0e495283fd07f11e14efe9df88f49e8b23d47a288fea4f723d493d88fe9fff1f0447f588389fa620c47f4f53b0623d4c47f551f8466547ac96d92d11ed5ef66c597bcad5357a4b54549fabd2527aa9bd5e92a6d61ce9fa909330e5488e9118ffeb1672c144798e03167a3c52af4d5e92559488e9118d8b3165529ea5388fe9e471f0447f50bda17a23fa7dacfb511fd60066c59800a4a3362c928540d9b165032721ce4311fd4d5e6c59356ae0f362cb835167a2ce23fa7e5cfcb11fd65366c5994c9eeb1f2447f4fbf9b163efaac1d58311fd3f466c58fd0a917522c47f5539aa7223fa915c7d111fd3bf677e88feb35b66b447f57659b165d927d5cfab11fd5136a2688feafd7362cbf5571f9b165c7aae4cd8b2b91469e3e488feb2b3656447f555d8f9223faa8fcd8b2a3d52f66c594bcb2871f0447f51b18f8223fa836c7cf11fd4bb66c592eca5df4bbc47f52d18f9e23fac0ac7cf11fd5e9e3e888feadc3229447f51058dd223faa33c7c111fd476e40f88fe9f9b22e447f58cf8dce23fab8cd2272e325e84c67924b1c062cf27d8c8f3319e540c5348a7f1f623f32b88c8f52e22476aa53d4711b17362c47e5153a2a6114a6c5c8f7255a60c473a822b1b1623d464b94a711f6207c7d08b7b19ce519c88288f30f8223e4271808d2dc223c457787c909fa5e9c1c9981523e21f4445888a70f9e4b44836995b2362650c53490632aba3c7c8d38cd718b623e47458c6f167a2c1478a97a12e1a48ac9198b511eea4c74af3950f30fe5384926915f237610c427188f307ba50bc99d963b1e465e047f294f725665fd48fc972514fa4834b6252b391f20234479849b11124acc7c083ff2351469e8d38773111255aab70d8310f8223e404684e3220a08ac17098e329fe4204ba696e1203e0d7c7c39553277a65a4c9a56e1b06208ac3e088f9011a138cb70828d05c24414c71907b2102519ca9188f3032a1f24cc298af333d64d67fb9984a20b44146c588f50cde19b47e551058f9260c4a339105326a1f0447c593591de10448fc80a509fa08ac2718393326a6644c6980c11fc240ba882cd8b1162441275ccaef1ed62cf4581978522c25d3c5a898609b17362c9565005a2fa23da6c5cd8b28ce5e9c3e088f89b17362c0da81b708621f04264907320ea23e404290049b170b44c18823328ce1f2427e8d8b20f23ae421987c120e641d447c88f72a3241bcbae977f04d65bba75cd4672f4e1f0447c5079818a41e26c5d4671b16361ccc887c111f1529ea33842504561f04a5388f8b06360c49565713a6825c4cac38eb89fe73fcc47f55c1a6be396a7a2c6e71e8944fe47b8493227d49ee39f927b2b813ed605283051c060b84046905d319a3b7c0ac8fb5211e096a83fc2e1032a41fcbd94ff5844a147489b8ff71fe942f63e495b51c061f0447c92ad011a0b4485e97d70f824ab447e9539278a1f0447c88f1313a3ebc80588f7093606b40469539045e08c4125972f224e469419d97bf24b60ff4c1f82a11b9253649f453c5a78a0a3447b92ad11e2627476f833511f20b44701808d04ba139c7d7900b035a4cb4b1350bd844a09929e2d2ad1c064f12996c8f10812536620794d926595f5e47e87d11c061f0447c92ad011a0b44beb90bd2fae23f43e88c971c061f0447c92ad2a76316ca9c8e4909d2092c66b93c522be23dcb2590e7255a60cc7018b3d16a239d491692671dc6126c0d68e8b18de307c6058791274a2c1478a97a1246a48e47e1964b255a499c24d81ad0682) (ReplayFast.packedGroup 6 0x5ddec3988f311fa5ddcc3688f6aeef61cc47e93e50a3e2decc188b3d1eee536a9f2c8fd30e623ccc188b3d27ca2dec47b986d1eee536cc188b3d30e662cc9f28b7b11e623f447b986d1eee424c9fa970d18165024478935915e25ddc66b8b05192e4a7453e978520ca23f4cbf994d18b165fec1888fd11ee603ccbf835f1f165d94c398b0511e661b4578977727ca2dec59e98b31eee4fd4b8690931816502494e8a7d2f0a23c49ac8cd7192e3c9c82094e1249a53dc60f9160a0cb41949598c591e4e4104a70924d29ee307c8b052b3b29a23f2cbfd87311e623f447b986d11e210cccbf529d91e24ab463788fd19ae61cc4799831192e61bc8a991f929fe316494e92b2a463335c64b904124625d329f2d2ad27ca23f4c3988f3241a0b44afc53e5b0e623cc47a8233255a23f428f81ad11ee126c9f2969b1b12528c063907320ae583cbde8771321e3c4c94894bd2f32477c26e84e12ad623c478f93e7265a07640ee981f224e54f419d9156af7b23d447e851f30e623cc95681ad1b1208cc9f280c720e65ef447c5291b0e623cc47d9291300149069209132a7bf2cf45a88e7527bd61ce47e98730f7a653447c50cf811a531ca61956f2dee433ab98d73128b954f647a819f2a79477e47a82d1046606b48ef8d89018e41cca5e97bd211e5c1c47c5873b0e623d411988fd0a3e438cb799764a1c7438c47888fb30e623d447e851f0466606cc3988f511fa147c11992ad086610c4a9e907927f1606ebde94bd11f2423c3b8981aa1c761cc47a88fd0a3e4ab40cf90e3018e43a46c5987316fa60c459e88fd2f3629f4835924b11ea147c0cf92ad21c6031c9fa970d21265d2ca8790e92f7a23e447b8c5919ae307cafa904130ae325c6058e532819362e6c58f90ae9760c447e98732f3629f447a851f033e5d2c95690e3018e3e2cc0f81e52a062df459e94daa2a760e4c375857b0ae5bccbb251b3a366454a8fcc8f1255a47e4aa6986f20e608d474f92c71bb25c3cb47528d91e24a3483f51619eaa2cf48b098953012394ab0ad61512ee63b2c37c49b255a47e40278411224e61bc19d9156b0e723dcc3988fd3062653447c877118b213f41158cd7255a2cf464b967511f63f441af8c0b0f8a4ffc9729073303647e483c8af114fa2deca088e912bb26624a6d8c1f29924a749a04fd1b0e659d447d88fd3062653447c877118b22d4459e8e75245a13f41158cd7255a31bc64b8c1f2de63f44c4b92ed25ca13849028431258a2c0c78a97a12e5223c4577911f0cc22224c3c992728223d5c98e97ed246653249988ff12a9e3d82998d87f29c24934a7b93312bea579cba78b7b30c25d8c53e5729b0622cf447d8c1f11fa4ab4ca688f90456625c27e92e51fa213849769205258a2c0c78a97a108662d4473a922d2e5223bc53e873f2bb24c74bf692332992500caf38e1316f66574bc2819f20f2547c9c28af128321984b7a867b1f2d500ec188b3d16063c54bd08e7516a223f4ca688f908665ca453e95d9263a5fb462c8cd7192e57d482094e1249a53dc6058e52a58b23f4c18994d11f21dc462c8b51167a39d491684fd045631bc64b986d258a126cbbb9403254623c45789615181629f4ad98e911d423dcca048f552bb2536cbad978129ee4104923924caceb23f4ca688f9045659d2c39c8fd12ee60c4ca688f90fe613f411592ad11ee61ccb7188fd2bde23dc5a89831167a39d4916851f244e492cbd08b7b2e1a48cc2898519329a316447c84fd0456335c6378c970936122cb4688fd08e257bc47b849b21fe23ec5a89831167a39d4916851f244e492cbd08b7b2e1a48cc4bb994d11f2316466b8c6f192e29fc39f8c1f299259f433099292f8a3cf4a6d8ff12bea4acab3eca7d14fe23f424d90ff329a23e411588f12e523b9cb3e8f0b2e7e3d82b46d5d92d1a536c477950f2e2661fca70924d29ee4cc460f95f4adc75b8c80f912708d211d4bac8ee70f8a5f2c7b0989111e24a24170967d02ae590ca348f13007651e48518f052832386ab71d87311fa57bc47b8b5130622cf473a922d0a3e489c92597a116f65c34919994d11f25b8c53f8a7d183e532496c94db28065f2c6c152d991fa23dc28f8b7b30622cf4913924b2f425c344bb85130a32653462c88f91cea2d4466b8c972bea4b6482088f129c261b481d924d14d253dcb008f812ee95b8e47e95ef11ee2d44c188b3d1cea48b428f922724965e845bd970d2466653447c8c5919ae325caec94db2a1e302c7938c1f26815c4e0529712a56761fc9595403a80623f4ca688f9255a61b4bbb96e3270e23c29a0d0411ca65d3296cd403014a60c4ca68c5911f213f466b92ad18de325c170972925b2055c8b78c0b090a3c9c82094e1249a53dc9989341210a5242b46cb0311fa147c5bd9831167a489c92597a12e1a2d4473a922d2466653447c95ef11ee5764a6d950f18b2335c9568c6f192e307cafa904129c24934a7b97752662570c6418c852d1a4754b1587e32f0a5be4578968b207629a2c39c8fd2bde23dc5a89831167a39d4916851f244e492cbd08b7b2e1a48ccca688f918b2335c9568c9723f229f460f94c92bb2536cafa904129c24934a7b8c0b1ca55766a8195d91ed557be47e851f16f660c459e922724965e84b8689770a261464ca688f90fe6316427e822b19ae325caf788f115e2)))) (q (q (ReplayFast.packedGroup 6 0x4174a2d8f77275e29f45348305319a6204c4752d3a55a530ca63808d16f6657416881ad2b6a4b4c7fa949f0a2e3b7c484918b826e5d5286dd2ad1b1e417447b983311fa126c47d90db318205bc282834120fa591c214969323163b7c76d97f51bee3b8c0268fe71e8a63da708c8fd11ee126c6c78e1111ee0cd4ab799a9255a23dcc198c1f1c0639d45a88c0b167a104453e946720d6316c92597812f423d5474897ed15e24c7486e98369c2323ec86d98c102de141421496931c22449cc158edaa0fb14141cb91f0a5bb4ab4701808d167a23f496e907d11e22bbccad8f6b220a633ca6d98472b215a4e28283950452028cc909692ac8f0894b234d8fa55a23dcc1992ad192e23dc0238c1f2dee36446c78b511c062cf473a922d181623f48d38c6f267623c4577986d282223e462d924b1d165e8491a996d30fe587c80281ad1b3e41bc9338a7d1d223d54bc08fe524aa05bc282998321ba4e82b0fd1a718de23dc47e933b11e261b447c8e8b18b636446c78b511c062cf473a922d18162bbca08924b2f4248d4cb6987f183e5bdcb0f8b7b30b65c34a6d8f5526be5dd299dd2ad234e31bc7018c97267623dca4596f71b22363c5a88b3d1cea48b460588fd05c200ec791936514d2465c8cc971932ba1fec91a970d32da638c3c891b127f623e462d913f1d1661fc87892d0b1c74ab49b288f705c200ec99d948b232e23f4c7190051e8a3f2a9b2c8f711fa638c9b297771fe649ec95688f7267600ec8bd838b11fa380c170948b2de240141128ff51b6657cca3888f89e474ab447b88fd31c61cfc99d803b22f60e3c0ca82e11b26363c80f8f23286e4d9491591a32eee3fcc9469583295211a49694f23a55a380c17088fd1e4623e447b835f06ba422483d933b007645ec1b2901f0716638ca4596f11b26363cae39199200a4e547a297772f4e44dc98d846925194cee95688f7008e23f424d8c1f1c0636446c9933b2dee363c5a88b3d1cea48b460581271b6e23bc53e906b24965e8491a996d1eda325c0ca98e3234e31bca4e8f2311f2316c7458cd730fe53847bd92ad11fa3c8c47c80dd26ca466cb768fca9ef729a47bd931d2fda3d54bc08fe529ee4954bf7991f2d8a0bdcb658b7b2b513db69568f6d14d203746c88d8f16a2380c59e8e75245a302c0938a7d20d6492cbd0923532da23dc47e88f130da316cb7b8c1f15de3a447aa9781226623e47b58db7008e126cbba935f293a466ca6d992d224d3db695688f711fa23c4c368c5b2dee302c60f812714fa380c5778e911eaa5e047b58d911b264cec7b693df26be363c5a88b3d1cea48b4835924b2f4248d4cb691332eeb316cbc096cb2eea23e464b91a72d8a53dc7848cd72fdd611e9568eb3167a611cb1d9785160a1984a4a931b0ed2508ab78d2ad05b6082c09d96f0a5a33f9492a5777aeee4b42a53d777294d3c8ebbb8f22a2cf5ddc8b350bdaeee42f27c6d7771f193ed6bbb8fb4b25b5ddcc964f45aeee3d1293dd77724f5390ebbb8e429fff5ddc7ff5851aeee614447f5437aeee50dc47f4fcbaeee3f2a7bad7771ee9560ebbb9582b3535ddccd488fea9175ddca455539aeee54e2915d77724553bf6bbb8efcab5b5ddcad658bdaeee62f2cd6d77733594376bbb90dd11fd51c6bbb94709f575ddc7d5544daeee51328d3d777234d6566bbb9958aabb5ddcaae5943aeee650a8d8d777236141b6bbb906ca98b5ddca6252efaeee4bbac7bd77731ed3fcebbb8ff2b02b5ddcc0a4e2daeee38b2bd3d7772f4d5b86bbb96e0a20b5ddc8825467aeee519a912d7772449476ebbb91da9f9b5ddc7e658cfaeee633a7a6cf4d2eef5ddc47c994d11f95dde3de8c972eee307c60588fd27ca147c5bd9831167a61ccc59929d27ea5c3447897b51ca6302c9af92ad30620b84b3b4e539ca653dc66b935f2126543c92094e1249a3fbc9f2990711ee1fcc9fd929d11e223f428c89770a264ab4c3988f3068260e4c4987c51e2e63249f8934d014e3cec83f84692faa45640ac9178a0ff61cc47988f11e7613e447e88f709360654170907f2e6e3a9c70d95633156387c1f283eb1dee5facc0792f3121243b40f192ea9fdf4f94c8388f70fe64fec60f977718164d7c3b888fd0a3e2decc188b3d30e662cc94e93f52e1a5ed4479849b2126543c4788195255a0b8428c851319ae325c61a8fef221e4cf4cc99791111658548ee815729c2394c1af94f71f164934c648f3b2699641ebbb9831167a61ccc5988fd27ca147c5bd929d21264fd4b86950f11e623c40ca92ad18de335c64b8c0b320e23dc60f935f25664a7447888fd27ca25dcc3988f3032a23dc24d901f31da307c605935915e2147c5bd8b0530622cf48a98a7d2f0a58347d092112c760d0427c977726be61cc47988fd09364f9428f8b7b30622cf4c59929d27ea5c34c8387712126543c95688f105c225dc6378cd7192e5b44729924129ee5384a39922324865c24b5296f71e564c84a6b8c772b863164271808d23665f243e98ea0ac1b61cc47e960d11e54ace67392b330de47e474f94ff02ae4eec62c970f29c23c9c8d49250a56723ec7d08ce718165ddc9af88fd27ca147c5bd9831167a61ccc59929d1eee4fd4b8690932a1e2bc466b8b05192e29f4bc292b318b23c9c9ab8f2b24615a96b5297312dfa3164aa0529db0e623cc47e986d11ed) (q (ReplayFast.packedGroup 6 0x5d54477983311e64c6c8fb96a9011a0b44a4f822511ee1cfca5488fd24ce526c47b94a72eaa23bcc1988f3192e2c0c53e945b1d3a59ccb548b3d27ea39d45a8931d2fda48cca648c1f19ae3e84a388c5b335a0d046738f8d2f02302c7aa549b91f6526c249907d0a0a0d0476f95df20de103c2049501072e5e5c9fb947d28f6389c76d96b5074a0ea48dc984b25e2402c478513fa55a23dc1a08493014e23bc89f8ff725ae40ac86f85cd23255e0e673947118b6302cbc18f8cb35b4ab4a53975511de60cc479931b23ee0234168949f11ee23f4cd692ad23b6529cbaa88ef306623cc98d91f72d520234168949f044a23dc47e99592a72140c13094cd21ba566c14688f1033e41c4805803b250a524acd6d5df081e1024cd690dd1dbe23c40cf900b00764a14a49848520e2561c75e9362aeab529c47b931b30662c0c47995ad08220294baa95df1ea65f9c59e98151c864b6c78a97a11f2a4c6c47b8efd11f656b4208983311e60294a5397552bbe3d4c5818b3d1e2a5e848ed9167302a5f9c96d999d1f9a4894ba88d9122725d5c39c87411ee13e567ca915f22fa5d5abaad31b2eaa5d4447b931b2eaa65747ca983311e60294a53841122ce2c0c6c891f71f623d0cc2a93f506d230ccbab4d91a55a3644af482d1044a37ac92f57579dfa51c462d94a72b5a3a2c6378c1f30662c0cbab8c0b246a48e4c3f8b7b2e1a3d54bc08fe5192e4952caed2ad11ee3bf498d95ad2eaa60cc581975711e60294a538e8b082251c462d8c6f1816307c8be995d2ea247dc7d88c971ee65a8cc2a93f506d25c3461994c91eaa61fcbc092d0aeab60cc479866d0cde63da7cad2ad26360294a5388f70822459c7ca97551dbe5d449c64efd9dfa23daa53d46711f14c6e98d88ef294e3bf447b54a7a94e4c6c47798cf20da60cc4798f1311e223dc2088c1f220a3acc977941916065d5c7a68b3d1e2a5e8473a8b5115de5044be2931d2fda48cc88f8a7f1d72543c47c8c5b2bea44cc71692ad19ae3f94b5792492e224934ae18f1ca63760cc4798f1311e2633c8828eb3302a4c6a789cf13203e522cc67910530662c0c479985114d23dd48dd8af1302a4c6a7bad2ad19ae325ca458f7518de46c462d88f91d1660cc58197571e9a2cf478a97a111ee302c91a8e7516a223ccc67985114d24ebc98e97ed281261fca708c1f1eaa08b4170908127be409c9af8fe529ee4954bf7907d22ba5b12789d2ad045a3d3417091b111f2420462d948b11fa325cc198b03167a3c54bd08e752eae2d44c67910511e63acc8d3985118de29a474593af263a5fb491988f7183e5324c3f8f13232a1fec7e593fb2b8a302c9d2987b1eaa2bc492a91bb204e3f928cad2ad19ae325ca4591a718de46c462d88f91d1660cc58197571e9a2cf478a97a11cea2d4447998cf30a229a49d7931d2fda48cca64987f29c2307c47b822d05c24204046919532ba536cafa8fe529ee4954bf7907d2d8a457cb658c0b26bd3c4e956948b3066441447998cf1d663c4cc0a92f6a91746c4956983316065d5c7a68b3d1e2a5e8473a8b5114fe516c98e97ed2466302ca0482e12916513462d88f7183e3d54c04913311de325cac292ad1e9a2cf45a89833160629fca2d931d05c2522ca268c5b11ee307c6058e751e2a5e84bf68f55301223e47168fe4ab0b3bf492a5809a55a5e04c04915f2b0a2deab88c8f1223e2cf45bd97112c7560ce8d3983328ce23e2c19ccd7192e60cc7088f7721b560ce7f294f7306649247da9467226560ce95688f7306623f424d8cd7011a325c6c7924d2fde05bc28296c52d2650bc95688f7009a0d04282816f11fa126c701808d1b1e54049d0985323b621b49ba88f711fa0134a8098531c064f8453e816f183e363c6058b3d30da316cb2382911bf241748af8e192d96440c9af92cd1db62bbcc969724ac8f4ab447e8c0b16a2380c9f08a7d11ee61b462d9647183e380c0d6819503ae07845bd8aef162e2c147b597852b81591e026816f3066126c60f8d8f2c8e2dec72d866123ee07ac11692a49cb72c14a2d83410a0a2d4459e94db26be396cb6597851866530c577836b06ce557c8b795e5090e4bd41eb537591e20b840ca955f259a5794893937523e246bcc7687731dbe210484791b2a85f41f4a178d9907ba531498497152db2103ca3397a7293a23f41af93bd2a021fecaaa9852a93b5274c128383253e54947b497f50ff60ffc27399392b0e4aacb238f44a85f4ab470188f7306649346c7905d2c8e2dec9f08a7d11fa126c66b8c0b167a5c2ca178edf28e6488c92194ad19d2476c96e822d317a316c93d8b0528b6536cbd5963b2f0a2bbc0ca92169f6b4ab447b8d8f16a2380c59e8e75245a302c47e8fb51b32365c19a996d1ee648d45bd992d2f42499c893924b2b56544a7dad2ad16a2380c59e8e75245a3ed49568e0320ba307c47b8b51167a39d49168b7b25a656d491c8edf246a6334bd08a7d20d6492a7dacf7328125c34bd0924b282241ac5778fb514f93dde47b8c1f1b1e380c73a8b5118162cf447e94672f4e605462d8f77255a519c62d98152f4e23dcc198c1f1b1e2d446058e03167a23f486e92db11e22bc4a4a8fb514fa3dac748931d1eaa5e04c048b7b2b6656d41128ff50a2e3b7c8c590349eef62ccbd08f77263a5fb47aa978125a660227bbd2ad160a) (ReplayFast.packedGroup 5 0x5b04a8197d915e2071c85e55f5abea53dc605935e9bd74ab4af4822505a20a3c6f595311be6114a9dfd2ad28ce23f4b5488f505a257a49df8c971d16316c7168c6f16fa2cf49e78a7d20d6492cbd0970d1cea2d4491692332a06536ca87987f1606307ca5794f718164d7a7aad2ad18de5aa447a95e91cea2cf45a8922d16fa23f49e78a7d20d6492cbd0970d2466499c745912718161fcc3fc9409183e316c5348f552f0261fca7b8fe526be4954a6d955f2fb15e9ea3388fd11f238b464b8c5b2f4e531478492ad2d5223d4af482d12d22145c9df80c71fea06b417b8b3d279e29f4835924b31f65e845be970d2466499c7458c6f18163acca0488f7183e3b9cc3f8f5520ea0cecc60959b2ade5e047f2925502de1414a80992f2b26389cb414f09a55a5aa447a95e9167a519c47e93cf14fa41ac92598fb2f422df4b86923316a223e47168e8b192e316c6378b032a06536ca87987f183e52bc605935f29ef4ab47f294f71e120b44af4822520f6335ca7097ef1c7e13a4b6290cf2d9555be95682d12bd2089483d808d186a55bcb7b90cf0f2a1e4c82e908f2bb60992a70d2ad19ae538416895e9044a41ec7f294f724aa5fbc8e5955aa14b0894ab796f7214a4ab416895e9044a41ec17d82ed219e13a4a6e4eb79d6e5e02b54d6a911f6529c8fb975511de4c6cc1988f324f64374a9b88f0ad534ab447b94a723ee5aa4147931b2eaa23bcc1988f30e7e542c04685050682059c47e849324f654dc11288f104ca4374c6156a9aeaa23bc98d983311e657a493d51f7b06623cc8fb866d0cde63da8fbd2ad294e5d54477983311e64c6c8fb96a9011a0b44a4f82251d3a531ca61956f2dee4174a669333211e3af4c4190a49d3b60cc581975514fa516c74e967311e623bcb548b3d27ea39d45a8931d2fda48cca648c1f293652a4c198b032eaa29f4a2d8e9d2ce623cc47796a9167a4fd473a8b51263a5fb491994c9263647dca538c1f19ae364c6cb91a72e16325cad68e7530662c0cbaa8a7d28b659cc59e93f5263a5fb460f946718b65e046058f54ab5b3f94a7b95ad28e2316c8998c0b29c25fbcb6296cb26be5b6cbc290dd15e156b6a538cd719d23e34a338c5aa95351c4a548c5b2f02302c7aa54a9a55a60cc479975511de5aa473a931b23ee0b449d688f70e7e52a43898a7d294e307c66b88fd2b5a51c47f28c5b2266499c04e9249192e3b7ca7b92552fde5b14b65913f224e302caaf8eb926bd526ec198b032eaa29f4a2d8e9d2ce623cc47796a9167a4fd473a8b51263a5fb491994c9294e307c66b949b1b26365cb8591a7192e5e0c28283973241526e8d392ad294e))) (q (ReplayFast.packedGroup 3 0x492cbd0970d246653227c6cf8d18163c9ca6d95031ed656d457893a531ee3eacb7098412f923ada933d2ad2d5223d4af48e75167a2d449168b7d28ce23f49e78a7d20d6492cbd0970d2466316c7168c6f1d16499cc3f8c0b2811499e95696a911ea499c9df80c711fa540428293cf11de38b4a6288f70682124c6f597a71fee61ec8938ee72abe63dc9d288f0af4f4ab4b5488f50a0a499c9df80c711fa540447b8341092637ac64b97a70fda608c9568a691c5a23dc60f96a916fa23d4af48b3d28ce23f49e78a7d20d6492cbd0970d18b642947aa93f72bea4ab49e78a7d16a223d4af48e75167a4eb45be95e729b6) (q (ReplayFast.packedGroup 2 0x2df45828a7d28b6536c60f98b32f425c3473a8b51245a48cca878c6f2f6a4eec64b96910a2e650c62d961729c2302c9af526791ee4ab49338ce711f65aa447a8c9716fa57a459e946711fa4f3c53e906b24965e84b8688ef18b638b466b8fa11f1a4ab4b5488f52bd239d459e8b51245a2df49e78a7d20d6) (ReplayFast.packedGroup 0 0x4ab47ff88f8a55b4ab4b5488fd279e499c47988f505a257a4aae8e8b167a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000420080860000040000004000000000000100480100000a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000420080860000040000004000000000000100480100000a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000420080860000040000004000000000000100480100000a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 76, 87, 90, 100, 154, 182, 205, 206, 211, 219, 229, 234, 250] 0x4000420080860000040000004000000000000100480100000a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
