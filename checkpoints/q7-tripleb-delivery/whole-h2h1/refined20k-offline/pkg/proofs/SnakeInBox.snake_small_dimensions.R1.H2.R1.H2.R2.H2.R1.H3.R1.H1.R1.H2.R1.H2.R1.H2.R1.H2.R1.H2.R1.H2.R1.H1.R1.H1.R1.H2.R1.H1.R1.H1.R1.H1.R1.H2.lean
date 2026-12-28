import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d636c668cb)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e43b869) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x16e29c4b837) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10813d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d639c71863)) (.fork (leaf 0x12223c46889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61ac2582b) (leaf 0x123896))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d452825) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1922a444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17e2ec5583b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea35462855)) (.fork (leaf 0xf61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762dc59893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb4561234)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3446684d)) (.fork (leaf 0x102169) (leaf 0x121812))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14e29451883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61d439863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622b448831) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1aa334628c3) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21b43282d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846e8d9)) (.fork (leaf 0x10e18d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf61cc35863)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21d439865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x87)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3b4758cb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbd5732e4)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a432829) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6589b)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436831) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3a472865)) (.fork (leaf 0x1a228448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1b435865) (leaf 0x124898))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023c4768e9)) (.fork (leaf 0x1111a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xea1942a845)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b235c698c7)) (.fork (leaf 0x1e61cc29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d239c728c9)) (.fork (leaf 0x13225c4a889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb8569236)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61b43582b) (leaf 0x122894))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10e1ed)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f22e45a899) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf61dc39863) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2d459833) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x117195) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x102159) (leaf 0x1ee3cc738e3)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1da1f43684d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762b45582b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x134838))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x6604c)) (.fork (leaf 0x1722dc53897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc157b2f4)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c658c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x108133) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1141d9)) (.fork (leaf 0x1021e434839) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10714b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x108a0f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x14224446889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x2023045f8b9) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13623c45883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762cc4d83b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec39833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e62ec59893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x139842))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xb6565234)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 1 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3346284d)) (.fork (leaf 0xf61b43584b) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3946686d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x20220430841) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822e45a899) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61d439863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1d239c728e3)) (.fork (leaf 0x1aa334648c5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1762b4558a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xea1cc32855) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5702e)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x101163) (leaf 0xbf57723a)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 4 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21e434865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1ec3583b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x1722dc5a839) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b635c69853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x128820))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x10e1f5)) (.fork (leaf 0x1622b454831) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea39462865)) (.fork (leaf 0x1a625449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1c631c61883) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d22a453889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1a233c2884f)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x2023e470881)) (.fork (leaf 0x1ea2d452895) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a473869)) (.fork (leaf 0x1722644a889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xba56d236)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1141dd)) (.fork (leaf 0x15224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61dc39863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762d459833) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb255d2b8)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e234466891)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d62ec5582b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e6394718a3)) (.fork (leaf 0x11018f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1c23646b859)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x72064)) (.fork (leaf 0x16e2cc4b837) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d638c5586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xda19422825) (leaf 0xc357f23c)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17e27c4781f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e43a869) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12789e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1da2b44682d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e639c718a3)) (.fork (leaf 0x16224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1161bf) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1131a5) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13623445883) (leaf 0x132834))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762cc5589b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x110a1f)) (.fork (leaf 0x1e62dc59893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb5563234)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(bitC h 30 1 4 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da374668c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15629c51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2022043c841) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xde13c1780f)) (.fork (leaf 0x1f22e45b839) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1ca354628c3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c66891)) (.fork (leaf 0x1da1c43684d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e638c69873)) (.fork (leaf 0x1d22e454889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x2023846e8a1)) (.fork (leaf 0x11218d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e440879)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1d439865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x4f01e)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b627c4d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11d80a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d636c6584b)) (.fork (leaf 0xf21a432849) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4c821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1322240c809)) (.fork (leaf 0x1722dc5a899) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c434831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1822c4568a9) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da39462865)) (.fork (leaf 0x12e25449883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1c631461883) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1622a453889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2444688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2d452895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22644b889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xb956b236)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 2 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf61bc3584b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x18628c41803) (leaf 0x131832))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xda19416825)) (.fork (leaf 0x1f22e45a839) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762d459893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16e2644b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb155b2b4)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233464851)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d62ec558a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d6394718a3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x6a054)) (.fork (leaf 0x1ee2e45b897) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1d638c658ab)) (.fork (leaf 0x14227c4d897) (leaf 0x13c848))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11e88c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3746d89b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12620c09803)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635469853)) (.fork (leaf 0x1021c436869) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da39471865)) (.fork (leaf 0x1a224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x2023045f8a1) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19623c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba15426845)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc31853) (leaf 0x12b826))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x110197) (leaf 0x12163b272))) (.fork (.fork (leaf 0x10915f) (leaf 0x11b806)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61d439853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2d459893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d239c718c7)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ea3cc728e3)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c64851)) (.fork (leaf 0x1da1b43284d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x102151) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2d45683d) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5b036)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd219431845) (leaf 0xc05792f0)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 4 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21a432829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1822844f821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x102a03) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45b899) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e635c69893)) (.fork (leaf 0xee1d439853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822c456831) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16626c49883) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1be36c678cb)) (.fork (leaf 0x19a324628c3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1da1b43584d) (leaf 0x12581a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722a452889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x116a2b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe214427811) (leaf 0x20238440861)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x107147) (leaf 0x85)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22844c889) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619431823) (leaf 0xbc5712e0)) (leaf 0x1181c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 4 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1181dd)) (.fork (leaf 0x15226444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2ec5983b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61dc39833) (leaf 0x12a824))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e62d459893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb355f2bc)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233448851)) (.fork (leaf 0xe21bc2782f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d639c718c3)) (.fork (leaf 0x11518f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da394568a5)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b235c64859)) (.fork (leaf 0x10a177) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x79072)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc3d802fe)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b63346588b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e43b859) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2402803004003004)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12781e))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1da2c4568a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x14224447889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x17a2ec568ab)) (.fork (leaf 0x10d1bf) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1de39c6786f)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x11e23445883) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61ec39863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x10ea1b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb4d62234)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(bitC h 30 1 0 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3446688d)) (.fork (leaf 0xf61bc3686b) (leaf 0x121892))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c629451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1f22e45b899) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c69893)) (.fork (leaf 0xf61d439853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e22c456831) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ca334628c3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21b42682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023846e8d1)) (.fork (leaf 0x10f18d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023c440871)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21d439855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x4e01c)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3b47586b)) (.fork (leaf 0x17627c4d893) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbdd742e6)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434865) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12222408809)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c434851) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3945a875)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a22c448889) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de39c678c7)) (.fork (leaf 0x19631461883) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4768d1)) (.fork (leaf 0x15229c52889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15a2444688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xa213c2684b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422644b889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xb8d6a236)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1161ed)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3546685d)) (.fork (leaf 0x18624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1722d44c839) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235462895)) (.fork (leaf 0xf61dc39853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762d4598a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13e2644b893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb0d5a2b2)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d62b45588b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d6394718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822fc5b89f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x6704e)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x11e80c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d636c678cb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758723e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1181d9)) (.fork (leaf 0x1021e42c839) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x11620c05803)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635469893)) (.fork (leaf 0x1021c43786d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239471865)) (.fork (leaf 0x16224446889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x2023045f8b1) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1be36c6b85f)) (.fork (leaf 0x15623c45883) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20230440841)) (.fork (leaf 0x1762ac4d83b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe618c29833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f4768dd)) (.fork (leaf 0x1722d459895) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10815f) (leaf 0xb6d66234)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 1 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1da3746688d)) (.fork (leaf 0xf61b43582b) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3945686d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822e45a839) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1cc29833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1da3ac728e3)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e2344678c9)) (.fork (leaf 0xda1942682d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1da3345688d)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d439865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5a034)) (.fork (leaf 0x17e2e45b897) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xbfd782ee)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 4 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a432849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c48821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61cc3583b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61dc3a873) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822c456891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ca31452865)) (.fork (leaf 0x13625c49883) (leaf 0x115623444))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da3ac668cb)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac2682d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622a452889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19a2b44680d) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822f45d8b5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c63897)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12c828))) (.fork (.fork (leaf 0x101147) (leaf 0x5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbbd702de)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1151dd)) (.fork (leaf 0x19224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61dc39853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca12422843) (leaf 0x112a23)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x138840))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb2d5e2ba)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc3582f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622b45588d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11218f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba15429845) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x106a0b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x73066)) (.fork (leaf 0x17e2dc53837) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d632c5586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xc357f2fc)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 0 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b633c658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1021e434859) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b6354698c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1a224447889) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x118a2f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1121ef)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19623445883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762cc5583b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec39853) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xb5d64234)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(conC h 11 (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 1 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d61b435863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da394668ad)) (.fork (leaf 0x1662ac51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x20220438841) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xba1540e815)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa34c62855)) (.fork (leaf 0xea1cc31833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1101b1) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1ca31461845) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1b43284d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e638c59873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x2023846c8d1)) (.fork (leaf 0x13e2444788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5683d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1d439855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd212423809) (leaf 0x5602c)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x11d88a)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 98 [97, 114, 34] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a432829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844f891) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1ec3983b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15222414809)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c428831) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1e22c4568a9) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da39452865)) (.fork (leaf 0x13625449883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1a233c668cb)) (.fork (leaf 0x19631c61883) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1722a453889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac2784b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422644a889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb9d6c236)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61bc3582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x10e1dd)) (.fork (leaf 0x13224444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x15a29416825)) (.fork (leaf 0x17e2f45d89b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xee1cc31833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ae2644b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb1d5c2b6)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c234466891)) (.fork (leaf 0x10616d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x10d18f) (leaf 0x110619268))) (.fork (.fork (leaf 0xb215429815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b899)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12e82c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x6d05a)) (.fork (leaf 0x1722dc4b837) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d638c6586b)) (.fork (leaf 0x17e2844f897) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xc2d7e23c)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21a432849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x14620c11803)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c436851) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16228448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ba354668c5)) (.fork (leaf 0x2023045e8a1) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023c4778b1)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1be36c6789f)) (.fork (leaf 0x15626c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda19426845)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x117197) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb7d68236)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 2 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61b43584b) (leaf 0x122814))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722d454839) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61d439833) (leaf 0x129822))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239c718a7)) (.fork (leaf 0x111195) (leaf 0x1378be))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1de3ac738e3)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b42682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d62ec568ab) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e27c4780f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x107151) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5d03a)) (.fork (leaf 0x17e2e45b837) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda19431845) (leaf 0xc0d7a2f2)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 4 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3446688d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844f821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x130830))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda1341680d)) (.fork (leaf 0x1822e45b839) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1e22c456891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1aa324628c3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21b43284d) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1d22a452889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846f8dd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x109147) (leaf 0x7)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22e44c889) (leaf 0x125643484))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbcd722e2)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16a2b452825) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61cc31853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762dc598a3) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11a804)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d639c718a3)) (.fork (leaf 0x11718f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f23646b899)) (.fork (leaf 0x10c177) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2102202402803004)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc4581300)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 1 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0xa6e1b4836302550a4e275828715f10a4626c8afc851f25cc4ba8128851b1a2c573428b8ce22bba143ca9315d5024e578831d004a2be42058403012601cc0954285889a115c5834283807e2b9a02bc05715d10a0657c845507b6100a13fc3e507c6049a13bc44f08b22c1a13ac87510fa04b2139c1f7062d09c64cf8af884df3c744ea8f1e84db11b450e8af08437228c10d42299ece3da41148a8315e909ae48188fd025909a659c81ce806300c4571426792fe25f409442659a4a34ea087c10f15c9098e20c8b0684c3270c5c989c684bf18cc314425d9ea204ec7a9425b87b2137212ccf1d1e3e27744ef812c84af2b9412ac2950221094e0888ae482172b94594810a811b02342e38ae484a3398473a41399daa04e476b42459ee60912127cb5b09b509363868aec84970f6426a424989120b72123caf309020d0a113c2271ef909161138f7a846b08d457a4243939e2734584423b938a2bea11bc2d10f662be211ac39716a20e62119cae90902081a114cf6709e23da2113cf7702823de20e9c1d315d108963ec8afa843f101c5a8840884372284094421182821432046c08d0b922bb2107c4d715f9082e17d82f7024d021604285a915e9080e17f8202841304cc318866b0c51081e0e68ae8840b215c5c9885884070bf409341fd8226045409541fb86e60dc409341f995ee21fa0fbc34d06a604aa0facf991f5105960b28dd483e705946e941f182ca37420f7c1651b9d07ae0b28dcc81d703ac67341e381d633920f0c0eb19c5071e0758ce0838b03ac66f414d829a33620e1c14d19ad06e60a68cd4836f053466941b5829a33420a7c14f197506ce0a78cb8835f053c65b41ab829e32d20d4c14f1965067e0b78c58833305bc62b419782de31520cac16f18a506460ad8c3682cf059c613418d82ce30920b4c169183105ce0b48c1682af30240b9815717f5062e0b98bf683132b842ba418195c215c20becadd0ab905ee56f82d682a32b6c0a8417992562bda0bbc2cf0f6a2be20bac7d7137d05c60858ae482d7379c3ec8de882cb37240008dca82c732f431f8cbe82bb0724574415994762ba402a8af282ab01fc03d402595e20c54012831c829f32bc0998cb0829b3334667814795d2058c576864d15f503de65e8b37197d03ae66d813719b902d664180eb1909002e0058c951906321407b800b02da05bc64a80b518923164635800b192e31cc63e40f798ba2cc462f40b5990a320c61f8b2b1881002e0ba80b502de316c0b68c4d02d630f40b38c2d01ee05340a7815502b2051c0058fa71f4a2ef2005c00b1795051e0a38bd882b305745f1415582b22fc20a7c155180105360a68c1081ef059460f40b582de05b40ad816702d231bc6388c5d18be31646248c4b187e310461c8c27183203dc0ab814f17f22fec5fa8be9016a2f9a07bcc091806301407b817082eb31cc640417382e62f940978be682e7053c5f441718bfa2b920b7cc4f026a31420b6c15b02d630ea0adc16d02de056c0ab814f181630346028bf917f62fd45f480ad17cd05be0b48c1a82db059c614416b82d605a40b28c1c82d7059c61541699826000c60a4167984204c46114165829a056c607414d82aa05345ff415582b205545f7415982ba05645f0415d82ba05947d28fa3177505960058bc882bb051c5eb415b829a055c5fe414d82aa05345f6415582b205545ef415982b2056c7d18fa11771056e0058bc682b3051c5ea4157829a053c5f5414d82aa05345ee415582aa055c7d08f9f176d055e0058bc482ab051c5e9414f829a2f6c0a781551f3a3e6c5d9415580162f020a7c147179d05360a6814f1f3e3e745da414f80162f0a0a6cbd1028f2b7c5e6400b95b62efa004c00916d2002a0a2c00916ce002a0a0c00916ca002a09dc00916c6002a09cc00916ba002a003c0091696002a002c0051632001a09bc005162e001a09ac005162a001a001c0051626001a000c0011622000a099c001161e000a098c001161a000a097c0011616000a096cae115ba2c12095cadf15b62c0a094cadd15c22c02093cadb15be2bfa092cad300150476568800a820b2b2c005410194a6002a07fca4f001503f6526800a81f7259400540f992c6002a076c7eb000d03963c5800a81af198c00340d38cc2001a068c659000d033e32b8006819b189400140c98bb2001a062c58b000d03062c38006817f161400340bd8b06001a05dc581000d02e62a58002816b151400140ad8a86000a055c0070a7a0012054c0070a760012053c0070a720012052c0070a6e0012051c0030a6a0002050c0030a62000204fc0030a5e000204ec0030a5a000204dc0030a56000204cc5090011025e2838008812b0bcc002409385e20012048c2ef0009023e175800481030ba4002407985ca001203bc2e1000901d6152800080e705dc002407182da0012037c16b000901b6098800080d304b40004067815a0012032c0ab0009018e054800480c3029c002405f814a001202ec0a10009016e04e8004809701e4000402d80ea0002015c06f000100a60348004804f0194002402580c60012011c05d000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xab66ee81b682d7001c16782ad1bb605ac6f542ad855a37e2167ce051c0d05966d58164835736a40d541959b4e06520f5cda30319001e1e781eb000e36841678db0800f001c6df43cf9b160f366ba83c79abe0f066a483b79a720ed669182a79a1e07160d48cfa836b327c0b941a985520a9c0e281b5198232740d442a7854e33b2154cc870527318463a408597ea02120facbf30109067e0fa819f05523e3a0cfc19f1f2d07d60fa829305523e32149c19f1f29097612e8f4f05263d1212ec25d1eb10abe1578f4d05263d0a157c25d1ead07ce0f98f4b05263d020f9c25d1ea907c60f882ab1da507c609c8ee083df07bc1558ed083df04e476f41e183c20aac76641e182723b6a0e6c1cd03c205ac6f941e1855a38020e6ce051c1d071e0e381cd02d637c20e6c2ad1bfd071e7028e0c837306e40e3816b1bdd071e1568dfc8373381470541b7836e06e40b58dec83730ab46fd41b79c0a38220b2c165036e0b3c6dc41b7800e371a0d5c1f303560b3c6db41ab800e37120cac1f1032a0b3c6da4195800e370a0c6c1ef031a0b3c6d9418d800e37020c5c18b03c205a466281b883170a9c678417382e6071c0db81ab198505ce1538cee810b06540e68085031a05cc0c582ae8763190457543af80822b8a0bcceb91d6e05e475b83bb1d7105e60bc8af4874f256c57283c712ae2bca09ec1330326058409e407b826202c4045807a84b72bf4274825a84bf04cc12f411182de1e02013cae5004e008c088410b8216043a10fc21f15f102be09a80ae873b134c57e439b89ba2bf21ccc70b15d90e5e3838aec872b1c2457643938e0a2bb21c8c69115cd0e3e1c98af4871b268457c438b93822bea1c4c9c915f50e1e4e18afa870b05045604383937e2bea1c0c9c715f50df64298af2828b051428f40df81be2b8a1bdc75315dd0de63a78aee856b000415a4205840a2bca1bbc85b15e50dd648c8af686df100c57c436d826604f21b5c39115e90d9e1ca8af486cb0e5c57a436187362bd21afc39915e90d6e09b866686ab04c403d40d981b22b8a071c0e315c5036e06d8ae281bb037457140e181c22b8a18ac31515e10d2e097802e839f073c574431386262bc21a4c40b15f10d1e2008af8868b101457c41cb83962ba20e0c1c115cd06ee0dd8ae680d7000c03541bd837a2b9a0dfc1bf15cd0d0e0998628845b08b4576422f845e2bb2115c22b15d908c61188aec86830d04579431d863a2bc218dc31b15e10c5e18b8af0867f268c57c433d934a2be219dc68d15cd0ce63438ae6866f1a3c573432f8d122b9a190c9a715f10c660a28ace86230d24579430d867e2bca185ca7115f900260048ad486131d5457743078dba2baa181c99d15f104260848ae4820f041c572430189aa2bf217dc60f15c90bde3048ae485eb184457242f38c162b92178c75715dd0bbe3a88aee835f1d3457741978012148a021caf9144e0a1c138404180860104578855b15cd05a60d781971946329464d8c9918e62b8c08d8ae51906322463b816918ba317c172c5ed15ed065e0cb8c8305ca2b8c6398c7702d2317405b8c5e84d73a341358e8e85db0c0c182812685d72ba40c9816102b90ba6574815f03ae074a086c10d15c90abe1578c06832f065c646422984523db2173c2291ed50b960cb8c8e810b021461941cd839a310a171caf1007a00a418b42e193fa280413388230aa10b7e7a38a3d1e910b7671e83551c7d0b666b887191ae50b5e74688f51d1d0b56578831501020c5a168c00502550b3e6d7816f1b590b1e6bf8d811ae235cc6b28b491ab90b0e71e88671c7d0afe3818aec85770c6457842b795c6036c59680d8856717ac3a642b189062bcc5218afa85332bc418e8b1d0631015e02b856f15c907460e88ae8833312040c28448832319ac339812882df2bbc0b7829915d105be3bd8ae482db1714304415b874e23d457a414f868a2bca0a6c6750cee04a207bcaf907b2114c20140eb825e1542073caed0c921c4c38340c39c7a0d8471f40b595ee24645d1400b81ee0ac4075814d02ce332c0a781990322002c0ad816d02de32ac64c8cad18ba31cc05a8c5d193230bc0618ae2816b30dc62580b518be317464d8c99187e310407385f515c902d662c8c4718ae31b463e80b5192106460c88c6718e631ea0cccc73033231f4649800b19590ac61538cf481ef342468382b119ee03dc67c42b182ce331c0e181e303670a9c679416783660ac40cb8c9302ce066463f42b19952065c6468c83190a329c64d8b331931065e0b38c7318f505a60ab8c6282cf055c0c88c6882af065c15882b302ce05a415781568567021461a42b1839a3112157c2b1055e2b94601856f18090ac65798ae9180a016460142af9806015c60240079b76001c6de42ad9bea00146fb42ab95ee3b244a58ec685270aac1498af91e7e28a479e42ab95e20aac1498af91e7a28ac79f42ab95ce3cf42398f3e85273cf41368f3e845308a47b482871ecd08a657c82291ed20a4c7b3422984522bf2154cf89028a3e2a0cfcf9100123e4a0ccc19118da067c0e6816d189106460cc82a9010a0642154c1cd188d02166178aeb1862021457142a799d22bbc33c8cea82d705ac57d42a595d2076c0248206839b30fc0468c4083932ba40e4807103990a8e09682a1826a04aa14fc6e315d50a7678e84131e3d) (ReplayFast.packedGroup 6 0x7820f9c2df03e50aae16f82aa827305e409c41eb82c60fda042c3bf03d5001e0b183bf010a001c71941b9877e06e21dbc163010a0edc6c941c7877e071a202c3bf0809062e0b1818a8a2f058c0b441a9810a058c0d4416782c6059a0b5c163077e02140b5444f810a058c1df844e87a3058c04283d0876b058c04283b4836f02141df8163036d06360428163077e063472c43c7810a058c1e343c182c602141e04513810a058c1db8d8c854f058c04282a6838b058c04281c4836b058c04281b482af058c042815686c7058c04283631acd0fee00583fa87bb0b7c1ee422985be08a21f4c2df07d10abe16f82ae87b70b7c1ed4429897a10a2211c4bd084507be0bc81ee83e305e475a81f08a2312f47764237897a3bba0bbc177046e2bd2286c2c71a8a353a285c7330e5e04b206fc0e11636037a284c1cb167e074a283ce3d054638fa282cf271e5209bc7858f108a0702140b18d0d054d14061a78351160d13fe2b3855301d513f616e8e311c22386a27dce471c920b7470883d689ef089c1f3824509f1132e1c98b87057d0fe65098a068017058c1fc84cb1a16131c27b800a8997062c00544c789b633da25ecee3092e3b920b1ccbd097a32f465f84c702c62baa263c14b15cd12f657c83b1197d0b7e16f8afa810b021457143bf898e2bd425e84cb15e105e65718179077e2bc227ccf87033d13de0b481668237326c08d8c9889e317942f48128895b04a4133864b04110bde2568aec80a30144019c0330695011e17d80bd05ed00c60188047069513be514826d15f10d5e1ab812a8897112c58344eb9e2e113425884e59e523c24788425d84ba28ca270cd1f03da348226fc147073107d668682ce82af31cc0ab408583ea010404244dd9c8e386c71844db9a3e077c69041c195ce04ac2348039038112d625a8af289b306cc0f144d79a8e353a067c395019e0afa26aca1b13fd134e04480ae89a301240e544cb9bae08dc6ec44c98582049a1dfceb7077e3ae2263cdd702ee3762262cd710e5e35ca261c7110985040657687130201048e64d8c99023e048c09544c38e2e2c2225fce851d350d5603e8354897b375c1668dd8818b0cbc062833689773c0425ccf151e4d12d63eb8a3b06ed056e0ad812a89630f741ed822707ce06cc12281e2895f1c5409644ad8e2a16f41ca44958aaa03aa183caf9142625a42474287952a0a1c57a40c9860e032414f448f95f2122c24a4219891e2bb210ac21504320572255c75f093a1d62166c177059a2bd2158c2b109020df2254caf108b600fc18a44a5845a2ce411741018c920e6207ec0fd02022802251ca0d140d070657381bb166a0702250cae705aa11a40dd449f835e2e0c1bd426184c22bea24ec66d0cd204a224cc55701d5125e4c08afa84bf19a412f449595f20c8419e87ab0c7604b2076c33d01da09c2249c925125a090a248c75f0cde1d62178c18515ce1d7c14582f0891f16e438a848d849a2e041ca448b93a2274c096448982de0dea134cae904d2081a241c66f142a282223fc2bd056911ee10081ff024d00de578803708cd11e616082b488ef05bc0d744758ee21d6c1bd4471830e06ba236c27d06f50db60b0836c88d3075c0ed812a88cf2bc4165846b06290a1e14384f115f1119601a819b06950efe1df893315e90eee232892b07762bd2232c92f15e105de0bb87b115e1037657180e3164e03720f9cf2103e5118e77c8f0c83c33ba475e81e088c33a4c753445f9cd23a0a22ece691cf9115e7218e58889f001c71643d79c2e38b2156ce171c6507ae0f582ac87ab35dc6c643d39aee364a1e8c3631ac10f3e6a58d60879b352c6b342a7854e34ea0d4c1a91a2d0f2667e8d16878f06a468842cf99fa34420dbc1b707ae39fa0dbc1b707aa39aa0dbc18d07a6396a0c6c16b07a239120b5c007059e38ba003c16b031a06dc0038dde82d705ac70c418d878206341e78da487830edc1e68d8e876f0ed41e38d78876b0d8c1e08d6286c70d8c1db8d4c86c70a9c1da8d3c854f07141538d26838b06a40e28d1282ab04c400881fb02a906a60da81a919fd00be007800d025e0144105802e85530e9c1e442a386d221b4437836305450a4e4ae857c84bb257449d4173958a15e20a9c51d02a5055e0ab8c8902e60aa465041b582ae06d41498c8a8453097411443e984ba0fa21eec3dd07d1113678d8f2c888f3c6479644379e363caa217cf191e5510a67788f0688473bc478244219d6607c220fce8b1d4110667448ea0882f3a2c74f44139d123a7a208ce611ced102e71c8e4e881338ec72744079c763942202c1cd1c4505966cc81648807366c0b244019ade360a1ffcd6d1b050ff66b78d8487f7350c6ab400b801634ca1fcc00b1a61055e1fc815718c90fe66308c78833f3e040cf41e39efe067a0e1cf811f0906ce7bf8f8482cf059c68d418b82ce3462005c167001634720b4c18b1a01059e1fc81b303c6070c0b4816719910fe60c58d0487ef062c681419f9f06067a113cf75044d08a67b2822887d33d8c11442e79ec20b9a1f3cf5f05cd097679d825c87bb3ce412e42af9e6e0aba1edcf35055d07ce79981f285573cc40f941f19d8a07c20f7cec303dd04e6760813905563b3a09cc1391db90f5e73383d59cae0f4e72083d19c560b3e0b58e14839b37940e641c79bc6071a0dccde10371))) (q (q (ReplayFast.packedGroup 6 0x9420d4c58b0351113e2c5859b089d0f462c5859b07a10ed62c5859b076906de2cf859b0b1614940db43c78b160f1a1e0c58b0b360f02289c58b0b36144a153c58b0b360a9a0e2c58b0389055e2c5815684cb166c13243638b36162c1b143fb8b360fea005c59b0016350c6ac42278b42089a122c5a1048916e62cf8e5c8b6f166c6a045b58b3634fa2d9c59f1cbd16c60a68a088707099c32583828b5f2bcc4aa856d06f912be57d8ab312d21f5c1c4439b95fa0e6c5a2830086670ccc085418d8e2612ba0b5c59b0b3e162c0b584570b46063227bc5a107d213da2d6c94f06e916ae2cd858b078e099426382a6892b159c24a43d387a606522d4c05702b9169e5a9831289231dd435484908b4b2bc423583128b47389c2308e288b432bec7b78ab51ee1167e7298af711310b1e6b582c684831c641208aec8b3b061c574436d82860db22cdcd350abe34da286caed1aba35a428644bb9d3612ea2ccc5311e290ebe1d7831488a30ee422845938772164a07bcaf9059603da2cbc3d50109165657c82cb09d20d2218ec2cb0639164e01d831e8b2335c411e8d728b1f2b8c04183b901bd16362c58ae5190a046c0e241b5836a162e62e80b718bd15d66a88d650ae9157e2af8aee8b13144471a458789d20f6402c8b45073512ee2ac84ba8b0b1acc35a8128870319d41a1423b84762e541c0458395c6045406e432595e20b2c23383250625160671e829b1c7d15fe0ca8d7b1b2113be0a1836e80c30e3c0308360832b14940ca40858a4a02120d5c5250355100e292840282cb14940b2416b8a4a05aa227c525089d0636292818c88e713bc2398af0889b28ec50341699e122bec0e68f1502d2113477e83f71dea09bc79344e789c6139c214414589ce051206ecae3007203722bec05702b915ee57e889489af35fc16382d909ad15e668f86a11a4113162628aea8aef38f44378e3e8aeb35f46a283ce81af031406b8336890f3c8c792826f1dea118a1abcf1d1e3e277c24340c39c7a38fc061835687230e445b583368297052c575457395f203dc229807380e60d22188c0890aa1053e57983111646053a13ace3d04ea38fa2b8c64b068515be13689fe884b0c0c2128a0488e709b42398af9142a2b9a292cd9f04fa36720b3c1671a1a3452243cf1d0a4a3c7a181c48715e628ec57d427186062ea413845658c2a186c09640478b8a011a0c7cae70ebe092a028c18f00a10ade57183b9007e0ada006c53300191586574818502b9157e35c8aea885307740ec8b06884733e41e48ae71a5234ac26d8d0b059d10060ac815c87fb3c8c15743bf95ee22521c6ca870709090e20083fd1ae235cc6b48d5d1692356a11bcaf904862c24543838c82f305e411b41f183e208da0dcc1f1084506560ca81b88317062c696416782ce34ba11bc2370851073611b8f02827304e47498eac838f071c1df81cd1c4915760e38e208a23071c70f4139827214420f7ceb103dd121e2438ae884fb157413e8ae28abb2b9c3b68aea89a714dc57b44758d7219bc3af837888cb007c269417582ea2bea028c0b300a1055623a8aee81470bfc232400d801a055204ec0a30139149620e85248a131424574449f893e2bba2adc6b30c6219a41a143c983d60f22086cae501120432265c4cb15d9156675781ee8aab014c1a545538c6a0d0a256cafb13a21f3c1c340a187be0f84093409d8142027435584ac816f02dc57143ad82f2108a16bc3ad05ae2bd202bc05715d11546572810d1646094a2a7c9691476120a2a6ce970a9714447558138894b129457640d781ae04b21d6ce8d075a3a3a282c01f003a048c57144f995f23bcc77e8f17089a0f7411384f9048a0f9c28283da8a932bdc44c454785de2e341bc454595e60b0c57844619c7a2d6471f41e188c207822a1caf7113111f6583847d03ba081a2a0c5f10bde099a29fc67512fe27f2143c28715d505d651d817481bf037c571453d812204aa29dcaed1ab60b6429ccd651af506d65718c73036912ee1ed82370975134e0fe84d28a6f224c44b812888a300d418a444b88a2112a163cd81058e356c6b2453595ee225214ecaf71129098e78e8f1f053a098a285cd710a1635ca15dcaf105762d3418b414b829618fc5734533816202cc093452588362bec09589dd0a490b8e16a82e3025514c611b8f008a5f12040ae43198ec2288c18c452d969a0d92295c5f10bde04a2084caf5059214a2083c107165a0422293c3bb124e0d92166caef0be2149a0bbc2cd02ee2bc2294caf506c22c9c1b34527813e026c2938aee857f1dd415f45278ebe12741bc427395e20be41394525800604b2118caf115f20b2c049422d95da08c4594822c8a472ba40e78b2103a1148657883b909510386571803b0772038225ec3b90979147e1dd8927071d14762f58ae48a372b9c0a581bc8a331d7c3b181ba87630af409342e582e2016c083414b82960ec457c40b7816e0b9457244eb9c4e2bcc7238e490586384c1eb44bd95e20b2c229831482332bc4162831c822f045c08c8b0689630254095424b95ce18f450a832e80b32bf4274824a80af016402b8af2836b055c0da811b190510862f3866d0ada1262021caf90f46010a16fcaf106262d5418d416985be13aa0b1c1631a1a2ba45738cf909b605a468a8d2887ef0b7c258417982f210820f0c4bd02f2) (ReplayFast.packedGroup 6 0x1a3e006866585da1992277c1d702be07421aac08706a911962778af881270184049423988ca08e411f8b068d1b2ba40c28481082909167848eff1e22121c79482448d172ba424080550cc11a2613e875f056e2b9a296cbaf13fd0d9e57a852d06cd07d60f58ae91a1a34540fa46879a9e14346b584d68d0b2bcc4a287d706f91a0e13e855f06f10b9e0da81eb1a2a17cc6a8836305ce2baa2e9c5d315cd1a0650a89fe8cff21fc57b4195876a065233ecd5d0a250b4e1698f1c837f06fc573467b859211a2248cae5190a046c1e344718d5212442388ae689c3347c6908ae909c2079233ccafd112919ce0f6828c897b12f4578441583b60134134440f8d522bb428a84f50541045e2078415022d19c657281fd0256021c2a8407380e60dba306cae500aa18340b8465d82de19721a5c0b30695195e0af86568cd717ac24843a7874e02d2334c15f0255199e0c2846903a9199602881268cc71d7c31e83368cc30a5417542f58c96156a06bc0d706790bce17a8b7705e507960f2812a8cbf25242f580b485e317ac354877505e1194e0cd86528cbb051c0ae41f583ea196e26385f2880b2b94193840503ed19663b783088caf0794284439387260e5c5c68aec850b13cc1424121824201aa29cc75f0b0a0de21a0cd4f0a721762188c45b033107d61e481f50b6905b63ba816c81032b94089831080ef01dc04083408cab01dc040814e8ca7064c09345b1942625a42d841e39a8a353c0f18aea8b5b2bdc2f585ac821b2b94089810c8ca30de45bb83088c9f35ec0d5464d829a181a323c47308d6183c5034645892e27f22d0caed15661682321c14d0bd912362468aec8b5b16b457b458d95c631cc2c646418032005c00d81c08c7f392c20846398b2e0b64575463395d60f4431946378586384a319c2d90b2d14ee061813504e90f4e6a7853a83872bcc71482dd0bed067e0e1819e8563015c15842a18abe1adc1ce419587a60a840ca462f8aba38d220dc41b04e901ee100807a828b09ec0a240d381a604b2126cb75049918561d6861483c70f3417341b38366078a316c53b0bb1159664d8565193118ae0ab82ce8c53392c2db46279cf211722bbc5e90b7215dc1eb850b0b2d0cce19683328977384425d45b39d0e3a6a25dc2ad0bd216e41618e2907ad1016044810688073a1c25d400d8022004c006436d92fe1acc1b641c78806071a0b2c165038d089e20184048387089c0e141b3844e06ca208c5b3082118962d98e728b6f16cc738418b831616da0b3c1670b6d06ae6cb81aa8b6b34ac2da461b8c362bf22e8c55f06f10ace1598aee88a3114457845878b0e2bf2232c01d08c900d61f08034884b25bc2e8402f816600ba11dc23b15f5097e2398424844b1afc4b7864b04bd05ee112817a82a3052c0a8418180ae0602309c039022b04540ed804900d5021630980848b43192c15f458b993632642d0812285a7162c78f42bf95da171415f42b585a60ad2311c27d06f1188657d864b0b35187e0c1817f024d144e28980848bab175478e461d9b0e17622bacd7b07a50b9e1738574876f39e47404195876e065230dc4e903f60e6a30cc945096916be57987d70b5d185e05c81288c2b156425ccf0915f62be4779826f0971099613283cc8c27351428945d79e122bec1378991085e3bcc2eb41698ab205a2122c3db04891846239846b084a183e4b48af8837f06fc58d81bc82c7058c2da4423884616d22dcce490b7118360b7830885cf0a846bd42ab95d2343426d816a848b08a4155822705ce070c122819e8c172be41a48b350689182608a81db00d5181e13389fc8c070864080812c883704dc06142a185b2357212ccf1d1e3e096420e841b054116860028564847b35c46b9823d0b41180657d89d10f9a0e2201ac17f006917fe20d834885671dd415945d383b2174a2fec26305120b920c4c0570311174635585d08bf7384c5788af31c520b742e544d99c7a38fc2bb84d88bcb2ba468684db076913ae67c8ae715d2343426d85e488c316e423084ea8bef38c42f445f59b2a06aa2f9cd290b6917b65008bab13f904661a681188bd3391c2dc45e5859e09922eac5d51e3d178e32489d30c761c4c1ad45e184ca35422efc46903a505a60f8854b02d1177613283ce8bb70b9c12244fb89f616e227bc5311eba13da2eccd910329175e29884f79e2a3c9c1ed84f6812f025c58344dd89ba16e21e0c3c1010912e6217853109720fda2eac41b083a04aa1fcc96914760fe22e9c2790375174632585528b9f013c05980a286db18b43238380806b07fc1b6402f806a00ba22bc75f15d5113e227816b08ae173616e8e108b970f5c22b4107820e2b921eac08507aa17266b882411ae50f9e7848eff090e3c4479483e68b8f2a7458445c395de19bc1bc45c192d2120a26ece2915e62bc470982dd09b9166e2cd8afa8b7f0abc27b45a1848204aa27dce2915e6387471884fa80132564004459f9dfa167a1fecf271e220ff427b459f9e220ff2130cafb09160e2413087cd0c9204b22cdcab302e9162e4ec89db16110e0e57d838302511366436812c87cf0abc1f483e7044e091426c448795f63c2478884868a4b0f9c12241698b4205a227cc5a109f1140e2cd858b0a050fde2d083f688af167c22b40078b36162c2928006876f162c2cd83b68823167c20842518b3e)) (q (ReplayFast.packedGroup 6 0x42e0f985da808b2b9409581fd008a042a2dcc0730255134657481ed09a1078e686818b0016058c6aa8243036a13ac6a882c70bea071c20584111c9638d42ae81e30bb11346574829509a1144e020803f065d142e2cb8513098a142a24cce6508be12622d3c6a90eb61b82230c5a706f9086657686a90eea08620e1c1c308c217a21ebc5e90b72168c1eb433b8d7e0cea378c3a5073e10a2158cae903a60ac40e846ef80aa08ca348c07b04fd026e573809f0136289c2ab86908ddb11c4553824e8d4702dc0d745cd946a2834504449b8d460572117ce2915e6101c20585cd0a2103ce784842f01e5017e030805f093608ba02fc06700be0d7a372c6870be91b261488b61041d14be0c2852e8303027c04d81808c931924574403d807a2b9a09bc13702b5118e2318e8c88132bcc05686c8880f101c20485a31c69108e6a2868687eb06d421184eb0dc90c3602a848106190b3e0da82ce87e70fcc1fa81be8dd72bd404183a107660d7a374c5a10a6d187657c87ab13a20c821a0cd5d1a8a361c1a043d38c3a11ec1e946e78bea361a190c32115f11b960f185d91b0d1abe7ae84cf1eb50fb678e826f07da2be217fcaf105fe1142108cb070422275457d427184e22be2012c02515e10c2e2748afd15d61abc4bd830a87172bec1c38baf07150dee577877506f515de15685768dc735a46bf46c795ee1b6215cca13057117de5798e27058617da2bbc6c70aed1b863b787588dbf09fc18846dd857a12a2301c4710c05124e57b849306e91b6e5098a088d770be42f64485890a2bea324c15f03ae1aea15cc69f08e60ae4578403d807a076c0dd45a781820dda067caed0eea171406744858c922bec4e98969070d0ae62d386da856b0ae415a434d890a065a0c0c14d0da505ce0b9818086370d3418d46db88e61a7c18a463b80ae0c0c0ae433f93fa0c0c0ae432186422dfc19f435b8c761cb41ad46d986ea2e92349c63d0d251b5e509852c8dab35140ca44258cea1092004caad0ef228e400446a18d42154a358c6b115f91006181840088c7118c74746d3947627f2285c5910b150b462c882d10a15115e50d84568da3207c40e832e8d9f150c05a805915e9079e0f38b068d9b1f541c3430b850e13a4185446795e20ee401f84668d97114c240844889db2bd427683a906d51b264a2837c8bff2be416485fe8343072c0d0815c850718f434840db95c609f43af828301b51b1e2d185e88c4f17a43138e3e8d8b35141e686c3836a13aa18dc2c506351b061d084288d7f2e0c19c40f39e2a03ca20dce6d083617a224fcaef093e17ac57b44f195ee13c41ba46bd803e19a235dcae903a22c940e946b995de115e337852c85f72bbc2af84570ca108ae57285c512921dd42f582fa80b7016c031822a87a72bac6a283d289070a3c24146b192e21ac22c7cae30226163a300cafb14761802001c26b0006056a0c8cae715f218f450a80ed0322035a358ca7f06151a9e0a3838083330bb40cc428195f20b0414042d595e2116c01f82d48cab2ba40c18295009e0ba2076caf90c7a2854076460f88e614b450484530c1d18567798e87083e0edc30a43f79cda3a1c20f83ad085e19541fb44a580b61292313c5e90aee21b471e44998c4e3a62065c66d0931031e06380cb071d1a46573849d065d0d1e0478095068d075614a805503a919a657181fd0d2204aa01bcaf105fe00da0a4cae70292075c0df4471956a2bea1d7caf105f20eba0c5c18b1a3e059c28b8cf919ee2d0c690440595ea2b8c57883b9126909b657c826d145d05f6571804102f90cae3348ae885cf1dd42384195832a2baa077c32b080903a607480ee854f0a9c173469b854e1a6a20ac41515d11a6634c8ae489df13bc57446618cc22ba232bc65715d1191e43f8af682db05b4572431185f20c421cec45b0c8d05161de8144849f2bf4127839c86172bf41858ba687331a9c577407b86e601ea1aac0b106a90936576824d07310bce1798ae48a8f151c57746518ca22bba028c30500a1056e0ad8e8c89c3006c00b84e08c2f008400e84e0894728d4251451d88d206fa244c2950a3a12222d8ca3b0b6101f6571811300fa037a25dc4bb15e1009622980248a732bbc33785388b7f14e45774137826e09aa1fecaef07ab127429c40f395f23bcc07941b39e123bfc2438f111e5216fa066c0cd0c2d056e74782d702b503d616b8413075a10bc74d85590a623c5479383e9036614941578f231e223bf42a58e971d0239b41ea84fa81e73bf457d8f0904de0ff2078c6e9053d03be08980f101ea03cc07780268ce7076c33945af95e628ec2d742bb88b60aea334c26903a2013433446ad80760c4a011c1d100460572355ca3b0a8227f2353c2ef171206ba296c52d14011a9632e86a39676072a350c14702b91a7e50a8a1315ce00fc57844c395fa2252142c4f5050901ee03f807a863b2bc4229831c891b2bb426186a90919135633784d48d3b3a1c20f83ad085e0f740cf852507b619567938f150a6215641dbc3b71d39081e1438a7f0735009e0e48207004e04aa231c8f912022c2214ccaf115e619541a6829883e7118c0f9469b85ce1762070cae3057a0b14299812b03fa0382193c32700d51a6614a80808ae72be416585728d2f0b041b7414f8caa14a40488079029d1a5657181d708d207f4348c08301bd) (ReplayFast.packedGroup 6 0x9bc6398ae319f218cc70e84fb1c6239b420d8559084a05341f3852b0b96135c2a38e110776036a2d0cae70ebe18f4112809b0a6d126e57686a90b7a1c5424d43018ebe289c24e8692850f001425684690c05010e26d8af715f622545798ea318e607ac57183110086136457686a90432168457a805906020a1c18385670e15010e5728c850c2e046c2f9850309c2104402184d887cf3c242178e65093211742a581cd1e2a0f9c0f080f3094a000a021ce6503d6361c365822f04a238a47088f5d15e62bb416c8d5b15ea2bec137805906023bcc1438d451a9e18b418e870f0b2e13ec7368e87076e25a420f85590372010c686853119f203cc22785a28e1f356c2ee8d0d078d12ae3b884aa85232bb410c86a90eea0a42386c585029a04a423b86248e1714dc57b42f585ea14da384c75f0cde1a4a066caf7057e0acc44b80cc8a732bdc05c86750a6d03b62c280ec89f30b3429c40f1837213e2076cae70ebe18f406480d680871aa43af866f0c7a0c241bc804301e214aa06bcaf915ce19bc50a863d01da035a30ec5970aed180e02b8147039d123e132821c87db015c0a3852e85232be4247861d0c060a42080caed156604021f5cf1d07da17541f580608a13015c0a385088bfb17f41ab4707830e0e62382c07b0cc91c0e05380ab091d15c66ae857081a32bec3eb8a3b071203440ba47018792131c2f046e58cfa14342e384db15ce33dc1e486e48dc71b8c2cb46918b9e1a421c2c73107091bfe33783988dfb171c16c864e8b8f17840d5411d823a171a168cd6505a11bee04a860a8c0f28ec30343938e2a16f41c946f99476099c50446f795fa0f64175861a8c87139c1cd41e7816e0de2032c065046904ee0f3813b08c5175e4498642895f175c25741ab9aba359437181aa8deb0b2c27480608a7b13741fb43ab95ea0ee403f8630874718bc27e42d18afe0b4410e431d9c36156a0f3ce8d1d1e04dc1d583a303cd009657a8af105960d8418e802500c214f22b8c5e10ae10ce605f80bb06711bce642860519051bbe29880f28ab71b242ad46e59aba3594576864f03560b44371cd450bb90fde73283f68dc328ec29f46c5842e15e22b1c84306e905ce0b9856286c32bd416584e906c11a164b7855284670614119463195ea0b2c274838e8bb302dc2e145b795ca022408982528b3b2be4050834885770aec5784581892e167421f89fc88373a6c1db82d7083513f631484fd0b6d15c66b2821c8a8b10c418a41c3838612ea26fcd8715d22b9c26d81630bc21b1410e44d991322bda022cae501660112252cae708aa0522200ca3b0d09018e03184a483b719d44ff406b83b60134035439787b219ea153c129029a15c2007c00f08f604f20dece1315e235745738cf909b6021420082a71c3a0ab2038ce6d1cde172c73289271c2501be038806f03790c6e18d8af0808f2b944a485eb0eea011a0cec19d15d10e561ca8639072d10462fa8d8684eb09d426c8af105ba2bca061c0c30b02151212ac63f04aa1042152cae9054a076c0b784df0a45168e24c854a8ab718a42db82558b4638c2122cf150489022e572808b00aa07f4058825481e32bac31880f10ab516d657c863d151a2894138449b872a19741c941b5836a16d468682ce824311a4090812a8447126c574421d9a8a2bac2bf85d905b235742ee41d3843a088c0e94291850e29fc14846d989e613d428043cf8bba131c1e746d582ee09c2331c66315cd1436281850c870b0e1447f88fb025913e629884f88b2b2bdc44b44b18b2a01cc25846bf9aca193a0abc1570b6a343431543fb87f61afa365c00b0a06090c27086e08d43002c28182430a1a1b820d0c1a115d118964b786a0835319f40d445b79c9a16da208ce4d082115767258624880f157420346c98aba38da288c511080d06ae6be81aa8bb335f42ec416782ce354a281c1671aa9002e0b3800a879b140c1e643cf8a060f3a1e4c5031aa106d60da83c883d706d40f5415782ae0f2232fcaf70cbd0a9e15386d48cf70be43654195854e06522b7c4550add14be2978ae88b571bbc574411982322bc218cca8d063115e63648afc89af1b6457b41f598e605940da81f51b0e06d40f581670b561aa4361875f0cde19420b2cd87036a07ac0b381f50cf605942fa84d70af11a965728c8502360d8a2d5c67b0d49141e234826885072b9c3af828289af34345748ae5190a046c2d5418b9b0e34340c58aed1ab6141c0da816503ea135a275c1631a1a062c2bc81b509d51b0e686818b02c619ec6c381650bea1b0c2bc46bf84861afa352c1650d4a17d2370c5f502c91afe372816489af135c2fa46a59aaa143233ec15703d515e66aa8d51058d13865768d5b05b21b8a168c5c909c215e4168467b8016355412144d79aaa35a426b4627836a07ac0b3800b1a8a354c121822703ea1a1a30bcae5190a046c0d445079ab62bb400583ff04860b646a38d5286770cec573446584fa1942200c5e907ae141c30b8084876b0ed423243919c4e38c45798627038638420d2c39115cd038e0d281a301c5072e0ac830315d2072c59d84008c732ba40b781470d49176e57b889485030a04332430d861a2bca26ac2f90ca61b2a1a6c297078a0d321a1c20b09aa2bc20d0c14b0ae20d0c5768147052a0682232c6390cf907ce5738af9028605fc232867b037d)))) (q (q (ReplayFast.packedGroup 6 0xaac30e8e6f09323a1c1db81ef083e07c412742199cca2b8c00681f51c262bb416c81eb006e02ec05f813102fa33e40da850309c2356c69081750bc23594327851104a22b9c79780a5014e09d471485890c520862127ca3b095d08665718af515e606bc7798e2915da0b646ad80a5014e09d47328e13112a3d746a28d871d461774316859709ba172c078ce6d09323a1c1db81ef0a96107c07841759a1a0b3a098c037017602fc10c8afb12d22bb416c8037017e348405e8c9b014a029c13a826f15c600345788af5077239940fa8e1318e607ac0c2813115ca321430b85f31a8a361c28186871a9e1c3c2fa862d0b2e144470d831d055a09442f48e6d1d0e0edc20f824f07c60f9421e84330a660b5434a88951566180c7ae8175019d093e01b800d15e22bec060831102e50866573817d942a1c220b9c61915e504c60068af108b62b8c01f8aed006e2bd41dc856b0cd62bcc17c811901b5034663982cf15c617742854037801a00dc57d8ae70ebe18f45738a150a9e19bc19780ad02e605f201bcaf71cca2b8c0068af103ea384c01b8ae51b0e31cc0f584db0c2e17cc2818af51a8a1a1c2fa851104a204c457d896900ae22547ae821914760e7406881810a7e14da10ccaf515ca01ec578803f1cca384c5798e2905ba06bc2c48e791de63a8c3148e85083e0eb405c8f2f0972156474d8219026d08ae578803f07720c94751861481a301ec14a896915e200fc1dc8057030a173c13f86ed0c0203440ba812d028e142409a856105d210ec171421986a6182205cc5cf0dbd00de57d8037017228ec2b6853f0a6d02e66868afb006e06f467c8f2f09b6361c44a8f5d001a086457d86a9084a0acc05c8536843339945788af305ba384c71481eb1a2a17cc28685f50b1218a45718af5035e3bcc0fa840b04a23c2413782cf0ae2137475183f6837b285435c41af95e200fc1dc82cb08ce2d4c2d2403783d6136c2f58ae30262343468a85f30a06361c57d88951eba25a40068af115ea0ee473281f51c26015c0b48af30b5e28ec2a787d719f20b3c2f082c70bea14441288037084a14da01bc571063a00dc10c89d304d6105c73c8897112606f42c2814d0de606ba0dece6518e607ac26d8d0d1a2a17cc2818cf9059e178416385f51c2615c418e8e851de609bc4e889d304d615940de8e9b1cda06e47408e9703de1bbc751854a843308ec1c486ed087a10cc290863902ee0e644f6832083af061421e843305aa141a01bc3d9006a00dc30d416995e2116c0c28969007e0ee424082f9072e09a429081d705c605dc09a848b0642278c4f6823b0c720e62098cafb15da109416c896909b6399457a8ae3001a2bc40fa8e1318e607ac02b88951eba343468a85f30a0613840028ae5190a124408d84110bc235146c385110e1e18b412885971c360c7415683d71cda3a1c1db841f023e3cbc09881810a6d04c62fd84991d4605a208fcaed15661aa44b4826f15e22bd41dc8185019e28ec2cd8261028e04d424d82f7087605bc16a85de819f2bc457985fb072e12647518ef303de152c0dc86ee800b2bb455984250d5225a4571803f043219ac067812d000a036c239845b0a6e03b605c89fe81b72b9c2f58ae307721aa43ba82e708da06ec2348083056e036408f822a81a721442ca85d68193076c29b400d801a284c57d89690dae076c05c870a801b003433f404795da04042f1816f03be08ca006c0db15ce2bec2a78af301b62b9c3af8a270c7a0ce40068af715ea2bec571805701922bec06d8ae70ebe289c31e8339001a034c21f8af5144e1bb402340d395f6036c573875f0c7a026c02b8af315ee1204449818c81932b9403d868b05da03241f1827f112614cc329855500820a0c44b40c98d1601ec14a889509022b9c31e875f0136289c337866301da066c32981fb0dee0004103858504e20a7c06487ab01a503b6573863d144e1d7c345807b05da19bc1978041112a026c1a5896903f61bdc449820701d9036e57d804315ee2bec0c2800d15ea2b8c02b8af3090204c406d83e307ca224c3828ae50ace063206dc13115c606140068af309022bdc44a8af500ae093c44984f309ea036c57d80570ace063657b85eb112e1c32098cae3001a2bcc2408af500ae04c424b83d907c60f94382810315c904c65798af7112a003457a8ae300ae093c27984f501b6003457d8af514261bb4023410395ee25242f58afb1126002426b8897125a24940a685cd073218e43b8811d09262c241c38a8711a20c1c073c7310719036e572807b15ca0a54240818504d2198429781d90332088413b83c3020d011e57b89490bd6224c44a89690012150c26b86cf112e081c4968925029a1c0c18383990b9a1dc4584849307090036006848115e6010c57d400d801a2bec021c969147614e436d400d95da2bdc57d85a109b2010c1ec8ef315f62bdc24b889307ca0f8c0c284db15da2acc7148af30d52399457a8c7303d62b8c02b800d00860f941f183d9092e2bdc57d8aed15662bcc3548af515c60afc1f680db008e040c34740db94260a42006cae5190a185c08d86650a660d5400685f31b0e04c403f8e79011a140c365839501ce1384686871504ea1044248840b0bc20944316862f09fa0a1c0c680bf01760c047518e85083e0eb413a8d8715ee2bec44a8f5d1c522bcc6ad8aed1cca) (q (ReplayFast.packedGroup 6 0x19bc50d86f8817f049c13f813f027902f657b8943124a0dd201ecaf103ee2b9c01f8969025611a4035832b007a0c0c30880d50d760c5a05dc359024102a61f883ef0a39028e0e283ce811f0d4c309402d9c4e2bcc317802c80fb105418189fc807b105412f803c80d707dc035812a80df1d6c32c404b839a10bc12240479a8a0f02016c6290c6e0c72002c00500572bf435b86b080271b8c70e400d8cb606d2002c00d0abe0014573866f00262bdc0028ae70cde063c0568897051e0bd457d401385f62b9c337818f015a28543af863d066e03140c48af705260c242e1878501ca17bc08881250905001657b80bd002612040c2800d000a07fc1008b4515f625a4571805710fe2bd40168269005622544498047031a150c2b3825b0205011e572829500a20d3408381fb04fe0f0c321402d90fe399457a8ea3017a004c2408005001a06146a28d8704022bec13784db03d62b8c02b8af11c2606bc0fa86df01720c441dc8ef301462b946418f090d5e02dc01684751a1a08540b181d71c3633e41678d5d01761b242ad85dd02d2101c73c82551d0a15ac07a404395ea10a4273846901060ea41b2401380262bda016cd0d0151004e0098a1315f625a407681db0a6d00ae10982170445004e57b8ae3017a21fc57a81af1c26361c0f58d4502ce2bec0de81630d0e17d41fa8e65063a386c36481f50a2209547978ea3112a034c7ae84dd1cda1852002caf7000a2bb457d800d0abe2acc44980cc802324b418c400595ee31cc0f5800d15da0b6426d8ae30c2e17cc05d800b1ab60ffc2818423038e0014708851103f239941288af115f602f4572801309020614642842504de157c02b8ea3112a2acc0218893008e3d7424d8e290a5609d42c484d70c5239e4742841f09f209d47148d0d1cca2b8c0c2811b09b631cc67c83f50022386c27d82ad0b9601c420d855903e20f9a009caf715da00145788afb142610944b480ed0a6d00466a283c0800b2bb40088af715f610940098af5000a159c269401395ee21fa008cc7303d6003457682d909b62b8c30b85f3017602f45728af7005e046c64282dd03ea2bec1378057002238a4117806f030a1b7c18882f90902004c025802d00561abc25383d31a8a361c387862f0b2e18fc27d855d10fe2bd4732814f077239b406f838f1d0e0edc20f80cf061e03a4123406f95da004475180bd15ee2bec212896900de2bdc43f406f80de284c076853680df356c26d8c7315c607ac30b85f315ca2bd46a28d4f1aca07d457682d9017608bc73282511e5e38a457b811b190a0b741378e13035e162431488951eba1c3c779857509ba3c241fb40119d4631cc0f5800d09b62b8c30b85f3017602f4572802f15ee046c642803f15f628ec2a781f9073a2bd41dc8d45017e061436f831109020044025802d005601f42538367071e023c070869500de148a05fcae303ea153c1fa84071cca094457a8cf905ba2bb421282d91ab625a46398f2f07f2060470981af0436343470d831d1de63d741e082ad1b0e17a415580f0817b02f457b40a98abe0fd4054875f06f502f657d80bd15e2010c57940bd801a157c05f85eb017a0554579856d15c621fc57a83b903fe080457d8a3b12d216b42a18009112a010c0b9853701f218d433a86e11412080c2c384a91422282c0bb8236817f2b94571887f15ea0ee457d8af3001a02f40ff8201017e173c101847b057a010c25440bf95e62bec51d8969030214fc29b40bd95ee2bec57980bf15e62bec0fc8af5017a15ac00240bd95c62bec579854f147635140fc8e6507ea07ac57682d919f206d405d800b1ab60ffc2818423038e101c128842509b6015c2c685dd1b0e165c70e855b072239b474383b7083e25143eb8895008611847ae811f017902fe0218af0817b2bcc4b481810a6d02ee28184230dcd02a66c38c7303d634542f98ae3068215c42c884c50b160f1a053c46f028900be0c1802e801b003457b40a58bc234341e340378b0a18d41c0400d90fe2bdc0988037017e348405e8c9b017603040548afb1cca2bd4571800d03ea384c63981eb02fa2b9c67c81b502ea140c2f082c7014a15ac6868ae5190a1a9437e84df1a8a361c2888e1b063a17941da82510aee39b403d8af114760e7444a81731eba02e4797822a814b399401b80a5014e09d40068e131c5207ac05d80bf02fa33e40da85031a4205d42f082c715c604c45738af31b0e17d42c4862915e207d4205825115ea06bc7798afb04de22547ae813915f622547ae8e65006e02940538275001a384c71481eb017602fc0be8cf9036a140c69081750bc20b1c571813115ce2bcc6c385f50b1218a40fa840b04a22bd40d78ef3017a326c137805701b63cbc78484df1d4614f209ccae500f6351405c8f091d46099479783f7043a137206dcd0d1cca384c7148c7303d633e40da85030bc20b1c5718ae715e6361c2fa85890c522bc40fa840b04a22bd40d78ef3007e0ee422d831105f2075c08c869105ae172406d8c83082e35742b8808509ba172c7368d4509323a1c1db81b703de06e409c86ee826300dc05f8d21017a326c05d80a915f63994571800d03ea384c63981eb15da356c16c81311e5e25a4212817d15ce33e40da850309c205d42f08d650c9e144412882190ad215ac2268d0d043632141e88f5d0aea35146c38e1b063a) (ReplayFast.packedGroup 6 0x2bd405a83a71292041c03b806281132b9464189490bd618ac05a85c715ea39942c481af04a218a4779869d1cda13741fa40638112018a035c07b0761016e02d867515ee19dc29b405b95ee2bec354806b000a2bdc29689690d021b4c579842500b61aa4578809f08e600fc1dc805f05720b1415e800708d2188c0dd82b700fe187a04fcaf510fd01ae57282b280c707f4035405f8106163c34481e680b70014573866f142a2bec296403d95e200fc57a83b90b1e07ec03f866901c20c4c048835e800b001457d40158bd61de41cc40078be214da002caf1002a0be457b805f030a00fc22d8005000e00f457a887e800f001c576842500b62bdc33b853680b72bdc00a805f000e2bb4002805b15e21aa40f3803f030a0be41dc831b06121a540b785aa80b72bd443f403d8ebe09f457883b90d12020c250400795ee225457e801500be001400385150a1e00f457a81f8807b0a5402a8af10b9e00fc17c84810772148418d82bb019e0af41a8834f02c2034c333842901060ea411c400795ee001444a8afd00be2bc400a80b900f62bd443f400595ee2b9405680c515ee225457e801515e2017c57280ad0bd625244b4845b007e061400285150a1e2d841cc816f0eea192405f827d0ebe14642e9800703ba2bc422d803f05f20ee40d78521057609cc0bb834f0db2140404184e7047e0ea406c821100b60c840a389e30475001e57a80b4800b2bdc44a8afd002a2bc402f8ae5015a17ac4a4845b007e06140028397023e0e6404f816f0ba61924003827d171200f4578831107c60be44b4845b007e2bdc1dc82bb014e09cc36c808301b2016c031814708f6154c0978536807b2bd405a400795ee2b944a4805f030a225457e8005023e00545788397013e058c6c384db1a1a320c67c862b0ae202b427585f51aba197c57a8af7112a2bf400a8af100be029c0c2845b007e00141cb809f0ba60be415d86d915ca1a341dc831b047a384c31385111c361b2412a8cf91a1a3bcc6c385eb1906136c78482dd09023d741378ea30cbe17441cc8e6502de0c743248543007a048c2bc84e31a8a31cc28080a3000e05ac0cb85e91cde0cc473c8e8701e9031657686a9056502fe57b8ae5112a2bf400a8af1015a17ac22d803f030a0be4240865f0ba22bd41dc81af06360aec1a78543008609a402b809f0ba61b6428084e3041d02b657b86750cee14da04fcaf7002a2bc457280090bd6252417c89690ebe07e43378a150dfe170c57a87710d66148436385c109a605dc51a84ff01f5017e578801505f2120457b8ae70ebe18f40fc8af50772027c02a80ad00be2acc50a866f0a260cdc18d84bd018a04d424d8295017e10b432b8272817f173c0fc8af5112a2bf434880be818b2b9c3af8a150c7a19bc0628969044a2acc35480550902122c33785c3061214ac32e86cc80bf2bc42e78ae703f22bd41dc863d0ebe0be444a8afd15da1a4450a866f0a260cdc18d84bd00be02fe4b4889515fa2b9c3af863d142a19bc19b829500aa07e457a84810d16072413481fb03da081c095813501ad017e57882f915ea0ee418d8aed00f60a5434880550b9e120434581c904d207ec09381ed057a11fc02f82de815b2b9c57b80ad0d5208941668536815b2bc404f801515ce07e457a8af7112a2bf414583b90c7a1d7c17c8aed00f6194c15e8a150a26151202fcaed15ea0ee4077812b05f6022402f409f95ce2b940728aed017e2bdc57285eb12922bc400a8ae703f22bd41dc863d0ebe0be44b48a150cde092c0048513066e031425e809f085a0bbc2e183af0ee21acc0bb86c71412134c07f80ad01f5027e00a8ae703f22bd457882f90c7a1d7c50a866f0a2612f41dc8af7112a2bf40028af105f22b9c0fc8af506361d7c50a863d0cde031419b8ae5001225a42f5894909021bfc2e1816f0ee21acc35a86c71412134c07f8543013e03ec0bb831505be109c1a7820705420644142813503d20caa07dcae50c7a16d411b832101f6045c24540bf95ee2b942f58af1002a2b9c0fc8af507721d7c44a828b05e20de43598537088a07e4576819b15ea2bf40c981fb051618f4002858701d6285421f8431040e1b541d7401583f22bd40988ae7030a2bcc3eb8af7128a225457e813d028a2acc0a7813f02d22bc457385cf007e061457987d7052a01ec067816103fe0ac400a80bf03be178c2218155096905a651d896908721004242860108c2015c24d812c82ab0a8c15d414f928a2b9408f856d0a6d051657881f915ea04c45738af7112a2bf457681450b9e033c0b0813f15da0a54573818515e62bdc21c85a90801051609e8af715ca16bc29b413f95e61f5c57b8945000a28ec1be413d83f22bd40988af115ce2bcc57b889515fa04cc4b7813d0b9e033c3108aec827b04c457386b315ca2bdc57985eb030a04f433a8439080211dc02b8624827b2bdc5798005080104e674b8e791d0104c62a78af2824b165457b85eb0243224c1fe411f95ca17ac0b641178b760bca088c5fd15c9040e5768d5b05b21afa078caf105960bfa076caf90592045c1a440cd819a2bc2007c3e5001d03a6094849d0aae19cc0f2828c81b70b3406d40e58d521dd424f40db8b8617bc06040d588b20512069c481030a1c140b081d4819f01ec1dc82030dba049a066c20308cd00360f58d15001a0f1c38082d08183))) (q (q (ReplayFast.packedGroup 6 0x10d41018441009200ec03482df0052073a02ccaf715e6251457d8afd000a2be406b8af509d201640a28af107720b2c0308140828b2bec57b8af315da1aa406d4121816e04820a0caf915ea13a407b806d0281036e3af80da82832be41ec8af509d20ee422982cb06c20eac10184b1096a0da42c9413f897604f6736812c8273356c6b28aed05b22b9408d8c850aea35141e7412d81f63a041d680ff025904c657a83b90c61042e0cf82af0215035e2a1800515f22bd457b8afb08ae2bc41dc866f15fa0d8406a83ab0262035c23986b8825319bc2ec812904a5035e57c8af105960ee427480d682632be457882cb077213a457987d7147625141bb86450c1e01cc258829b0d59035e06b84b100760d4c18940d795e20b2c24b83e10142035c228407582ae131c03a40a580ea08bc1288413075a10bc079819f01ce0f6c79385990ab212fc052831d0c5a361a096c42f0ab213da094c16f0611048e784811509ed047e0cf83db01cd04762a683db1dfa139208bce2715e6102c31b8510822b14c421b41018a623c5a07fce871d3903ee74284188017002c1ff40f58016090a079cf5d07b903be7ae83e881cf3d7429240e188fa2ba203ec68d00f9036613382a681af0bb41a1406f8d5201ba06ac6f515e9034e1ec857a81a303141b14015802a2bba067c50f01a9032e06283cc81930e8c01640c5836a0f2205fcd45079d02e6576800302b61c4c15240ab92aa28ec3eb86070bce15b4170885c8147361c57682d91ab6165c6a280a2815331cc1e440a398e6028a04fcd4501a1026e16480a881131bec0844075835217ca035c75b0ec2118a01bc4bb1cd900ae2008af28023081431d8376800b001457b8893112e00ac03a8ae515ee17ac008816f015a0e62015c14d0dae2bea008cafb0056001403a8ae501362bdc44b88930bd6252400880bd015a25a400485cd07321dc408e8493161202ac02b809b090200ac0c2800500ea2b940568afb12d2173457b85eb017a01ac29a8afd07321dc4008811d129200242498b09017e051c0e88893112e02ac0298a1309ae191c57a8899016a33e401b809f16122a1c249896914262bd457e81330c6a022419e817707b213a430d85290a2a143c378409f825203ac41380890642052c1ec845509d20b2420680950a5100de002807515ca191c732802b00d614d457e8d87190619f426d8d0d1a2a17cc57b85eb015a0e643ba86a1013e14342fa822f04a2026c3468185090213bc0ad8e290c5615c41d1841700222bec4b485cd017a00243b88b09028225242498d5d023a135c1dd8c7304de2bd444b889911263d7475181230256021409a808309f639b474383b70ab205e405c8053006e051c0e881390a96073407983d9006a186c11a85150a1e1b0205fc38b006e234407340ab950e12040c2870d017212540558384806f2bdc44985eb071612b4468838d0e5a04b424a803709a502e64b48481030a08cc386863903be1254256835b025902d606583fc813f2bec0028af7112e224c2d8409b800a2bcc57b8893112e16c457d4075800a2bdc04f8af7016a00ac0c2806b052a001457b8afb112a2bf403d80b90d1a1924028868b0b560bb4332827f03f60ad409581fd010601d457b88930b2a16c203ac08115ee135c2408185124e0eec04d84490a2a143c03a804281732bdc57d800511262bcc2ca85b0816b2bd443f409f95f61b5c33a86770a6d02062f580b7010101d61e186eb00ea0c3204dc1b1035a036203bc49d084216fa038c2cd07a901ae035800500e201dc57d406b95da1aa4572806a80ef2bdc50986d712d219dc064406395ee225c57b806280e3027c03b805515da1aa457b84c3005600140c2848115f609bc44a88931566126c05a8275084a14ac26b892718e607ac26d8d0d1a2a17cc28184e11cca2bdc7ae81851c52046c57686a905b2356c7518d87031601ac27c85f50816321467c82510c661a6c27d83a300e23a1c1db841f0ab205e405c8e1105f200fc22d85d31a8a113c24c854b039a03cc1ec84a50cf61454287809a817339947ae81851c52172c24c854b039a10dc78480f31e2a12940d9800303c239e422e40b5830a2bb42f1810103be029e0b785aa813f2bdc002859515f6224c2d8409b95ea0ee4165831f03ee140404184ec80ef00145798af70b2a2bec44985b080d72bdc05682b280c7224c0a682b280572b9c002809f15ce19bc3af824b15ee001431e809b144e004457d8969112617042e685851472029c57b8ae70ebe01ac002863d01362bec4498585091219bc0d2807703f22bd41258041005601ec345805b04fe0bb409381fb056a018c29b40a795ca25242f580bd09ae225c41384ab0111027e22b8afa811325a42498b09150e26a203bcaf30a9e2bea035cae70ebe18f40028af701362bb457d84250a6d018e02a865703ce1204342814709a2194434c812a80b701540cd8305069500f6572811b190a35141e04005800a19dc57b86750a6d0016686805b15ee00147978e1315e2189c75185ed15f63c24137889512d228ec7ae868115e638a45738cf902c613ac16e84db0816022457b800512d21a0457385ed14762bcc296869f08e60c0c02d8aed00562bc414a8159005e072c0b0815f00c617ac05b808103ee04540958299041600f443f406395e600bc14a869f15ee135c1dd82b900d6) (ReplayFast.packedGroup 6 0x1aac2a08e2909f627f47368a3908c6105c2d983ad0ab200640fe802d002e020c00780e306de0b041bf80070c3e192c338808702de02bc120824c805b2b940fe8ae71b0e061c639811b190a136c67c8af90256030c04780dd0c26384413e827904f60d642e58d450c1a117c0db83c50a9a07841318f09009500ae732800119f2145c64281570a061384572811b15ce2bd40028af9004606bc63980c50206356c57682d90016071c6c3862d080e094457d8af7014638742ad81870a5a283450b806f1d463cbc3548ef50e0e135c1bc8777124a20b403582d30976105c73683ad0b66156408a80f3033e039c1ed8f2702023bf42a68e791d01006677a8af9003200742ea8122804f2be40a4847303b614da012caf515f20b240444023877e2bec01185af15ee2bcc3eb894514760ddc0008ae715ea001457c80250b5a165400a854304ce02b42c38a0908862074233402395ee22540008cf90a2e2bdc63981b50a062b9408d8c85018a0b1c2c68f0915f62bcc3eb894514760ddc2308e2715ce136c7328af5000a3bd457c8afd004600d403d8ea3002a11540668e791b0e059416188671a8a17d42058613091e094412c8137005a104c25f83ad0ab210bc2cc8f2701de067c07382af1e463c4477e854d1d0239b42fb8e1b1c220ee4165803f04060c7a011c00119f2145c57b8c73036a140c572811b190a0314163858d01ea2bec57987d7147639940028ef515f22bb46ad81030d520b6455981c7022e09442ca8015027200b401185f10706224a011cae7030a2bcc2ca8ea31e121f5c4a28a3b08c2389c26d8cf91cca224c0a686230c82343412c81371cf200f420b84bf1c3a0eb42ac8e31085e16640e18f271cda03bc740819f0a9a167c073401595e61f5c4a28a3b06ee00ac0118014804b2bec2d78af715da1aa4374402395e628ec29f86770a6d0056355852d01fa158c08280f9103a101412e826c80232bd4041806501bd003e00e86bc801b2be430f81a703461a5a000c00115ee2252000c00515f22bdc57a80d700020034578845301e2003c57e83d909d215cc16583b90bd61d7c00a84d9112e224c01283ab01aa0d8424e82fd088210d409384b105de0584008401595ea2be42c38542802305bc011400f8cd62bb2006caf7000225242f580d71d46001457c8af515fa13a43af8e651dea003c240801115f600c407285150a1e361c6ae84d9112e224c686807107fa127403b80b50abe1acc27f82ef002a38a402b86f30af213c405e8c7302de1dc42fc867d1cf23c2449682d319360f1c03a800d0d421b94064840704a203ec1d6842f088a15f4134820d027635c425f85590b323c9c077819f01ce0abc7918f111dfa15347408e6d004e13ea018c01101ae2bdc0028af915ea161c44c4027817e165a008caf7000219ac576400f95e60004210812480032bf40028af901ae0f6457a84e90ebe2b94007805500b22b94007805501ae120457e800515f22bd42748af7002201ec14a800101061a6404080b309b2135c17584c90a3d000602080490d6a1acc2af803b000a2be457a875f15fa035c572800f002201ec1ec84e90736103c2bc850f09e62b9414a805509022bd417581c90b56057417682211436041c1e18429004e000415a80e8804f14cc0188ae5052a095c076802680b32bc41dc8453059603dc2b985cf05f20464012823103fa0dcc1b881fb01061354034806d06d612cc033805d02521aa4116404981ae00ec007848115ca004402a829502ba051c57b875f059a2bec2e18541041214da020caf7113100c61768af515f214cc093805b0062010409582c9021202541d2839f068a112c0a581e9067500ee0028af915ee2bd457e80d715ca003c008807b052a0f64274819b0326194c0fd861b05da0b0421582b500e600ec06b819d0ebe06140028af515f22bf4572801100f6194c16083d909d2066c0c9861b08560dbc0a581a500e6003c0fd82ed056a07f423c829500aa12040f680490abe15e4268822104ae041c06383268093067457281e704ae134411086c4807704ac04180810a3e135a014cf090259004657d8aed0d522bdc1668af7013a14da007caf711322b94014829515fa2bd403d8af715e6251457d87d7000a2be406b83d909d20e6c0088ae500922bcc0028af915ea2bf42748af701ae0f6401485950736145414a807b128a2bec3af800f15ea020c00f8ae5052a110432982c108f21bac28f817b06ea092405b83cb00b1003e01d82c1001e04842db804f024e04cc29b403b95ea01240418af315fa001457c84e915ee16544a28afb0a3e0dd42f880c080232bc41dc8453059615cc1b080d5012612c410184410076058416f829b00210166154810c8093035c57e8029000a2be457a84e907b20e6c57b8ae50b2a0a5403d8afb0092016203cc19f1cda100c073400f825e01e4093814b001d01e657989450fae04bc2f8866d024e135c0b080350da2004202ccaf315fa2be427483d907361f5c3af866f005628ec21680c11436036c21c80570be210242af826903921bfc2bc86730cba11c409585ff0715012657a8af9030a064c220842b0ca60b0423c852900e60dbc03c817b05b6054c0a8402995ee22645728afd000a2be406b83d915ea13a402c802915ee2bb43548af301b62bea014caf10772114c16580f706c20eac06a80930962)) (q (ReplayFast.packedGroup 6 0x534296847300322bdc00585eb00022b9c57a800515f2008c0d784d715f6225c449814d0a5a207471f882d1c22283449680bd0a6a3a8c67c800d1906055c0048f2f000e145c26d8e651dea0b9c0c187071aba14346c380ab0ee217d46868e2905a6118c315809f0b12078c2e585711c3a12ec3148e6d082e16cc22f83ad0ab2153408a8efd01e6040400f4019829207040958b1b04f209ec341804d07320064107816f09ea13cc070401f89ca047a00cc12b009a02ea006c00500022b9c57c8af515ee2bec33c84e9001617ac01181af0a8600940038055052a01ec26b889711260534296882b001a17ac26b8893112e0534296882b08e62be433c84e90e0e187c30282c101d60dbc385858504ce193418181a0801b00e40e084650732161430280ea8017001c0008ae715ea001457c802315ee2b94005845500a200340d7829d15fa00d4013400d801a006433c400d80460004573800b030a001457c84a5000e022c57280510902115414a805515ea2bdc33381c10256058413c827b0c2619940cc835906ba0b0433c84e903f614542ce80970a51002e000800700462b9c57a800515f206bc57b867909d200d4013800b004a2262005c00715ca2bd457b8afb0cf201ec0028af909d200045738023052a11a400580b70a82007c0068af8803f00e4195812b03fa0ccc309400b800a2bd40008023000e2bdc5738af908d219e401a8ae5052a015401d8e65000233e464281570a2e002c2868ae709b62b9408d8af715ea001457c8023035e31cc062858d0356140c07a81c71b0e15c4203825109ae2bec0c3852d105a384418e8e1b08e635740038e791dea13a403d861f0582182c03984d70a5a20b46c38c731d463cbc26d8895003d00ee01c812b03fa184c1348ae506660ca419180b30a6607ec23c402789d22b9414a80830d32020401340398c922b9a00fcd0d010a3c2425d8e6d000703ec1d68e8101fe15642cc8447025a03cc78f819f13be039c001811c80172bdc0008ae715ea001457c8afb0616002c01288988017001c5728af515f62bdc33c807b000a2be4185829500022b9c011800b016e02042a0800d003d002e003800515f200045738afb15ee19e401a8af50616008c0d78ae50016020c01386988017001c5728af515f62bdc0008ae7000a2be401181af1cf2046c6428e65003e33e428b81570a0631cc06282c709ae24b44928ea31e5e2b9c26d8ef5030e1c1c44a852d0b4e361c36187771a1a20b42fa82d30d363c247088511063a351470d8251001500360c3861f001a15bc16085830b71009e059853309ae07ec160851e803f11a4572829500aa0cac0e98649020e04ac196861280170ed409f400795da1aa40318af7112a00040118ae515ce001457c8afd00161154028800700332be457a84e915ce007c01281f303f5001e57e800515f20004573802300162bd40c28af708aa2bec5768ae500aa033c25284e90d5207f400c85f10bde02dc015800715ce2be40c28455002e003c1d98083078a224c29b80d90266052c140821f037e0dbc043842906fe0264057401980022b9457e800515f22b9c011800b15ea2bdc57686a9019e13a426b83bb0032005c00780b1004e150a015cafb15da1aa40008ae715ee04ac23480390a360364449402795ea020c5738455030a2b9402a8061046a0b0402e83a9074219940a181bf08520f1414b810680332b9c0c284a5038211a4053846c8017001457c800119f2145c64281570a061384572811b1ab62bb416c800b15ce2bec26d8e6515ee3bd47978ea318e603140818d65038e006401585ef004e34341e88575080e094401d801b003e17540ad8f091cf2104c1d6842f01e6067c07383db1e4e16642ac84bf0ab6011c70e403b95ca001457b800115f62be457a8ae7004606bc00c802b0bde009c0fe8e6519f2145c64281570a06138408d8c73018a040c6ad8aed05b2002c0e38d6509b6150468683d10aea101c12880b70be23a8c79780550d523bd401d8017001e163c1de83b31c22386c18e8007078a39e444985371e1200c201dcae5000a2bdc0008afb15f22b9c0118019005617bc01381fd1cca33e428b8c8502ae140c270811b18e603140818d5b15da0b6400581c7016e17c47518f2f15661aa409581c1011e184c13e827904f638441ac8f0900762bb435484db1dea2be41e2832d066239e413180b9014900ee30686750a6d00c60a680d90dc20db42b7814b1c5214ec0df8e3103b217a4016c2630279001e05b8aed156605c4087816f011a132c3258006805700640008ae715ea001457c802315fa13a40158af70002001457c801915f60524239852d0cea19dc29b402b805600942a4402b95ee135c751802b0cea19dc29b402b9cca000467c8517190a055c28184e115ca046c63980c50206356c57682d90016071c6b28ae709b634341e88575080e094457a800515f206bc57b892d124a0eec79786a915f63bd429685a70c4620b43208e110cd2386c18e86a31cf2028c3bb84bb05a600a67368028804f2be40a484730a5a19dc13380268033000467c8517190a055c28184e11ab62bb416c800b15ca046c5738af5000a2be401181af18e6031408181c71d462bdc7978afd09d21aa457d8e651dea061c0c1817f0a5a01bc6c380a303f611cc50b8a0d0c5a343470e8025080e156c128802b016e) (ReplayFast.packedGroup 6 0x5758ae315d22bbc0008af710fd000657b800515f2001c0698007092e2bec0008cf90a2e2b9c26d8e6515ea2bdc0028ef515f23cbc33c83df07c23c2400185eb0012005c2828083001606bc68681630a86140c09880f51c223a8c29a84d7112e224c63983bb029a00441f58e790da613ac2968d870a6638a4113881d073217d464185891c7e1dd4288869b0c5218fc5768d5d1c3604b404f80368017001457b8afb00020052004caf7000617ac0028af915ea2bec33c84e9000e125c0008ae7001a06bc2a1800f0016003c57a8af7000617ac57d867900022b9c0028af9000e00340d78543092e058c68684a300123c241ef8f2f09b633e47328ef5030e0b9c30f870709d614b46ae8d870d8601ec1d58771142e17d46418e1108c6144431582510ae2386c18e84171d4614d405e83ad05a610bc04f80f3097601e2005c00b0a52135c44b88930a3e053403f856f00fa02840a4812f00a604ac3858585068e11dc0a586a7067d003e57a8af7000617ac57d800115ce001457c8007001a06bc24b84a300122bb43ba85c5017a135c496848c801b2bcc2d786e10a6d000e0028af9000e2bdc57d867907c20f7c0008ae50a66000c00a869915f62bdc33c800515f20004573800700062b9400a8af5002e0f7c1f08533001e176c2c78e1107660ef46398ea309b633e464281571a1a18ac2f080550b9204d428b850301ea046c7848f2f1cca3bd46ad84e1020635940e383d10aea144470d831d04a20034732800119f2145c64281570a06138407a8ae709b6001c24b8afb15ee2bd40028af90cf22b940018015035e343431585e10206071c1ef83e10a66163c708851104a2356c6b285c9023631cc1e88575063a386c00c8aed0d52000467c8517190a055c28184e11ab62b9400181130b92005c0028af9000e2bdc57d867907be0f84299811b1e123cbc24b8ae709b6399457a8ef5030e060c30f805f0da6361c054858d03f60d54043800f1d46005471486cb0c5a17d400984b70982133c2a880a3077a0ecc0648407069a39e414484bb04a200b200ccaed0d52005c00783bb09ae176c2f785f107660ef4751801d1e123cbc77a83c51cf2224c0188536801b0b9473c82970146044409f400395ea001457c8001000e2bdc33c83df15ce2b94001807b0c3e02841f08533009e00cc0068019003617547848ea31dea399467c8517190a055c28184db1a1a18ac2f082c701ea00bc7088227023631cc06886fd0a22094473c865502b6104c1d6842f1e5e35140ca831d097e15642cc8f2707b608a40cf80e7112900665728655052a11a402283350655003657b8afb000a000400a4003800233e428b8c8502ae140c07a8ae50236001c0028af915ee2bec33c8f0907c23cbc57384db1cca2bd477a8aed1ab6138416c8ea3002a3434639858d018a03441e881030aea071c2038251001a13340fd8e79005e361c0518e11002612ec18e8002801b001457c8af50002001c006800b1cca33e428b8c8502ae140c2708ae502362b9c57b8afb0cf2005463980c5020603d40e38d0d09b6034457682d91ab60f442ba840704a23a8c78483e109d23cbc77a85290bb6006400d8021012217540ad8e7908260eb421780f3033e039c1ed8f270b32156425f831d1c220ee4235803f063e0eac105401995ee2bb46ad800119f2145c64281570a061384572811b15ce2bd40028af9000e31cc06281031cca03d40e38d0d09b6034416c83d10aea101c128800d001600642f8801f0cea14da00fcaf70bde17c4006800115ce001457c8007092e15bc0a4802a800739b40968f1d1e3e10740014019800a2be457a8af715f619e4274800119f2001c5738015035e343426d8c8515ca046c63980d105b20f442ba8ea30d523c247978e651dea135c1dd851f00fe351405083c1025e00bc70e84bb0ab639b400c86230cea134a00cc64107d639e444a812c801b39940008cf90a2e32140ab850309c22b9408d8ae715ea001457c8af715f6001c33c8015035e31cc062810301ea071c24b8d0d09b6034457682d91ab60f442ba840704a216342518ea315663c241f083df1e5e3bd40c381830c3e22542c086d300de14b46c380a303f60eac51c8e29142e004c25d80c908c639b420b85b3075a15642cc844701e6067c07383db1e4e3c7c1ab89b50725002e04d8ae6800f000467c8ae709b62bd457b80051dea2be401181af000e002c2f5800d030a19e42748035019e150c00c853509ae161c012808318e60eec28a81310a3e149c6a280111cf20b041d085330086320c1f98f1d1d460b5c7328d870a2e059c0da83fb1c221a1c2fa851104a2104c1d685c90a0a032c2bf831d097e156408a8e1b0bd602b46868399076a1dd425d8d5d1cda3c240b5845f0b3211742a68f2703c23bf4077848702150066006800115ce06140118af5000a2be4252800709d2150c012868d0255003657b800b0bd6001c0008ae715ea001457c8023035e2bec67c851709b6399477a8f2f001219e427480350a860034282808302623514708816701ea3a8c29a80bd09ae225c4498c73077624b428f814d036a00441608e790d0e361c29985f5044e0e6464185111a1a1dc434d83b504a20b4c70d831d097600a2006c00500022b9c57c8af515ee2bec33c84e9001617ac0118543004a001c29a88971126)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000880400000040001000000000000040044000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000880400000040001000000000000040044000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000880400000040001000000000000040044000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 86, 90, 102, 156, 174, 202, 211, 215, 235, 250] 0x400080000880400000040001000000000000040044000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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
    exact (j3.mp hpred)
