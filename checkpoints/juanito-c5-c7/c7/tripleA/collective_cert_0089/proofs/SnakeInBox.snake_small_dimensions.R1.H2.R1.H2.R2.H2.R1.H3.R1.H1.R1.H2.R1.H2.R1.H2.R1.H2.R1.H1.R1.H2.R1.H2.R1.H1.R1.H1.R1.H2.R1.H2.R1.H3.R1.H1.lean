import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xc1d7c23c)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1388c0)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x161ebc296)) (leaf 0x1fe37c5f87f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xd95ab354)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x134e6227c)) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x104e02262)) (leaf 0x1ae34c63897)) (.fork (leaf 0x15a2344280d) (leaf 0x13a25446885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x122894)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x12a64d276)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x1816fb2a8)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xe25bd24e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xd219424829) (leaf 0x149e8c288)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0x134838)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x16e2644b887) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 5 1 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 50 6 (by decide))⟩,(up h 127 [111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 11 6 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 37 7 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 24 2 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 34 7 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 43 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x120890)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x13a844)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf3de03be)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x1706d929e)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x12681c)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13ee764ea)) (leaf 0x1f23dc6c8b9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10a60d418)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1a62cc49883) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xd4da2342)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xc216424819) (leaf 0x12fe5827a)) (leaf 0x1e23bc688b1))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xfddf425e)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x19224444885) (leaf 0x2b5)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x129822)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1546a128e)) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x114e22442)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1722844c889) (leaf 0xbc571238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 19 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 54 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 40 6 (by decide))⟩,(up h 124 [123, 108, 92] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 10 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 36 4 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 22 2 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 68 [66, 72, 100] (by decide)),(start h 2 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 46 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0xc4d82302)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x11fe38270)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xf15db256)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x168eca29a)) (leaf 0x54028)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xdbdb024a)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x140850)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x108609264)) (leaf 0x1f23646a899)) (.fork (leaf 0x1a625c4a893) (leaf 0x1fe3ec5f8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xd2d9e244)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12ce524a2)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xfb5ef3dc)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x1887092ac)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xe5dc4250)) (leaf 0x3703005c8b61682a04c038)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14fe9828c)) (leaf 0x1fa3ec7a87d))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x1358ba)) (leaf 0x1151dd)) (.fork (leaf 0x1ae2dc4b887) (leaf 0xb9d6c2d6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 31 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 9 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 35 5 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 15 3 (by decide))⟩,(low h 92 [91, 90, 96, 84, 76, 28] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 45 5 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(pinD h 28 1 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x121892)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13b8c6)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x12d8aa)) (leaf 0x1131c7)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x1528f4)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xdfdb836e)) (leaf 0x3643c85d0b416628849032)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1438d6)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10ce12266)) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2744a885) (leaf 0xb3d60234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xd75a7248)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13e84c)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1015fb260)) (leaf 0x1ea35469895)) (.fork (leaf 0x15a23445885) (leaf 0xfa1b42e84d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x12a824)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x15aeae55a)) (leaf 0x1fe3dc778df))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x118e2a26c)) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1b627c4e89b) (leaf 0xbed7623a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(pinD h 20 1 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 57 1 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 13 5 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 11 2 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 23 2 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 48 6 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 29 7 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xc3d8023c)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x11ee36270)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xf05d9256)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x1656c3298)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x12589a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x136e6627e)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x106605262)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13e23c4380f) (leaf 0x1722dc4c897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0xd1d9c244)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12be50278)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xfa5ed25c)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x184f022aa)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xe45c124e)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x14ce9228a)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x110e1a268)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2644b817) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 5 5 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 31 5 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 18 3 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 51 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 38 4 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [67, 79, 7] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(inc h 9 5 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 35 3 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 21 2 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 44 6 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xcad8e240)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x125e44274)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0xf4de23c2)) (leaf 0x3883906a0cc19031461044)) (.fork (.fork (leaf 0x10a181) (leaf 0x151872)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xdedb636a)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x141e7c284)) (leaf 0x1f23a46c8b9))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1338b6)) (leaf 0x1be36c6989b)) (.fork (leaf 0x13a25449885) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xd5da4346)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x130e5a27a)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xffdf825e)) (leaf 0x1b235469895)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x2bd)) (leaf 0x1021fc2083f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xe9dcc252)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x106a0b) (leaf 0x1576a7290)) (leaf 0x1fe3ec7b87f))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x116e2626c)) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x17226444819) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 7 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(prev h 19 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨⟨(bitC h 63 0 4 (by decide)),(pinD h 56 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 13 3 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 41 5 (by decide))⟩,(up h 124 [116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 36 6 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(start h 6 (by decide))⟩,(cycle h [31, 32, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 47 6 (by decide))⟩,(up h 127 [125, 123, 63] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 29 3 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 76 [68, 92, 12] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xc758730c)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x121e3c272)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x12c828)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1fe2043f87b) (leaf 0x16ced229c)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xdcdb224a)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x13b66f280)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x10960b414)) (leaf 0x1f23846c899)) (.fork (leaf 0x1a626c4b893) (leaf 0x1c237c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xd3da0246)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12de544a6)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xfc5f13e0)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x18e23c43883) (leaf 0x18c711620)) (leaf 0x16e25c1b817)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe75c7250)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x1478de)) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x113e2043e)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13225c44819) (leaf 0xbad6e238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 6 5 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 63 [64, 61, 127] (by decide)),(inc h 53 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 39 6 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 10 2 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 35 7 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 67 [65, 71, 99] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [11, 27, 75, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xce595242)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12964b276)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf7de825a)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x12a22442883) (leaf 0x1538f6)) (leaf 0x9a11406805)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xe0dba372)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x144858)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x10de14266)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x115195) (leaf 0xb55632c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xd85a9350)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x133e6027c)) (leaf 0x3e83f07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1035ff260)) (leaf 0x1be35c698c7)) (.fork (leaf 0x15a2744888d) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xecdd23a2)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x15e6b5294)) (leaf 0x1fe3dc5f87f))) (.fork (.fork (.fork (leaf 0xae12423807) (leaf 0x11ae2e26e)) (leaf 0x1c23746c8d1)) (.fork (leaf 0x1762744d88b) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 20 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 66 [65, 68, 74] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 11 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 37 5 (by decide))⟩,(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 17 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 49 6 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 30 4 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xc2d7e23c)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xd216424845) (leaf 0x11e635270)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x12b8a6)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1fa2043e86d) (leaf 0x14c868)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xd9dac356)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13f84e)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x105603404)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x15a2744680d) (leaf 0x19a31446885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xd0d9a244)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x13c848)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xf95eb3d4)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x15587a)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1458da)) (leaf 0x3f43f07d8f21d43685d07a))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x10fe18268)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xb7567236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 62 [64, 54, 126] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 11 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 9 3 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 20 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 125 [126, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xc9d8c240)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x124e42274)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xf45e13c0)) (leaf 0x1ca35462885)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x1736df2a0)) (leaf 0x7c078)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xde5b524c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1c220430859) (leaf 0x142854)) (leaf 0x1f23d4748b9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10ae0e41a)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x13a2644a893) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xd55a3344)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13065927a)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xfedf625e)) (leaf 0x1ba3646a8d3)) (.fork (.fork (leaf 0x3103205409812022443008) (leaf 0x2b9)) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xe8dca252)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x148860)) (leaf 0x1fe3ec7b8df))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x115623444)) (leaf 0x116a2b)) (.fork (leaf 0x1722844c819) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 7 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 19 4 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(inc h 13 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 124 [122, 116, 92] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 10 5 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 36 5 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨⟨(low h 68 [67, 72, 76, 84, 100, 4] (by decide)),(start h 4 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 16 2 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 28 7 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xc6585308)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x139842)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xf1ddc3b6)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x14e8ec)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xdc5b124a)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13a66d280)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x108e0a412)) (leaf 0x1c236464899)) (.fork (leaf 0x1a625449883) (leaf 0x1e23a4688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x123816)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x12d6534a4)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xfbdf03de)) (leaf 0x1e238468891)) (.fork (.fork (leaf 0x12e23c43883) (leaf 0x15787e)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe65c5250)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x150e9a28c)) (leaf 0x1fa3d46e87d))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x11361f43c)) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11c808))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 6 3 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 39 4 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 35 6 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(inc h 45 7 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 28 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xcd593242)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x128e4a276)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xf75e725a)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x12621441803) (leaf 0x17aeee2a4)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xe05b9370)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x145e84286)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x10d613266)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0xb45612c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xd7da834e)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x13365f27c)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1025fd260)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x19a2b44688b) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xec5d1254)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x14a864)) (leaf 0x1fe3dc7787f))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1378be)) (leaf 0x1c237c68861)) (.fork (leaf 0x1762744d893) (leaf 0xbfd7823a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 20 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 13 6 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 42 6 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 11 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 37 4 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 17 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xc458123c)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x11f637270)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xf0dda256)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x14d86a)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xdb5af24a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x137e6827e)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x107607262)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19e23c4380f) (leaf 0x1f23dc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xd259d244)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12c6514a0)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0xfadee3da)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x15687c)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1288a0)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x14685c)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x111e1c268)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x16e25c49817) (leaf 0xb8d6a2d2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 5 6 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 31 6 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 18 4 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 12 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 9 6 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 35 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(prev h 21 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 45 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xcbd90240)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x126e46274)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xf5de4258)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x1776e72a2)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xdf5b736c)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x142e7e284)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x10c611266)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xd65a5348)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x13165b27a)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x130830)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x63e)) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xeadce252)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x157ea8290)) (leaf 0x1fe3ec6f87f))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x117e2826c)) (leaf 0x1c237c6e861)) (.fork (leaf 0x13e2744d893) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 7 7 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(inc h 56 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 41 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 36 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(finish h)⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 47 7 (by decide))⟩,(up h 127 [125, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xc8589310)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x122e3e272)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0xf35df258)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1fe1fc3d83f) (leaf 0x14f8ee)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xdd5b324a)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x13be704de)) (leaf 0x1f23dc748d9))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x109e0c416)) (leaf 0x1f236464899)) (.fork (leaf 0x1a626c49883) (leaf 0x119882))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xd45a1340)) (leaf 0x16e29c51887)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x13d8ca)) (leaf 0x1e23bc748d1))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12f82e)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x13222443885) (leaf 0x18ff182b0)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xe7dc8250)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x108a0f) (leaf 0x153ea028e)) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x114621440)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1422644a819) (leaf 0xbbd70238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(inc h 19 2 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 63 [61, 31, 127] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 39 7 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 10 3 (by decide))⟩,(up h 83 [81, 91, 67] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(up h 68 [67, 66, 76] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 46 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xcf597242)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xa213424811) (leaf 0x129e4c276)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xf85e925a)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x14a25446885) (leaf 0x17e6f52a6)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x12789e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x148e8a288)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10e615266)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x16e2644b893) (leaf 0xb65652c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xd8daa352)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13466127c)) (leaf 0x10f1f5))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x131832)) (leaf 0x1be35c69897)) (.fork (leaf 0x19a27446885) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xeddd4254)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x14b866)) (leaf 0x1fe3bc6f87f))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x11be3026e)) (leaf 0x1c237468861)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 34 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 66 [70, 74, 82] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 43 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 11 5 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 37 6 (by decide))⟩,(bitC h 57 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xc257d23c)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x11de34270)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x12b826)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0x1626bd296)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xd9dac248)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x134e624c2)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x105603262)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15a29446885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xd0599244)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12a64d498)) (leaf 0x1e23a464869))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xf8dea3d2)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x181efc2a8)) (leaf 0xd212414809)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x14585a)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x10f617268)) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1ae2644b887) (leaf 0x11b886))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 5 2 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 31 3 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(inc h 50 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 11 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 37 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 9 2 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 34 7 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 20 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xc958b240)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x13a8c4)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xf45e1258)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x150870)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x12689c)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1c22043085d) (leaf 0x13f6774ec)) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10ae0e264)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xd55a3246)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x12fe584ae)) (leaf 0x1e23a4688b1))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xfe5f525e)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x19226444885) (leaf 0x2b7)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1298a2)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x1546a1540)) (leaf 0x1fe3ec7b8ef))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x11562326a)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x14226444819) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 7 2 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 55 0 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(prev h 40 7 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 10 5 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 36 4 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(start h 3 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 46 7 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0xc5d84306)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11fe3846e)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xf15db3b4)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x1696cb29a)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xdbdb035e)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1408d0)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x108e0a264)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1a626c4a893) (leaf 0x1c2364688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xd2d9e33a)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12d653278)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xfbdf025c)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x188f0a2ac)) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xe5dc4386)) (leaf 0x1161b9)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x15069928c)) (leaf 0x1fa3ec6e87d))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0x11361f26a)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x16e25c43817) (leaf 0xba56d2d8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(prev h 6 2 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 31 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(prev h 18 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 9 7 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 35 6 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(prev h 15 3 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 45 6 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xccd92242)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x128649276)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xf6de625a)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x17a6ed2a4)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xe05b924c)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x145683286)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x10ce12422)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13a25442815) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xd7da8248)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13e8cc)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x101dfc260)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15a2744688b) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x12a8a4)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x15b6af55c)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x13783e)) (leaf 0x1c237c688a1)) (.fork (leaf 0x13a26c4988b) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 8 2 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 20 2 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 57 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 42 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 48 7 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xc3d802fe)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11ee3646a)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xf05d93b0)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x165ec4298)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xdadae24a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13766727e)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x106e06262)) (leaf 0x1f23646b899)) (.fork (leaf 0x15e23c4380f) (leaf 0x1c23745089d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xd1d9c336)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12c651278)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xfadee25c)) (leaf 0x1e2384688cf)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x1857032aa)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x128820)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x14d69328a)) (leaf 0x10f1fb))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x11161b268)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e25c49887) (leaf 0xb85692d0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 5 5 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 31 5 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 18 3 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 51 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 12 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 38 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 9 5 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 35 4 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 44 7 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xcb58f240)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x126645274)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xf55e3258)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x176ee62a2)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xdf5b724c)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x14267d284)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10be10266)) (leaf 0x1f636c6989b)) (.fork (leaf 0x13a2644a885) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xd65a5246)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x130e5a4b2)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1005f925e)) (leaf 0x1ea3746a8d3)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x2bf)) (leaf 0xa213424845)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xea5cd252)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x1576a754c)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x11762726c)) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 7 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(inc h 56 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 41 6 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 26 2 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 10 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 36 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 22 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(start h 7 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 47 6 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xc7d8830e)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12263d272)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x12c8a8)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x1fe2043f83f) (leaf 0x14f86e)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xdcdb2362)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x13be70280)) (leaf 0x1f23dc7a8b9))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x109e0c264)) (leaf 0x1f23846c859)) (.fork (leaf 0x1a62cc4b893) (leaf 0x119802))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xd45a1246)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13d84a)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xfcdf225c)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x158900)) (leaf 0x14226410819)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xe75c738c)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x15369f28e)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11462126a)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1722844c895) (leaf 0xbb56f238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(prev h 6 6 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 54 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(prev h 12 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 39 7 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 36 0 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 46 5 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xced96242)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xc214426849) (leaf 0x12964b494)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xf7de83ce)) (leaf 0x3a06c0d019231862088)) (.fork (.fork (leaf 0x18a25442883) (leaf 0x17def42a6)) (leaf 0x6a0940a805)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x12781e)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x1448d8)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x10de14426)) (leaf 0x1c23746a89d)) (.fork (leaf 0x13225c49887) (leaf 0xb5d642c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xd8daa248)) (leaf 0x15a2ac4582b)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x133e604be)) (leaf 0x10e1f5))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x103e00260)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x15a27446885) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xed5d3254)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x15eeb6294)) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x11b62f26e)) (leaf 0x1c2374688a1)) (.fork (leaf 0x1b62744d88b) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 34 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 20 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨⟨(up h 66 [65, 74, 98] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 69, 21] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 37 5 (by decide))⟩,(bitC h 57 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 49 7 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 30 5 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xc357f2fc)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xd216428849) (leaf 0x11e635468)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xefdd8256)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0x14c8e8)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x12581a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x13f8ce)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x105e04262)) (leaf 0x1c23646b899)) (.fork (leaf 0x12223c4380f) (leaf 0x1422744c895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0xd159b244)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x13c8c8)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x12e82c)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x1558fa)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xe3dc024e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x14c69128a)) (leaf 0x10d1fb))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x110619268)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16e2644b817) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 5 4 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 36 [40, 44, 52] (by decide)),(prev h 31 4 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 18 2 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 67, 7] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 9 4 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 44 5 (by decide))⟩,(bitC h 60 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xca58d240)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xda1342580d) (leaf 0x125643274)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xf4de2258)) (leaf 0x1ca31442845)) (.fork (.fork (leaf 0x3004004087e0f81e038060) (leaf 0x173ee02a0)) (leaf 0x7e07c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xdedb624c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x1428d4)) (leaf 0x1f23d46c8b9))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x133836)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13225449885) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xd5da4246)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1306594b0)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xff5f725e)) (leaf 0x1ea3646a8d3)) (.fork (.fork (leaf 0x110189) (leaf 0x2bb)) (leaf 0xfe1dc1f837)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xe95cb252)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x156ea6290)) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x13683c)) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1b22844c819) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 7 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 33 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [114, 66, 34] (by decide))⟩,⟨⟨(low h 64 [63, 62, 60, 56, 48, 128] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 36 5 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨⟨(bitC h 3 1 1 (by decide)),(start h 5 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 47 5 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xc6d8630a)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x12163b272)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf25dd3b8)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x16c6d129c)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xdc5b1360)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x13ae6e280)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10960b264)) (leaf 0x1c236464859)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1c2374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x123896)) (leaf 0x15a29451825)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12de54278)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xfc5f125c)) (leaf 0x1e238468851)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x18c7112ae)) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xe6dc6250)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x10216d) (leaf 0x14785e)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x113e2026a)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1422644b895) (leaf 0x11c888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 6 4 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 18 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 39 5 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 35 7 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 21 6 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(bitC h 53 0 0 (by decide)),(pinD h 46 0 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xcdd94242)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x128e4a492)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xf75e73cc)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x14621441803) (leaf 0x153876)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xe0dba24c)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x146685286)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x10d613424)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0xb4d622c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xd85a9248)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13365f4bc)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x102dfe260)) (leaf 0x1b235c69897)) (.fork (leaf 0x15a24446885) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xecdd2254)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x102a03) (leaf 0x14a8e4)) (leaf 0x1fe3dc6f87f))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x11a62d26e)) (leaf 0x1c237c50861)) (.fork (leaf 0x13a26c4981b) (leaf 0xc057923a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 34 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 20 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 42 7 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 37 4 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 49 1 (by decide))⟩,(up h 127 [123, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 30 3 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xc4581300)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x11f63746c)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xf0dda3b2)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14d8ea)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0xdb5af35c)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13866927e)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1328b4)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1a22c44888f) (leaf 0x1fe3dc5f8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xd259d338)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x12ce52278)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0xfb5ef25c)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x1568fc)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xe55c3250)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1468dc)) (leaf 0x1141fb))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x13583a)) (leaf 0x3b83f06e8da1a83304e05c)) (.fork (leaf 0x16e27c4b817) (leaf 0xb956b2d4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(prev h 5 6 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 31 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(prev h 18 4 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(prev h 12 3 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 38 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 9 6 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 35 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 15 2 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 45 1 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x121812)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13b846)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x12d82a)) (leaf 0x38c3986b0ce19031c61086)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x152874)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xdfdb824c)) (leaf 0x1762cc51833)) (.fork (.fork (leaf 0xea19431825) (leaf 0x143856)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x10c611420)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1aa2644a885) (leaf 0x11a884))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x124898)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13165b4b4)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1308b0)) (leaf 0x1ea354698c5)) (.fork (leaf 0x13a23445885) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xeb5cf252)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x157ea854e)) (leaf 0x1fe3ec5f87f))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x11862926c)) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x17627c4e89b) (leaf 0xbe57523a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 57 0 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [93, 81, 25] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 36 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 16 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 47 7 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x120810)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12363f272)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xf3de0258)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x16fed829e)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xdd5b3364)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13e6754e8)) (leaf 0x1f23dc748b9))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x10a60d264)) (leaf 0x1f236464859)) (.fork (leaf 0x1a62cc4d893) (leaf 0xb0559232))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xd4da2246)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xb215424819) (leaf 0x12f65727a)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x12f8ae)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x19222443885) (leaf 0x2b3)) (leaf 0x17626c1d81b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xe7dc838e)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x153ea053e)) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x114e2226a)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1722644a819) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(prev h 40 5 (by decide))⟩,(up h 124 [123, 116, 92] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 10 4 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 36 3 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 68 [67, 66, 100] (by decide)),(start h 1 (by decide))⟩,(cycle h [13, 29, 77, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 46 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x122814)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x129e4c496)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xf85e93d0)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x18a2944a885) (leaf 0x154878)) (leaf 0xb21240c809)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xe1dbc24e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x14968b288)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x10e615428)) (leaf 0x1c23746689d)) (.fork (leaf 0x13225c49817) (leaf 0xb6d662ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0xd95ab248)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x1346614c0)) (leaf 0x1141f5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1318b2)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19a2b446885) (leaf 0x19231444885)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xee5d5254)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x14b8e6)) (leaf 0x1fe3bc5f87f))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x11c63126e)) (leaf 0x1c2364688a1)) (.fork (leaf 0x1762744d81b) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 34 6 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 20 5 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 14 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 43 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(inc h 11 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 37 6 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x233446588a10ec2228a679ccdf19c632d45bc88cd1196226444d8887111221ec4328cf1100a205c4138837108e20fc42080c9080e1c3a678c889110e233446587fd0ffe032c204870e99db33a467688c899d322ec65b88bc99db33b46738ceb116e22e445088a319d221244348b73113233be443875d11112dce5b9887e99d3228c450883f0eaa2102675cce719d6213a673cce716f220e2673cce7196a20a2673cce319ce2062676ccdf19d9338e66f8ce3100d337e66f8cb30fe5337e66f8ce519b61f743ef87d50fae1f1c3d987ad0e6e1eba676cced19c6339c6758b79196a227c5b9887f113a22244438807103220a441c884f10d22124425883f108220dc4138817100a1ff43ff80cd08161c3a5b9cceb19be32cc6718ce7196a2de466e8b7319c221343ee88670fe62204403886310322124414883899d733ac5bc883a99d733ac65a882a99d7339c675881a99cf338c673880a99c7338c65987f499c7337c67187e299bf339466f87c899cb1f0465887c299c333844374ced99da2de465a8ceb19ce32cc6718883110a21bc66e886716e6213441d882b1036202c3fa87e119c31f543a087d696e721bc41f87531081337643788550eae215a676cced19ce33ac5bc8cb51966337c435886d10aa215c66e87f51016206c415883b109a213c41f88391052206440387f316e61f243ee80950fa92dce3e08b730f8533766718cdf0fc21f8c3eb87c917ee1f0a676cced16f232d46758ce71966338c66f8cdb10a2214c41f883b1056206c404880b0ffa1fd43f087e30faa1f2c00a87ad0f65339e6598ce70fed32ce3f58cb30fd933b65bc8ced10792de64178cbd106133b665a8ced105932d640f8cb5104133b66758ced103933ae6758ce7101a203c3fe87f70fd62de43f64ced99da33ac4084ced99da33743fd4ced99da33843f44ced99da33943e94ced99da33a43df4ced96d62da43d54ceb99ba339c3fc4cdd99c233743f34ce199ca33843e84ce599d233943de4ce996d22d9c3d44ce799ba338c3f24cdd99c233743e74ce199ca33843dd4ce596ce2d943d34ce399ba337c3e64cdd99c233743dc4ce196ca2d8c3d24cdf99ba336c3db4cdd96c62d843d14cdb96c22d7c3d04cd799ae2cb266ccb2b19af1c845944ccd999a287a66acccd1439334e6668a1a99a3333450c4ccf942e333638c8a14999700243be800a999300243bd800a998f00243bc800a998b00143bb8006998700143ba8006998300143b98006997f00243b1800a997b00143a88006997700043a78002997300043a68002996f00043a58002996b00043a48002996700043a280029963000439e8002995f1c8c38d8732995b1c8438c873099571c6c391872e99531c64390872c994f19340054ca58c96002a651c64900153286323800a993f19140054c9d8c66002a64dc63100153266317800a992f18b40054c958c56002a649c62900153246312800a991f188c0054c8d8c42002a645c61f00153226005861d0011321e005861b0011321600586190011320e0058617001132060058615001131fe0058613001131f62d5800698f716a40034c798b4e001a63bc5a5000d31d62d1800698e716840034c718b02001a637c57f000d31b62be800698d715ec0034c698af2001a633c577000d31962ba800698c715c40034c618ade001a62fc56d000d31762b5800698b715a40034c598ace001a62bc565000d315600385630009314e003856100093146003855f0009313e003855d00093136003855b0009312e0038559000931262a38002988f15140014c458932000a621c4970005310624a8002987f124c0014c3d8922000a61dc48f000530e6229800a986f11440054c35889e002a619c44d001530c6225800a985f11240054c2d888e002a615c445001530a6221800a984f10b40014c258742001a611c39f000d30861ce8006983f0e6c0034c1d8732001a60dc397000d30661ca8006982f0e4c0034c158722001a609c38f00053046001838d0001303e001838b0001303600183890001302e0018387000130261b68002980f0dac0014c0586d2000a601c35b000530061ac800297ff0d5c0014bfd86aa000a5fdc35300052fe61a8800297ef0d3c0014bf5869a000a5f9c2cd00112fc6165800897df0b240044bed858e00225f5c2c500112fa6161800897cf0af40044be5857600225f1c2b900112f8615b800897bf0ad40044bdd856600225edc2af00112f66156800897af0024155800a97ab0024154800a97a709bc0024bd184da00125e7c26b00092f3613480049797099c0024bc984ca00125e3c25900092f1612b8004978709540024bc184a600125dfc25100092ef612780049777092c0024bb9849200125dbc005048e001a5dac005048a001a5d9c0050486001a5d8c0050482001a5d7c005047e001a5d6c23700012eae0a38000975305140004ba7820a00225d2c10300112e8e0808008974303fc0044b9f81fa00225cec0e500012e6e0718000973303840004b9780ba00125cac05b00092e4e02c80049723015c0024b8f80aa00125c6c05300092e2e02880049713013c0024b87800201340014b858002012c0014b83800201240014b818002011c0014b7f807600025bec03900012dee01b800096f300d40004b77806600025bac03100012dce011800096e300840004b6f803e) (q (ReplayFast.packedGroup 6 0x1c52758c6d506193abe3878cf306fe385c032870c9d5b33146554eab965e35b45984ea9834a1c5a74ec0671d393a9e0fe87289d4b04640928cac9d471c4c0b78d2105c205546544ea19d2219aa74fc2611d3b00b40534e9b86821c3274cc1af035606c438a8e978d0e1c2274ac6df0e4d3a4e34b87089d2319043924e8f996633e2746ca210a46288a745ca2f146207d410087289d131c54743c1511a413a163878e5f1952018406d4e838e1e385c06c80751cbd3a061de83c5195539fe02180731c2d39f63428da69cf71c143c7870a9cf31b643934e778946390a73ac5430e3d39ce70b80730e19393e38780610172036a728ce511c9d39c636d87269cdf154c3034e6d8e3e08bc39c82349cd713cc27b871702a21c52734c4a3093e0762733c297053232a2732c715098a1e2425e4e6382ea1c4a730c71300be35ca72fc0b7017632a272ec7250b321a243574e5b8aa219a272cc71703422e540d24e578242045c6564e5586221c9a729c71302a205d2728c1bd09ea1c5a727c4f90e29393639286850d65392e35987249c9303146e18ca898cb182c63286069c8f046c08f87289c8b1c341a5877f0685390e70886689c8315442ab8e3f84561c7a5d1c70d003636f45d18e3d97ce32b271dc66b0f2a19a271cc42b0e1d38de35d86c30e4e0bd438b4e35845a1c7a719c6b10e4938c634487249c5f03743874e2d88761c3a715c7250b3e3862714c6ab0e49389e0c887149c4b068c38b4e238e3e07ac1154e21852a0a1414786070aa21c7a70fc49f0a2538762c685831955386e38784270f02109270cc7250c7e1aaa70bc0d50e1d3856104871c9c271c3c704872b084630242424e118ca2193c6574e0f8c0e18242dd85d7195538360c787149c170fbc1fc872a9c130dcc1bc872a9c0f0e0c2414e05887a10ec0eb4e038e4e0c841778e01862a1dc41894dff864237f60d781d69bf719046fcc1350e2137de24f84829ba71c9c13b8dd29beb167c6f9c2630e3937c60c687149b6f36dc3884d139a261c926f7c70d0e7200643864de59bca2aca6f1cde3160137b66f28ab49bd7379455b4de99bc62c0a6f3c70f0b620ff42124de5955e330c5584de395fa332457f4de18e4e0bcc1894da388ea368a6d6cdad158d377e6d68ac89bbb36b45654ddb8e4a1aac6ecc6751baf05bc3894dd58e1e10842128c63182e32aa6e9c2ed0621374666382b09b9f13ac38b4dcd832a1c526e5c5cd0b961c9c148871e9b93084438e4dc785d2058a6e2c1370e21370e1ff80c70e2d370635586ad0ce232646574dbf861a1c9a6dec20f0e3936ee106871c9b73097c12e8ca89b6f190409b4db59ade1aac64a8639195d36ce18987269b630c3c3934d298e2e1c542538d289b5f16bc2dc8caa9b5b2b0c6628ac49b5706d40ee4da981ee07526d3c6af0e49369639385bd0dad31262da85c51955310e3848707188631243954da388da32ba6cfccc71b3d36863818c790e112f8e5f18cac9b2316146c84d9f8a42189a6cec02d026536462c78d909b370dbc2154d9998da32aa6cbc5d319553656033870e9b270f342614d919956174c6c7c6b70e0d36362378479195d362e1a4870c9b13174c2d8860c9b0f0bbc1894d8580ce05ba6c1c6430aa619926c0c2910b820c326bfc28505021c3c1c1871e9afb009c03680a69af71b743934d798b3616642c980a7005a1c726bbccc9195935d632886350cd535ce0b987129ae31c5409081929adf1abc3924d6d85c61c4a6b5cb5d16d932ee65d8a8e9ad332ec5464d6799762a2a6b2ccbb15112dce5b9896a9ac72dcc4b44d6196e6259a6afcb7312c935765b989629ab72dcc4b04ced99da2402678ccf111d9356667888ea9aaf33c44744d5599e2239a6a9ccf111c933a667488c69aa333a44624d4f99d2230a6a6cce91181352e67488be99d733ac45a4d4999d622ca673cce7112d351e673889499c7338c4304d4599c6217a67fccff1089350e67f884296f32de441a4d4196f220ca65accb5104934fe65a882299bf337c40a4cf999f2200a69eccf9100132ce65987f09a7732cc3f74ce599ca1f1a69ccce50f89336e66d87b49a6f336c3d94d3596be1e7a699c7230d8934c639186789a5f1c6c2974d2d8e3614a2695c723096134a639081609a4f1c640084d2598be16b46554d238c0e182462f8799195534860bb87129a3f00743864d1d83261c5268dc1ab0325346609d87109a2f152432a866c9a2b1c942668d138d0e1ab2688c2190469343e38e81e304760822686c71d0aa2155c38f81e30411342e39385c10dad34262a886649a0f331c16982df0561341633a81729a071ae436c4d018e26019c0b94cbb950a32ec5434b7392ba32e44af4ceb99ce226c6758b7299f70214043871519520f546608caa99cf338c6738cfa99d7339c675886899c733fc671884699cf338c673884a99ff20fc4208cfd80d61c3c1d9806f0e1933ee432887b10fa337442f4ce399c62de441b4ce399c632d44134ce399be338c40b4cdf99f2337c4024cf98ffa1ffc679ccf3070a1c3a679c04507021c32676ccf119da23ba678c8e1197e238a676cced19d6339c46e88cb19ee33c443f886710d221544248093107d33c66748ced19be338c65a8ce716f2237467b88df118e33d4459889919e2201440b8cf3104e20dc4254cf7919a232c3ad886e99eb) (ReplayFast.packedGroup 6 0x24ca766c9371a7f34fc48e4f2f924234fe69f89069d97242c69fcd3f11e9355669f88f89ab3235c6ac4d5791aa355a796cf2d1aa9354e4688d549a7f34fc6a94f2d9a7e234a6a8c8b11aa13aae4578d509a9f22b46a74d4d9156353a792cf251a99352e4538d4c9a7f34fc6a54f25915234fe69f888a99c334fc4474ce399c633826a2cd4519c134fe69f88709d8f21d469fcd3f10b13a3e69f885c99cb33947474d6b96b635aa69cc79b1a713c8e3ce8d3899af335c7914cd999b23b1a66bccd71e49336666c8eaa9e633cc47964ecf9d9e3b2a798cf311e5d3b3e7678ecc9e633cc46f44ecf9d9e378a798caf31e613b3e5788ece9e6f3cdc7994f399e723cd2768ced11da53cde79b8ddc9e733ce46ef4ed19da236b279bcf3715813ce679c8abe9da33b4455e4f379e6e37aa79ccf391bd93b467688de49e6f2a8c79b4f3995423ce2768ca9f1da13cfe79f8f289e833d0479d4f439e863cf27a8cf511e9d3d4e7a98ed49eab26ac7aa4b7396e63caa6b1cd631e9535866b08f4c9abf357c7ad4d5d9aba3d7276bced71292356a6a9c8cf1aa5352e4528d4a99bf337c67f4d3f9a7e350a66fccdf16f134fe69f8d4099bf337c65a4d3f9a7e204c69e87d91a7534e669c8d350f613f8633a8d6d0e4d3f7e5ac8b5b1ad537066e087249ecf3d9c3934f1988b23c62707cd891c1d36d66da87249d5f0e0c7574e73870639ca7eecec50e253bbe0d78eee99d733ac3934fdb9a061c9a686c5531a193f6667e83b69d7733f41da4c3f987e3aea68fc1730e2537be6f78d1e9faf33141384fd599960b3a7e9c1a70e2d3f460d087169f9f13bc38b4cb99972126a65bccb7085d3f3627287169f97139c38b4fc989d21c5a7e3c2310e3d3f16105871c9f87109c3874fc180361c327dfc1390e213ef609987109f7712fc38a4fb98d5a1c927dbc6b30e493ed627687169f6712f438a4fb1898e1c527d7c4c50e293eb626087149f57108c3874fa98dae1c9a7d3ccbd074533ee03d8cfa9f4b14e438e4fa3998e189a7d0c3430e193e7e0b887129f3b1aac3924f9b862a1c9a7ccc4250e1d3e5e210870e9f2b10a43874f9386961c327c8c3470e193e3e06c870e9f1b036c3874f8b845e1c7a7c4ccc104993e1e11a871e9f0b08cc38f4f8381ae1c3a7c0c0170e193dfe29a871c9efb14cc38e4ef399463bca7bdc157094e1c527bcce790dd6183a7bbc6391c653dd62a0871e9ee701b401480a69ee3154c3374f6f8e4a1a0c3564f6d80f2020c6544f6b998215ca7b4c1ab0d721c5a7b3c1ab1a061c5a7b2c6550cae1caa779cc9d1dd9315e2108e3918ae31dc7794f638e4e19d46854f61997205227afccf306fe08aa672cce50fb53b5e76b89709ebb3b5c4b94f5b9dae25d27acc9c113893d5e4e089c69eab27044e14f5393ce27a27a8c9e713d53b5676a89f69e9f3b544fc4ed19da22aa2769ced315a13b3e7678af89d9b3b345844ecb9d962c42755ceab16653b1e7638b3a9d933b245a44f4d9dae25da7a5ced712f13d264e089c89e8f27044e54f45938227327a1c9e713d93d064f389ee9e7f279c4f84f3d9daa27ea79dced513f93ce67688aaa9e6f3b445564f359da62b4a799ced315a93cc67678afa9e5f3b345854f2d9d962c4a795ced712f53ca676a89fe9e4f3b245a54cf199e223fa792ceab16693c8e7638b3c99db33b448b4f2188fa11c46574f1f820e04346564f1d8e4a166426686ae9e370b6416d8cac9e33146c3134f1786620cb43954f15805a00bc2994f0f8e2202647874f139cbe068a788c711015e3c3e0bf813a9e1b35b43554f0b8e1e09ec05d80da9e131c4c0b78d6d0d553c1e24f86649e0b1c4c03a8d729e072df43944f018946199277fc6871c653bae241848718563baa739c70f19e60dfc7394efd82161c3277dc5c90dc13be677b84831856121a77bccf306f63b843864ef580e232a268dcd1b0e293bce6118caa9de306ac0ec4eef835606c438a86870e0d3bb66178cae9dd7328c6574ee99836373a773c37b09053b962a8871f00863b82771c06119513b862a88e411dbf078c38f4edd87ea0ff46554edb89f61c5276cc3450e1935260db85070e2933ae2de8e789a6f1c7c13c8e6d19b7084c10d872899ef0dc4243848308b23632674c46d091532ce21d843d03a9393e3878e4f01b633e605f8ca899eb09840534ce199c221da676cced19e333c467a8ce319fe2de465a8cdf19f232cc67287db0faa33a446c88cb1a8a026442a4cf599ea339c67488d919ee21da67acce911b6354446c8cf5115d33866708cdd1a8a21e2670cce119ca1f6c6598cf919be32d45bc8cff19ba216a672cce519b634d43ce879b1a6e1eb439a87ae99d333a46758d471112221c6a488a10eba228a76bc96f094625b276aced50e2e27d40d889f29dab27d428089f29da32a946608aa69da73b4c38f8ed10e4e16f45674ed19da21c3c5668295159d3b4e768870f159e0a4c5664ed1959e372c5664ecf95ea331c57b4ecd960e3a445824ecb961a332c5874ec9968e38dc5a24eab8e4a2cbc5988eab0cea1c9a763cb371c622ce2762c15102e53b0e14282871cf131be3568c6f0a6d3b060b787129d7f394c38b4ebd874e32aa75dcc0717fe1caa758cd6d1d613ae631f866c9d6f11943954eb5944214645114e85804e04ca5dacbb7176a2ec47424eb38986))) (q (ReplayFast.packedGroup 6 0xfd484f8edca15f427c65550ad920a3a9448150ab9476293c5358f5b15323f9c67f8ae916f22a5c7a68a6514ce297452d8a4b043a28d46548a31040628ba6cccc7b1b3142a6016901f1f79429e4868d53120a352c25d885719c9429622f8caea147145c7ba50a184c23a7284fcd970d0a1c1a84ec7250b123932846d08d0e4d426e2c2858f1db942662c29060a12f055c0a88fcaa12b055c0a88dcea1273d9427e870899b7020403e8cdb1ed93c6e58e8f1b16353e2652e8a5b043a08946dc8f89195142463878cab1dba0ea471c4e2b815a421c715871ca11f12ac6c9508d9ed239c2845c1af0e2d42262c98e6ea10f02b439f80aea10b1b94306508386fa3e52840cedd0e2e32ac0a883f71c4941fe20083f7195541ce1f69072a0fb35744c34c1f9f76307c7d7507b83b61da40ea507999ae3c9a695c7170e260574695506b8e3e29cc83a906aa0ef0fc41fd872aa0eb28840f28a22a0e70fcc3954c1598363052838cc7b1955305660a8eb2a0df1c543478c6d1f7541b660e8eb2a0d7289c7ad8a3b1532293c7f38a6519fe41a67a68ae9152e2de2833c70f1cbe3e326e8c1e11ba141960ef8f88a093365c82450638e1e0dec1d58f96a0c3365c3064bbd9b7a2ef470a4d0f8056343a82fc9311e4224ba82ec3751b1a121282dc3a7075e365a5c4c7130e2a0bcc0a88e531a420b7c1708e571b9a34745c48bc71951416604f8dd6a0af1f5401787d6a09b297452d904d0a7a1caa82ac9050246240a753c1f31d4d2eee38e8fc51c2a07dc5dd4d978bae365a829c08b011232a2828c09f1a41406e2458ce92035413e44480bd110d413652e853f14b5412e51881ff145d412630687970c11411e1978f64985b30b46158fb4a08b115422c8e10a08730b46148fae9b3330746cc50418c7e3452618cc311f7540fe72b8df0a07b1c3476c87851f2540ee3438eb2a0733a043478eb297c711d42434ba197422f8a81bc5171ef940d60a98d20a0671c4c38780611f1a2e5468f503182a6398a75ec3af1d7940be708866c9d27197c749501995ae406456c502d86fe120a815ce29192a369a814ccaf204b384481250278e4a167470c50258d061c22811cc35091540662f19018a0432f1c6e6501f85820afc656501d963a196458d4cb998660cc461b832d1e2e3d9465c501b88ea32ba80cc5e11955405e1dd8caaa02728fc51d8fe32025405631a86831c65404e5298a4f14d229947ad8f4d15322a5c7f38b7915d233fa808c2f1201f13cc38b4bbb977632a2806c02b0e19402e2cd8724a013292453150079492297a667ca25146533465128a369bdb37b46684d3f9a7e333a7abcded199d3b4e7698f56a00b264c7ab4f559da63d52801c9931ea937a66f489829daf3b5c4c14f2d923e24d2797cf2f1275355648f893a9e6b23dc4844d5391ee243a792cf251aa5352e6a58d529a7f34fc6eecddd1da73b4c79a8de99bd23b367668f2f9e5e3b2e7658d551e4a3cb278cc63b1e313c966708f2499bf1b5c3934ce599ca337a6a0cce51a81338e6728ce29fd333947f44d3f99ca34fa6eecce51bb93b4e6728ed29e6b339479a4de999ca37a2766cce51d993cbe6728f2e9d9733947654d5599ca3552796cce51e593c966728f249d1f33947474ec799ca3b1a670cce519c13fae6728fea9a8b33946a250018bca17427ffc5e507713ff632d85309ff7196c2954ff98d9a1b2a7fbc6cd0cf93fd636684b49fe70a7c0484ff185ba004a7f7c6c90d8d3fb636484b299cf0bdc0474ce399c6339a7f4cce311213fae6718fea9a8b35147f44d419a8a3502747ce8f11193b1e763888c99bf337c4464feb9d1e224a7f4cec71125350666f889299c3337c6704f279e4e2d4a66bcb2119ad3cc67988b1899ff33fc58c4f379e6e35026adcd5b1a813f9e79b8ae09fcb356c5704cbb94de32ea7aeca6f1eb93f8e5368f5c9a6b290c52b4d3b9482295a79fca4314b133366668a2c9e573cac5164f459e8a3cfa79dcf451e7537ae6f58f3a9d5726344d14d51931a26925b9c94516e533b6676892c9a8f351c6a84ce799ce3aaa747ce8f10e5337e66f88729d8f337c7634d3d96aa2d5a69cc7ad1a7132d63d78d389e471eb47914d438f5e3c8a767cecf162d3ce679c8d429a833ce45714b799e722b72768ced115b5350e7688ade99bf337c42d4ce399be338a747ccdf1d1d3c9e5a18f269d932d047644cd7964e335a66ccb2519b13cc65778f3099ff2bb47984f37953a3cda6adca9b1e6d32ee5418cba9ebb2a0465d4d6994fe35a27adca7d1ad1359e53d8d669e9b29e46b34d6594ee35927a5ca751ac933365098ccc9e5728446664cd5941e335276aca0d19a9334e5058cd29e9f28246694cd1940e334279eca0519a1333e5018cce9e7f279479f4f3b93c63cfa7a0c9e11e813ca64ef8f409e8727747a14de593b63d0a7a8c9d91ea13d4e4eb8f509a7f34fc7a94ded93a63d4a69fcd3f13a93d164df8f449bd726f47a24f4793763d1a6d6c9b91e8d3d264db8f489bbf26d47a44f5793663d5a7acc9b11ead37766ee8f589eab26b47ac4d3f9a7e3d526eec9af1a7f34fc4c84ed3932a34fe69f89809e6b34fc4c24b7392b62dca6b1c9591ac53cce4ab8d629ac325546b04de392a635826afc9511abd35764a78d5e9bd337a46ae4ed79296357269fcd3f1dad37a64a68d3f9a7e) (q (ReplayFast.packedGroup 6 0x1212892cf23066a34e2891c7130216375a890c71f06fe428a88fca210a3a288a88eccaf1c2218dc3364dbb8a363e8a7e2cfc50ed636ea88dca5d14b6088c10b8728a2332a4c2ab8a90a22f1c1464c8706a22b3844348870aa22728c40fd8a2ea22333cc2e18fa6a21f3dcc38e4d039a061c9a67dc3cd19f5443679183371a71442e72f906ca213435c2418fa7883e385a68bcd771e412f765ee8bef1959422e70b875d01bd41b671787471f1943de7d983cd1b2d43fe1e68caaa1f7265c87d4c279952056c6b94ee782f602ba883c279051632a286ccf69036e4252812c7130e4e40942e187250e22436488380f901da03dc38790cf1cf23764085870d06f6386c7cb8c7d182e42625dcc45d1f65441e392872721b219c43889107204a170c0ed814f17721c3c73c90fd1bb21ad46ba806d195e1c3422a8ee69773019c6ec8d05021e042c097870d014e02bc5dc8bbf172232a413c902d0e3d436639390250b863ea27b3ca5d0442296a5e4c855079a215a87dcf591ea544162009104a20f1c4c88381af0e2e1da439390250b861c9487d87111cf22f247b390d903aa03e48678dd9192f043c085870d06f643bc70d50d9829e43f46ec8cfd00da1c341bd90d89ef313742434f6781da019c0ea8dd9029e43f25e4c70f01da019c0ea8dd9029e043c09790d7014e02bc7178bb9177e2e345e48ca8a1f71c9c2e18fa8a20f1c4c6a48727204a170c3928711220e43ec7b387150d0e3de464b8cfd00da1c34867837b1cf23eac35a8c27054643fc6594c27984e1c3439287270ce2352421c90f720d9325e7bc87270b861c947ed8717035a3d9c38a86870ce619c47f08d491bae3414087810b02b61c341bd8e7921fa1adc35a814f192e422c07b8e9f1b520a8438e80a7015a00bc68b871f04e609f46548cc3216e32ac7d58c211c89422e1bd87271a921c9484580f91f4e32ca7bcc7270b861c947ed8717035a3d9c7f08d4901da019c6eb90fd029e3e9c0ea50fb8e4e40942e18fa8a20f1c448128725220e1c9c38780671bb2042c386810f1a0a19cc0768d490b8635e487d8f690d721c5438b8687033238bc679874709061c7c0a7855103aa3dd4151851721e23de438e8d970cda421c352908ea1f71c9c2e18e78a20f1c9c81285c31f51428e38f854d214543560aa8e60a11f423c38a5025a04a1c4a874cc2f1f65409638890250e4e1c9487480f901da03dc86a85c1220d43a6392871121d2409439381db094635d487e8d0b0ce23764036870d06f6120c22a8caf0d6a170473c51079cf2433c6ec86b702161c341bd8e1b1f2e305c84cd0b707624262812d0e90e221c3c07681db0e261c3c07680671c2e3e342518725204a1c5c5da80bb21be441c38e50258e4e438c86b810f1bb1441e2a99106a1b3436424350e98e4e1c9438890e9204a43ec0d787170b823f6a883c63f1e01441672483f72207330c655510199923c7a87dcd490e4e1c9438890e9204a1c4c2e08e791ece1ad435b87150d0e43fc87d80f901da03dc8678dd902161c341bd908b9c363754629908aa1ff17043898671094643f46ec806700da433c386837b21ee120a87ec10f0216433424150fb8e4e1c9438890e9204a17047ed8717035a3d9c38a86871cf21ad46a487130ce207547d38cfd00ce01b4867870d086210e41bd8fab21ee41b42fb87031c22195432b8f171f2612147098ef3186a43e65fb8fb2a0db41b439250f7a08a11543818caf0be643d631a866ca0db1c9c6a485c11ece1c54343906d0e1a0dec3398483090a12748788c090bb6365c6cc872b18463084879cfb317f23e4a7d3c7250e2a1a1c39385c11fb61c5c73c86b70d6a1c4c3388dd91a0a325c087810b02b60574386837b090612147d382a51d3e02b438e85530cda38447798c371f6639141ea90b69f4f128424e837b0e4a35e438a86870e4e170473c86b70e2619cc338832706523fcc87885db0bae17746cb86eb0cda154c2f9871d216e375438a90871d3a2efc1e68fa7011a32c483950f18e0619843074fa78e2a0f347d98fa71de630fc2a5866ca04b1c4c338870f01da019c6ec8d051f1a385c087819919e61c5c2418485094611b46d181d50ed2352435c9024a1df1374242508b8b8219cc6a490610d32426c8458d90992f1a9438986711bb23414087810b02ba1c347d7837b192e3bb424250ed97ee0d92836c6a720d943ae21c872a98670d7c39550e98e221c4c68590e89e33331c78c4d178e1a345c38a854f0a2e19b43328f910cae38442508c3918663c5c1e78fb2a1d3435438780671f1a434c38a87251af21c3c392868721c6392c38b863f176a02ec86f871ca1cf38a43c68fb6a0db3644611906c9d0b042c74250e5805a36e405350e38e4e1ae46bd50e195ae177c56c50df9b723a7286ec1511d51436e5f48f84a1b313747d550d799e6120a86ac0ed1a161c3a869c7271ed235ea868c0871951433e3878cfd00da3e5c866c37b0e19432e6d190b5195d43266d184a51f69431e6cb8706a18b392471250858d424212861c6850d063b746d18fc8a1831a0c7db50bf87aa3ab465450a588ce4292853cfe91a9a355c47d90a6a17b00940548b711a3142ee52e821d14b542e612f9064a16f0ea41d88caaa16b1c5c76e8cab095a3f3a859c3331c8942c66e78fc9186a40a273ac6b5195d32866508e74a13f) (ReplayFast.packedGroup 6 0x2ba8eac71502a2475281fd03f0e2948165229145199d480e38a8e811f5948066798482a35346a473151ff952e3cda8d7c7270b6639e2618c7150d0e30c481d4ee9982e3ba288bd1170e0e368c34291aea3fb02e467c51fb9ad23cdc54b91f99e9a359c8988a60a05b042c087902d0e1947de0f38cac985330a4617848a9aef04fc6bb51f58d0a162c6d3503ba0761c528d7cfc922d646ba8f9c7170d723ed28f8ce47037605440cb4e7f9cfe1c3a8f7c70d0216010c01581e300e63e028f6c727195e1ad46bd4d0f9a1e1c728f5cb8d195142f685e8710a3d332446148caea3cf3df45fd8fa4a3cb1c9c2e08e78a3b71c3c21d91daa3c73db46dc80a8a3c333cc021848308b21c32711c70f1c2e38bc1468e5e9a6f0204041807900fa1c7c8838d370086388c7b6519f8e1e03b48cf51df8b8218328eec5c10e1d476e2e08f96a30f3fa46a08dc3230d392644488872156392438b4d77a0be46ec6bb51799ea63d444e89003238645e26e1c8891b86221a767c92f20be46ec5cf8d7699b333645738ecf163d46d642a807b10ad355e6ab91b4a3b342dc7d551d781da03e47cc50c9a1921c5a8eacf6d1c4d474e0f7870ca38724c423b892e9e6f2a6479b8b7923854746387843720c5473e1d68caaa39b056c69050c9a19232ba8e5c5850b1e32aa696c71d0e3e079469651c9a29e1c328e3c71302163faa83ac1531a39450638790b72281450e8a190750e1947160318ca8a3872ba467f51c1920a429448151bf8d72431a8dec5c10876181a8ddc931125e46e623b81430e2d439e87387249f631c547d8878f1f593bb66538eeca0a70efc82951b7835607726accd7f1ce5414e1e48ead20a52dce891870ca3633e5c8d88e38a14f31247cc512b9bce1c3c85b90910b763e5a632cf9922a23192798ce911c51465e8cb8b151e61415e82b912aa273465c58a9138a0272c548cb90129fcf465c58a8fe6a2332c548cb9118a0d72c548cb906aa32b465482b90a69e73465c79c4ddda32a415c6ee4ecda0ae46547664ecba32a415c7654ced99da2dca672d05719c9350682b8d409d1f415c7474ec7a0ae3b1a670d05719c1351682b8d449e5f415c8ca8f2e9aa746546a94f25a0ae3c92671cce31ab13fa682b8fe89ab7465c6ad4ed3a32a415c7694f37a32e3cda79ad1951e6933fe58a8cfe9d9f2c547674fe5a32e3f925bcd19716f13b468cb8ed09eab465482b8f549a7f415c8ca8d3e9bd3415c8ca8de8a36b465447d51b3a32a23f2678ccf112293fae7f58712a36330748d7cc77195546b62678f7b02a239ac38a86871d023aca8d5cfe10e4941c667e8dd698cb181c632860b0b1e41c28d4c45b02261c328d3c02f0e214696251848a9adb35b43688e371b65468e6cb8cab0d821c1a6c9cd930e2946863878edd1f85467e0338f8ca33b1c942c584cd0d1e35ba725c7250c6a1a2c725519b88e611a4395519980860a3c70b516399e60dfc8b18e169a8f3db405550078d0e1c0a890d1210e1935967a58d652262401a677c5b70d7a39e27bdc15d1ef61c5a676ccf1123633b2671d05719c6228c4508cef1a8d44c6538913114e5465e55c900b157533c66789195a32a1c3438888f3022623c28cac8f308b623c282bd0570e21351e7f48d46a23f241422f8902a0eb41d488f871ca327115c6904dd185be374285ac5b10b7642d28c8c5e90e05432e86587169f4f33cc7d3518f8d0e35ba7dfcfbf0e8634628c6c0bf080632a46618daea3171bc43044f1d8d0e3c728bfc15522fd3cc679c8f3115d643847685189805a0984058518790aa414c42b51859c6e3e6a8c1cc93195d460651081e914453c4e789871696eb385c5ba8f8ca2ff01e4713517d827e1c5a5f8cbf11cd945ee05380af177e2e446544ffb9ff619fc6984dd1821a0b046e851799e5a3b5a7f5c0731bad35166a28cdd1fd545de386917583c63e0271ace350ed63e2a8b9cf9118323a6a7afc1e51ebd45c67db86f10cd945be3288708a2db22242018886a2d73f246118fb4984b30846128dce9edf1c9431a8f6ea2d31c5c6d18fb4a2cf1b946d35035820e40d28b2c1571ae5458e147871ea2c31774395515f9a3e066c6d8515da08a120a8adc1e50e394566748863f0e3a421c01681851bf1325e64b870ea2af30846c551559d4e3f128a9c60b0f2618328a8cf97182e3e628a7c70f06f6386c7cb8c7b216d41a62908fa2a27328fc5298f5d21c22b9451d9139149e297452d8a6b04423d6c6568a99209641a28a6c3d11f65452e30586eb0cd945266cb860e9fcf28fc5298a691eb63d7454c8fe7202633fc5138ae91e7a2de47a98a971eb23d344cb8a65130e293c6ae8a39127228c4517852d20bd44e65729138997332e42818f16a28f07947d1514594621db45175143944207bc51151419dba3eaa89fc1b503ad44f60d581d6a0d328d47f38a4b19fe299c834512b9fd222244438401225544de3af81a8a15722241ff8886a0fb3d4c49c8f5920fa265a89dcad715b20a7414d8ca8a233438488c8ae5147e294c7ae913b2156297489b8a5aa2772b9488c9139a1c2404a89bc221195944d642a808510ad44ce1e58fb2a25721bc6a0912b10a944c652e876f14b544be2ee84310c1543ae32b8655086243aa896cd970c1544ae4378d411fd2215c4438dc319f544a66578e110d261c22893ce45186e)))) (q (q (ReplayFast.packedGroup 6 0x4a2c1538e6723d62e4483690fd1a41497638e80f71f5246ac92e90651b0a4a2c87e8e94a4bb46ac38e80f71d3e418c943870c9d2b03dc387828320da0a9c8f591890e214a561688caca53748846eb529fa53e4a6c38a92890bfa03dc94a81d70e4e3da473c5295a53e1c9c94d87150bfa4a5438b86b91cf14a56393872525124a6430086050bfa03dc0d581511a0a4a546d38e950dce497294fd29b0e2a1c94944929901ee4a7c89e81ab253a4a5438a81510e4a18042a985570aa21c7438f8261245a0a04153927b1c4e02c4718928d1f7149ee7b691eb24f54a5626787111d3e4a5294fd29b0e2a1c9494492990bea03dc38b929f253a36a40eb8d49192a3b046ac85510e3d35663008fb7251236a425187251a124a2407b81d71b524a6414086830946154c2ab871d04c248b41538d591eda05ec5e58d212442435c80d91471f0935668c487109d83128c8d5869b1d821c1c91086d1246a356438f4c95a51203dc38b929d03ae35246d484a3253e4a6c38a8725253218047dc8e290d06154438f82811ada459407b87172522373c8b48cf30cee427c70b529da53e1c9494492990c0203dc94e8e29192a154438f4c9589e617d430282811ada1c143308512a53b133c3888e9f0aa61c7294fc7250bea4a7c279929d0d3e1974381529d8c0a198c289529f9d224a6c38a872525124a642fa860101ee36a40eb84a30c72352494f929d192a1a7c2a985510cba1c7438f87110e0a09848c48d0f0d7e05ec3868db51b46464c8b18488a53b1974381529f8bea1a5c32e8702a5371c9494485f50c0a03dc343929b253e4a7438b84fb0cba1c0a94ec725227a06ac26584f724b94a6e94c860101ee4a6c2a9871ca53f4a7c2a9871ca53f1c943439289253217d407b87111d3e462478e84cd078e322c94f929d0e2e13ec383870318621afc8c1529da35617d494e86d1246a154438f529d8d0e3bbc94e8706a53f1a1c3938d051ef63acc6a4929d89ee075a944d2990c0217f407b832505461c9c39285530e3a340c38b92891f52376468281510e2a4a6c33190fd0e214a6e68a8e9f0e214a2638b87270e1e385c8cf8bb501763ea42a9871d0e4a3764682922102a21c54944866324014a6630285fd219d4a5e73d8714a0df41bc60f8caaa52b154c38e525b8e4a132c92d4e3f8e2a3db481f50dba1b638fa832c25f05164192949d2910f06406a948c487090632446d150a181de4282947c0ed1af14a3631f871d005a1c42945c4a3093e0752944c725251235e438852899a2a4394388522d85c248b26caccf306f6365470b52878e2601b48915285946a3d345288a64a50713cc70f4df38b2e37ca940c27b1f1949fe444888724fb02fc8f8507d8e2e273c8e1907ca4971c3c2df924aa4f70bcc7125279a2e2183a93bc6e30cd549d635f8fc8a4e733cc1bd900da01a45da912ce3724493e068e98f80a4e345c4304526fa4be1c72936c0f924d7154430352698356076a65bc6f30de232dc7b252678b261c72932c1ab0d0e1c52931cd19094634226e6c7151b9a1d9c7065261971a38927b9c2611ee53b7e679916307061c3476f8f80a3d72f345e091eaa4bf1c4472b8fbea4bb144c25181dca4b71c943438da6a4b306f42838714a4af009c05352519b960a14928525599e64784929cda3090d494636b8726a493492475250ff9b5e1a142eb870a98e3021463890ff0e29493e8528dc4a49b37140bf80aea243009c0169120a4970e0c7cb5121a2421c7283cce110c72199280ec02d015534f669e901d20f13cc638981511fba3b8e7828ee29c6b1c7c5f58bf31c69372e6e58f310e1d492666590a4a48f47bc38f4c45988a1caa922cdcb248735fc1428f969fa73aa45e98fd2a483291c8a28a44a47f38dc73c4c0198021c5a649c665192619a291ec49f240148ee72b8dcca4731c9c2d786b71cf148de2fd8e78a217480470b51078e1e3a0c883828b00c2442a6dfc727050236fa91ac7271ada1dc48c2523381f2142c6a481d698031ae42798dce9c9f419c7278c010e2d471603b91c49ab33564241523185de3a5a807c2f3201d48be64f8706a1bf019c8438b9121bd48b612f8071051241927e5c7171b463b747e787911f95458e1bd91629beb164c6fa871d005a02a2915cda3090948a67b286850e05489e7b2872b0bb61c0a89fc321227d48961779168a36718fc33251f1815e2efc8f54fe79d6a3f9a88bd1170e2d44267989108970b2e148f84cf199e224aa671cce3236533ee42a8857226a33ec38a52238baa1764395522188b61c3408a87129e63170c14a8726a1330ea484c4c6f8b1231ba5c4c2f11711463605c918ca2c7458c38750a9a1521c4262bcc570e1d36166c28712a3eb47d43925165a3564592677ccef0e4d40d681a8712a333466438750cf80ce433a7f0cfe11e6137461698dd09f7f3efc38850d78946435a836d06d0e1d4436886870ca43f1c5c0d782ef1d5133d607b8cf4a07b32d40078d4298031ae46e74bfb97f6300481e5205949629349028a469d6b450c75a871ea43b10ec2df8606a4371c44016921982420afc6e2520b8216482a90bd1ab05fa38dc6bd52159d22439a909c70f086e3e5a908ce0d241f38c47db520da12a3482905cd21004e3c42904c4c90a253c7678e87249d0b3a14388520792fa3dec4bf510ba2161c3a5dfc0a7177e) (q (ReplayFast.packedGroup 6 0x39748ea530799fa1c9424f87110e2635e4983870d004e4a1c0859199177e46ac18082e11a421c7c7398cf90e2e49745f18db509961c54954924ca60f33f4392849f0e2235e48b193070e2e37dc38f906d171a1c742a9863f26123c5419f8482a6131c443928d7926121c548b1849f1be234846c1924c9be3127c9108482971b1c9467e87110e2635e48b18df70e3e0a3c01690871d3a2e346e88cc517a237c438a930b1b0a348492682ff040a081c7c3530b893e48842414df1893e1c9426584f10642074468986391bf6496c8ae86872492062c631906f200d37de24f8df717c6404c31a8d08a60f1c4c8b187251af23c2c983871f20da2e3438e863f26121c540a88fdd1a4246ac1708fb723e23db4718812d1be14c26392863f0996344a983c7131af237dc2a89221206e361469082e122f540de01691a7251a40dc38e5305a51a439a981cd4b25493aae7558f34a6034bb47ab52ff90aa215c04390bea5fb1a1c3834e2f9c5e385c13d8b8c9c33386439252fba40206ac97cc4a303b548066e592011c2d4bde843807921c94b766aa8d5d258e265c7ac8f4322f23d3c96e52f594d63562706c13f195937c66f887651c194bce6cb91529a6f009c69b80aea5e3009404080aea2170a3c885511b8b7a1b825c6d087171a4392738cdaf1ce232aa66cd0bb19b2446a691cd230c1142fe42a8857179246d485f52eb9a964baa977d2eb25ad4bb676b9002a5d73d5c79a907d20054ba66a68d4f114642ac6724f4d9e9a4ada973cd4b1e6934360158d0ca5cb03e422081d49e0f18fc2a98f069ce31adc738511588da44546d152e3a002173a970cf43259d414e42a905310ad4b7e86b8e16a093166482452dda5763cf451c92c5149e28d453592dc974b3f445d28e24a5bb292c6ac52dba58a28ec96b52d9a58e251c6ae52c9a59249ea65ac70d1a8632d4006800f0e514b5e6688a511d6a47ee53591faa0731c5481c8caaa5ab24349628923240e3cf28fdccbb23f5440e44391fd23fe440a7a5cf4b25854b4e39386b7235d3f9e6f292cf1fcd4b466f292cf9e9e4aea87dd2c51aba3cf496390faa3fb22248fe8886a54b246c38889391aba4b1c4cb8f49253a37947a98f4f1e7a4aec96292a4a59b1c9c2de8fa8a597357496352c99d8e352a902cde51ea63d3c79e92bb24093aae6728d4a9aef24c46bb892ea2733d4c6abcf3d258948169628f36a07b4acc49392c11e664af44cf8dad1a8235348c0890d124624fc6f192bf1336377c7a08ed5257224e46ae92c7132e3d647a18f4f257628fc5298ced1e8a3cac69a870d19ca352c79a91791e7a4b1451d8a4f14d632ec8fd8a4b146a3344745903d1a7d41f67968ed6a2df45a4348916ea40f481c83e4eb59d6a48128c0d1811aad45e69039178a313462489c4fe7a40e46247f3506ba31241aa8cad1812329377690391811bb93b368c08ecc9d9746047654f2fa3023cba792d1811e49352e8c08d4a999b3ad46664ccf9d6a333a6add1891ab5334675a8cd09da7481c8c08ed29fcb46247f24f55a302481c7aa4d3fa40e460469f4f2b9d6a3caa6f4d181240e37a276bd2071dad33b667692071d5535469038ced1aa14b1e9038986a58b3ad451352c3a3122a52678ccf11281338e6718912a58333c44a152bfa40e262295ed20713154aee75a8a28a5733ad451552b7a3122a5a95ad18915314ace6718910a5632c8c69e4c95949e28d45358c94a55f03e422081d6a55b04240888caca3ff222482791fea55718dc38e52a99d223422953c7251b2e166430752a5947e3cfc79b528589f61a543834ef580be3bd2809c45908aa32ba79bd189147e28ec52a8a691eb632ec79b9013152e490494252a39cae4082950c15123071c4c0338d20a3274a346fd4ee39dc635ca687c1511a012f2e2c98fb6a043408468e4e198b2638626accae521c247ea760c8550eb2215a64aca4b23f746248fd4d658876144a804d0091ac947ee53391fa99f31c3c03990669acf1c5c05b8e24a20f33cc1bf91070e3d49ee6718ced19e2481c75a918912823ccc4c5899f1aa23cec795891b1226249c49e8de31312266c7a38f291daa28ac69a8d53124624e46ae8987132e3d246f28f4f145228fc5298711253a3d4c79e8a271476293c5358cbb24f628d48988a4b1acd4a76903929c972733846728d391112221c7248b9319f21c3a93dcce319e233b48c48eb5240e3aac4a08f331316267c79d8f2b1a76246c4898927127a378c4c4899b1e8e3ca476a8a2b147a294c7ae87111aa6248c49c8d5d130e265c7a48de51e9e28a451c8a4f14d63d6c79b8a971e9a299c5258a35144e3cf47a9929d9eb240144d38ed720aa3cd47964fc59f8a1c72746c66b228749747084ced99e2251c6764cf199c6246c6785207a40e1c4a75aceb50e3a450c746871e9eef1c943388f769d2b1c341b1851b1d35348e2eb8d2299c7338c8c0c8cd01f2232a746ce8d23021c3266cc0b319513b466618edc9d932d448708ec91da23362832cc6b195546163689184a3ff101438b5145947e294c52a8a45228a28e28e9c51d23a5359e5328a611ad2359c8ff51eb86f6399e22c8482a4bb120c6158486a3132a4c2ab8a90a53f4a2438952999a923da43835289a51209842a9871ca5134a242ab85510e3e154c94c929f0c0a17f4388871d01ee462492e8281245a) (ReplayFast.packedGroup 6 0x265c7a48de51e9e4aec51f8f3f11460c846b5832521c22b945918b3f19fa305c60c916d1e4637747698f571ea63cf49628a3b14aa4b5c69e8b4f060e4b7c86c81da972b1c4c904872501da33f4388928f064a4a045ca870d0216448c690830105fe498c38a90e7242a18d431f86391f7a1c7425191ef1dca19a438f8eaf1dd5498e07680af0e224934788817f094605340a592630cca155c69b4b95a60e03b4388871319fa482419283210e4a4a3c94080af177e35ac5918b3f131e458c6fb88a3172a48840858bd31a3e0c0418182e11f1a385c5ba8b4f1a7a49fc8f8906717323fa45e88717139e353452d918122421c5487386350c72368c24251219402251c8e18cf11e664af44cf891b19c6249c49e8de3257e266c7a38f291daa4ae46768f3b1e5603b443790e10e4a2b943889055226a24345c989231a964a945398a710aa2010430791710c6a18fc31c871d148e368c93d84891d16128c0d981daa5031c94016928d0e3a49e62a99278a607246c38890552566249c9608f33257a267c43791351a8235348c0890d124624fc6f192bf13363d1c7948ed5257233b47a28f2b177e47c45c990bb26052f4e3898711021a041c08592210e4a37dc0768cfd22c605a45e9871521ce18d431f8639251a1c7405790df17223c2c94080b50e2e34a427d8da31b8e12240e084a303b6464c5d581be97a7251c3928df70e2603b467e91631ad62c8c59f871120aa3f740aa91350e2e4c145a78d3d17a61c7c8908551015e183c7ba817b22e214840ed86351b46128c2444bd38e4a03b438b93050e2233f4147906d1c2e3e2453985510452183c6d8917117a618fc872871c9f1328044e7898f19da246c959892725823ccc95e899f1e763cac38b91c3127a378c95f899b1e8e3ca476a92b910de4ba48c0890d124624e46ae92c7132e3d246f28f4f257628fc79f88a321c21c9457287110e2633f47c490e71f3a26a4268920709a63cf47ff92c51476446452a8cc125ae3f647ab8c1922da3c8c7aa4f8990de18fc946871d177e48b47c48b9326054c1635c86e0972b4c1c90483250e4a0c843898cfd0e224a3c6fb80ed1ad62c8c59f8dd71a420c0418182e1169e34f47c68b9502a2419c38a9305177d2e563888cfd0e4a03b48b18a010e2e2e5438f91210aa2183c7ba91710a420cfc74886351b4612242518fbc972b1c5c6908b950e263dec6eb82e105be458c39289471d861c5487384fb1d2218d431c928d1b463ef493e84a31f9a122435f90129d87273c4c78ced0e2e470c6788f33257a267c79d8f2b1a4221bc392891b0e22415481a913525664ba44939181127a24346f18923257e24e44cd8d5d1e8e4b1c79489971daa3d2495c8de51e9e4aec51f8f3f249a439c4d492071e7a4b1488c8a730aa249e288cd0e115ca3cdc88c90bb21ca2912926ce91251a493296ad18125aa462297dc3a7075e3af42c39060a4a344347085209a60e1c9c39287130e2233f4904859924a248e497d91ab18c634146ec8671238e3dec910810d0e1a0eac75e8cc30d0a3b0c7ee8715099a34547408fad2492464c25181cd1f493b0e98387272472482438891ab238e1c3475e868518c60e9c6cb83ab19fa376491086710b321c5c35c8d031b964b7c76191bf222a43fc6a48df103b6198407c86089d8733f498387111bb248848d591c70e1a0eac6e592df0ed203b40ed4e4b8ce235d494952fba4721c942cc871319fa35ec7d490e31a163c7471b87170e2a06ac0a88d211d52488408592fb0e1a03e41d38ebd1a46392c72686390cc63c8424552df839a4b7a928c72524124c1c39387130e2233f419180f3054649448d58d051bb219c48e392210e1a0eac7618f8d1c2e1c5c0cc90d703b53b0e07987270d72340c76191111c2e121486b847508da076c6a49028a4a303cc39387250e261c4467e8d7b1f52438c9288c750d6a317c20e87171c2e4c2c38a919d099a1a1c75e8cab204e3ddc719870d18361c74748810b240600ac927530b8e2605440d58d2103b6488486b5209a60e40928c1d0bb195139c62ca8e6e9e0f0b446d84f7f920a49244814fa5a20e120a64dcd4d23013d863948e471ec13dc62a98f7119363e943bf8f7e9b0742ec79b530799fa4c1c6c187251e0e133c2208e7123563f7494187169ce31c9438984cf0e2233f439391f521c61c5c0a88d2102161c341d383af1ce136ee31e8dba9bef104c6fb52e99a824ba26e6c12b1b9944060a19100a3e73dec73591f29e0f360c67e93070e4e1c9424f8f07235619c46ec8fdd24421c5c2458d751b453c1e983872519be127c67e87111b063c1c38e802d1b96074c0e88fa70906488478891829be3121c19e848a9c571c94265818301da38aa6c1c49f1b0646ac6f884410e2a1c4c67e8d1f1cd648226c1cdf11e3a1c526f8cdf10e4a1c543888cfd01da35e492d4df199fa1c443898725260e1c9c24f80ed1bb2341491ed02d0e3e4884783923d0e3a43f470b827921bd4c2669f92d6971b37cc2c98fc4a6034c0496b4df7883a362484c5307864a4c1a908c0ad015e37cc096921097c73c2c872530783a64c1a67cd0370e194666923871ca60f33f438887130e4a35e4983841d0826183430390890aa21c7438f91ef07520ec46cb5307893e1c4c3928cfd260e133c22081cb0a2613cc73584f70e2e35cc78591ab05c2))) (q (ReplayFast.packedGroup 6 0x198c31c903298bf4c1c50092090e4a0c845ca83250e2233f438992fb1b9610745ba8f8d1146317c6b5928f16462cfc18182df05c22d3c69e898f19da3c744d489cf1bd63cac48d87110e2a4154959892725821c5c8e1893d1ac64af44cf8dad1e523b5495c916d1fd235348c0890d124624e46b092bf1336377c6f28f4f257628fc79f90530e2633f481a90e115ca0f7c813871d148e294c4a392071e7a4b1451d92d7149e3d5c53590031976356476b8a4b1e5a28d479a904b1a9632b47638ccb1b6a443408591f51a4145b68b69102a3eb055482987250e2233f41ef90271fc247d4714871d148e4a344a38db71f7a2ea40bf814d016209746dc91fd198a02d47f48ebd19563a2c6a68c192302350c96452fb972a4824392871319fa1c44947832525f603e49368e710c1a1c7c38e905b23dd4bee38b8b9524121c9467e8711251e0c9497d8dd7238e48843869163074e0ebc953906107b638a481586390cc640ce6d18488a5f748243928711172a0c9467e928f06020bfc1ee92faa00305e47df52fb9ce21834303871d0ba63b9497d870c972b4c1c9048725064235ac19290e115ca2c8c59f87130e22263c48d8cfd01da2e546e58c5f083a3e345ba88a3200246ac36a8dd7238e347c8198b4f128e041c69e8f0b0e2a1a1c694819917c6076c38e8553094646ca694c9a70e2a21bc8708a0119da1c5c4e78d29238637ac0b28dc719e23cac7f881c11e664af44cf8dad1e523b5495c8b9b2566249c49e8de3257e266c6ef8de51e9e4aec51f8f3f23fe4ba48c0890d1246481c79e92c51476295496b8f5720063b5c7968f351a96338469c8d27004a2dbc05751ff89f6215442b8bc907aa468a5cdc7150e2e13ec4828903025604740ed8b9b037d3c2e38891c70e1a33f468f8dd7114603b443787251402263c676891b20aa3f7489a92b30e2e273c974892723864604960893d121a3ccc6f18923257a4afc49c899f1336357479d8f47258e3cac79489971daa3d2495c8de51e9e4aec51f8f3f1e1626a49038f3d258a28ec52a92d71eae400c76b8f2d1e6a352c6728ce1111245b48ff8f23017e3f64655833b067243947ff871d09a618fc2688c6e9e1705f40c181db025e02ba800cb95083a372c07692090e4a1c4c67e8711251e40047858bb521ca1c7431f90e71f6e1c547188fdd03560b848ea5001972a1074451930701da33f43898dcb1f1a317c43792090e4a0c846b5832521c21c449478ae516462cfc500898f19da246c38b89cf238633c48008715134e1a1c87384fb1bd635bc31a863f0c724a34795871d148e368c4a380a7177e097c79990bf24fe49f495e92e919ca46544cf91811a96248c6d68ce3240e3ca44938f3d1daa24f496292b91bc634d495f899b1bbe37947a792bb147e28ec52992ef1bae471c68f810d1ef63dfc7e686d30d7e2d3c6578d3d221a4c22977c30305be2d3c7bf92ef1a7940064e7871719fa2e5420e930701da1c4c6e58e171f4e317c43792090e4a0c846b58711251e0c945918b3f131e246c82a9035226a40046eb91c71a3e40cc4a39221021a43fc5a78d3d1f12498c6928fd91c9a1a147ff863f1ade134c38e84d10306421a7c4c71f14e63e2287fc9470e2241544e787170e4a0c8448d86b924c6120c87f8daf0cbe3932800c7172386273c5ca841d114633f498380ed0e26372c70b8f8d24121c941908d6b064a4384388928f15ca2c8c59f8a01131e0c0c1708b4f1a7a4004690810b128e4bc42a985510e3a1c7c539802d26054bc650089cf19da1c5c8e18cf112361c4482a92b3124e24f46b192bd133e3cec795886f226a4ba48c0890d124624e46b092bf13363d1c7948ed52572357496389971e9237947a792bb147e3cfc38680ed0e4a4bc481b8bbf015e49fc5c98d4b1e6a4a747968f531dae3cf49628a3b14aa4b5c7ab90031bba26a488690e7031618e473b9192a5e328044e78ced0e2e470c678891b0e2241549598927127a358c95e899f1e763cac437913525d2460448689231272358495f899b1e8e3ca476a92b91aba4b1c4cb8f491bca3d3c95d8a3f1e7e1c3407692f10e4a1c7c5398041260600bc097802d251a3df40ed871d148a439c908851b036626a40418cd91fcd400662f8dcb0e4a1c443898cfd02d2493478690e709a2134c7ff90011d763f6462a85cf0aa2342481b84a31e212e5698380ed24121c943898cfd0e224a3c1928b952356471c68f870d22c637dc96f815b17c61c742a990a30c7e41b4332819925f14b7e96f89a70e2a4c1c90483250e4a0c843898cfd0e224a3c5ca91ab238e1c346fb88a31a3e3dec4a38c6301da21bc6b590e115ca2c8c59f8a01131e33b448d8717139e470c27d8deb19e23cac79992bd133e36b47948ed52572305c2a985510e3a1c7c5398e9d21be00b412f828f2176097493f90bf19ca4ba46a591811aa6338c4918927127a378c95f899b254a34f47278b4e982f1c5438b84fb0d0e318c3078d97182e3054352866d0dd6373a96fd30724120c94392871319fa1c449478b952356471c3868df71bae48844a38d1f18c603b4437898f123641547ee91350e2e273c9318d970c1e154c2a8871d0e3e421c147817b25be076a931ca0119da4acc49392c11e664af44cf8f3b1e56470c49e8de3257e266c7a38f291daa4ae49749181121a248c49c8d5d258e) (q (ReplayFast.packedGroup 6 0xc9403391590642440c94790c109061214251849f093a12840ed8d4903561c5434390e70cbe18e494691931d321c0c6c680af194e17742ed8caf214a1cac61a83d31f65456638b8c7921c61c5c38980670e2231e4076928f218245649108d851a420c047bd8eaf0946127c23f81db1a923ed435f90130e1a482c74292150e293abe389871101da466431c863f1b461c74813848723de3abc38f51998cca19ac6848553208a46628accc790e261c44033928f21821c5c0768f070946456438a90e71d2218e47428da30e1a458c242515981da1c443898717064a31e41908067251e430478384a3093e076c6a489cf128e470c6788f33257a35444c7899f1e762804795891b167e21bc6b59135206a41548ac92e92566439c7db9181124e26a4486893d1b5a248c6f18f29240e4afc76a8f3d13364ae49628ddf1bca3d3c95d8a3f1e7e4a04663920b0e1a367c78c871f14e61c745239087231205ec9588d7306062d3a940c71700ce4a046d18bb1095e121469091631df93c1e0338483203633cc8b191fd0e1a1c7408580271c5f3b7c7174d1185a234425d8c7171b4645a42428fcf0dc633cc2088d591c5e1c72711cc991f6d45c6192855318be45c420c860ea5031c5c6578da31c221afc2428d591f9233cc38e84111c5d440e3928d7919e6440c9408bbf1c46105c7108e6f01be1c745d88e5ea1831c9431a90c098f31c9463c8f07093e4092783c71323561c448e3870d00ce347c7bd8d85244231e425180ed260e0c84192928f22c6127c7d884851a923c1c36a86d10ce619c4893871d210e05ec38a86871d2e43c477990f69e0f1c4c63c84a3093e3ec46a491ab0e2236149108067238e1c340769163090a128424e832515ca0c8459f928f020e347c4c7891b128e35ac9838b4f25623c1c33b8c8f1d363e840178c0717ea02bc0bd8b910e2a1a1c91385dd200e43c43308dcb0c1210644518f8d16ea06646944f078e2631e4251849f1f6235248d587111b0a488403391c70e1a03b48b18485094212741928321251e347c9838f070e2e343c0d6819b02b6066438a8687224e1c7474e802d210e437c5f1825d04f6457c06f8fd7200e43c42df8d2c9faf1c54388810d020e48842ee85db0bbe3f5c5f482271e3e0b5480f871f19920b5c6fc905d19ce2dc439583d30119449e24285531ab2449c651911c9e0f368c236847519921a0c31a865120523c7c33687031c6e15442f9871f1c423c1a63ccc79235603b4388871300ce375c6b99025247a1c92696d1ab1c2230dc7d08ffb98c23fec6964c798e26019c8d5871101da375c8e392210e1a458c2414c258e4a18fc7dc83250e4a154c8c58d58a2633ef47df82c1249132ee08381591a413d767ae8cbb226229a26c1c71f14e6360a8b5d16b184a12047c94bb1975e2ec403490e4a16742cc3864daf8e4e0f141de8e811b5e39e463c860ca547329c6574beb979232ac42a83d510ad4106392859d208130fe61f8f929e271c547548f1317d64a8a75ecf211d5147f62a9863b0cc92ea6684871e9c77384471d510399e6372c20f8e16a3eb0c048e3870c9d0733cc20b8e829ab318fc2a9866ca04f121c3c1848aa02f0f0c80b52d58c6a18e4833d0132035412622a8ce89ee33dc438e510f9be6164c88750339a92076a776cf7b20753ec607681daa54f3ca476a504d99e23ccc95e899f19da36b47a28f2b25663fa46a69181121a24a449e8de3257e266c6ef8de51e9e4aec51f8f3f124624e46ae92c7132e3d647a98f3d258a28ec79b8a5525ae3d5c8018ed71e5a3cd46a58ce510aa215c1e783d320994bae67292ea972b38dc17d8d7a9bef343c38952db9e7a3d5c96d4e7d8e4a32ac8e58e7ca603352c79e8f35258a3cb451d93009a4748b438e4ed399e23ccc95e92b31fd235348c0890d125224f46f192bf134221bc7478d4b1e6a249449c8d5d258e26747a38f291daa4ae47968ed713323d246f28f4f25763cdc9628f3d1ea63d647699135134d4bee9008fa89ad33d6c6b4913114c945d60149174a2ff45fc38a52098bf21992983c0ed260e48243928cfd0e224a3c97d91ab1a460c948e3870d1bee375c9108d1f172a372c7c6819903b6128c8844b958e261c4497d91ab238e1c349048cfd22c61c94190928f172a348c7ee87151a2a18e42668f6f064a318c1d38d971a3e3dec6eb922120c24a9c1eb86630cba3ec42448eed1cf5348e389871119fa4bec8d58dd7021a2e54392928f1a461c5468a90330c723dfa691c71120aa40ce97d9209064240cc5918b3f1ad61b545a78d3d260e28044e7898f0e261c4497d89470e2e470c6788f33257a267c48d92b3124e24f46f192bf13363d1c7948ed5257233b479d8f2b24120c946318321172a46ac8e3870d074e365c3928cfd251e37dc4518dd7021a041c1ee8d232092154c833871f14e61c7452389a9245a34d46ef916d1bca3fa47a78d4d25764b52819c71125f646ac8e3870d241233f41928c63172a0e9c392928f07ba4182833c7251a2a13ec32e9006a5f72e5498392090e4a1c4c67e8711251e0c9478e871525f63f740a8830105c23484085870d1bee03b438a81ab02a2076c833812b20414bee07692fa98bf1c942a9863f24e14bee97d8dcb0e2e48243928b95064a33f4388928f1f4e317c6eb91c724421c341d3872507ba0f7c6918e292056) (ReplayFast.packedGroup 6 0x45ac38e8067233e3ec468090b9231a43628b5c70d0e264a3c98385531ab20d8c30490451b2e1bec687916aa0d733a439387132356392c386807322461c42688cd110e213c8e1688e56a063041c8184d1197ae344266ecced128e417c6788f33257a267c79d8f2b1fd235348c08ce3121a24a449e8de3257e266c7a38f291daa4ae45238d35124624e46ae92c7132e3d246f28f4f257628fc5298f5d21c23d647a98f3d258a28ec96b8a4f1eae29ac8018cdd148e1c74870870d221a3c8c69c8e11195e0cd472d8d9720d61c2c6528a5c99bb3b5c7968f351a963a3e7478cdd1d8d3e9e35f8c7899d34a3c192859906422cfc6b587110e2633a478e87151f4e3a2418182ff05be0b8417c8301169e4ac493791990c723e8c640870d00e6042c69092530e3a45c462f851501f239fc38f4c818b3218e47db8e311c9a32046418db51f46127c48d8f1d0e2a3c646cf85270a4a1c74523871f14e6414c1f291470cda155c7728e411f0e019c500871520aa26a44c7903522da06ac0a8930b1a36032c72b8bf3035145b64a392b3124e4b0479992bd133e33b46d68f451e561c5c4e791c322da3ca449e8fe91daa378c95c92bf1a6a266c6ef8de51e9e4aec8c492c51e7a481c491890d230235346a788a31d8e36247918d39066a32aa937ce8906021c4c16f82ff1f4e128c94783250b3233a43888f1d0e2a4304910926f0e1a01cc69092530e3a38641f28c5ea4df488480990451996356493751999d120c0417f8fa7251e0c942cc8ce91e3a1c5486087110e264664386807302163a1c69087171b4612148fa871d24a73b9492951f599d21c4494783250b3218fc8b88c5f01f247d2929c49f09463efc01581791f7a076c74880f9228e19b28cccfa7251e33a42cc871300ce127c9478f1d0e2a128c8cc81ab1f61451e32f866124e1466686087171b46121407691629d133e9c947859919d21c4438991c70e1a3a246418c810c723c6422c8db50e3a3e8c6cf852500ce4662688c10724bd46667268fb7238e4a3c1928f1d0e2a127c2519307206a3f746b991990cda155c68851998cc21b8c37886f3212a182430783e118ee45ac6554e899d1248846c24e898e221c4c9478ce90b32019c74450339f6e38c46b8500182ce4002744d1c70e1a4a3c78e90c11d12121407691629f4f1c4c0338fa69d131c546d18f210e2e06ac0a88e891d513e9e7d3871d251e16646748f1d0e2a4304389871120660bfc17c83012332320431c86651a123b9438f870d23c2404c8a38e40a3333e9c38e91a924423a1c38b91991d22494c739d2210f061c348f7802b0e3e39cc0e68fbca353406c38b81ab02a23af2819c7110e26375c91090fd090603b48fa4ce98e221c4c9478599235633a463f8cc91ede18d46ba86510d06133c266866d094612742508d590e2a155c2a8871d0e3e0a3c6e89033244246a46eb8fbf24be05e416881db01ce03c40678f8b042a087c7235033a51e133438a83251ab215442ab83210b32133c81980672356471c1908fdd1bae1c5c78f8f8309fe17743814f83a3563f7438b871d0e1a0c8494793071f061214811919b18c23fec1ae86d11f261c2c1958d969f071c7c168828f19e60dec1b891631f0638d47c5872b01ce03c40e48b7f17da08546588f6099d31c4438991ab251e16646748d590e3a442c31c8d150cd619b438a84a3093e155c2a880671ae640d4688c1550e3e0a3c0768fb1005a05ec0bc80b11bf236e480f82051a21442e8d5910b24423612885c32519d2356438e87110e2646ac8e3928f0b320c84983910b0e2a13343438d13248e128c24f849d0942198c81992e300ce1c543868d731ef63b642428d8d0e560f041ae8c3f1f593b660769162a48f019c0769246a217442c8d58d0f0e25442e8d5910b24423612885c71122161c4a819c54b0bb619b4304869701f240cc381510b80ce46ac8e3870d0e2e368c24280ed22c533a638887132356471c94783250b3233a431c8677191e345438a8d0f0e1a411432b8655251e0c942cc93070e2e442c250866125c6408c1b8837f0e561c7c1ae828f1db20cac6cb860901f23652811c70d090a3a6c1ae919aa5c717742198608a2171c34684871f00ce120c1bd80ed221533a68d591c70e1a41142cc8e1119d24b8c26686871a26197c8118c2919ee0f040338fdd1f5933de822865f09060ddc67b86570caa4584219872aa5c746ac8e3870d208a1c5474481ab02a23f7475e84a3093e19840ed80f901a2032406986070c12389436a8c5d0ba6368c69884850d020dfc9714ebd8916406c75e4ce99c2241142cc87171b4633a4242865f0cc2345438a806722ca458c07c86090df61bac8b44e898e2a06ac17982f1171205447988f1f05ce35c27fdd1ab1ff5408e32f90231c2145666c69158a2c3197c32e86550cae33dc8b08608a48f120c72d9163248d45661b8848498f313ec74b4fa78aa646ca8faccf322c647d470b52a7a54e4ae2947c725251e3e9c0768c790e261c44033902522b235e4910925b1d113e9e0768c79251e1c4c7d48dcb00ce3e9c812849f090536ee6dd871ca51f456438980670e2231e40768325251e430488192e9244236147438d2105c20be4180871524b6439c97c8e910c724a345df8fbd1cbe128c0e28fd11e42121a97cd15901da067497c8eaea5d303b463c87110e26))))) (q (q (q (ReplayFast.packedGroup 6 0x41d2816cb950e4e343c0ea81d7094640b43929025099a1c5486986711aea3faa816c7111a1e1c4c0ea8b9509461c94033872723661c748168d790e3e47bc824902708ea4b546e0866a9bef2f0418f4b958e2e2e546fb8d050e4a132c8db87149a0b37dc5ca87110e261c5c39384a30e4a132c38a815100ce4a84682922121fa03b497d4df7972a1c5c68790250e4a133438a80ed227946268c492b099bf24e46aa91bb215a4b9a5cac713172a1c5438b872719be40940338df7254246ac9108fa9093e03b49004cdf972a1c5438887130e4e337c03392178e4a1664389871702a23f749638d052442485c714849f0c72440266fcb950e2a1c5c68780ed22792e565ca9025093e1c445ca902519be1c9c392871300ce03b46bc90e71bb648f46824b95972a16643924b959a2a337e66f849f19be128c68780ed03a9337e66f91ab0e221c4c38b91c70e1a2e540338d85244203b424191070e4a4a345df4b95972a496266fc7110e261c5c78e80670e4e337c6bd8d0b259a03b46e5871f25f644447c68e7f176a121c05d870d194e43949559012a4b31c4c03387130e2e409478e91ab0e4a1c9c6878fdd24b203b40eb4ea79d4e36f28dbcd0f01da46da816c727205a37646d25259835e496438a86870ce634146c78eeca58b4a7c3084f33995244ec6c14d6389ae39e28bad1750e1933fe7b690869ab7356c67f52c1a582358a678ccf11e65354e9608f3299c7338c49352b3a566249a792cf251aa5352e6a58d529bdb37b49624cd599aa4ae2669ccd32575358e6b192bc9e673ccc95e4d619ac24afa6f1cde3257d353e6a7918099d31334674520ba4161c42900c5c1240144c6898871097032e045c24ee39dc61c4a6fac5991be92f565ea8d10997732ec3894e879d0e1c4a887c599221d4b1e7438712a20f0dec8835299836a4a627fdcc8f1ff548568d59214a46b46ac91a50d5a1aa1c4a758cdcb1d6134c68d58d30992b18e433252a1a5421c4a889c71d148e444c64a4d5d92364acc49392c11e664af44cf890d124624fc6f192bf13363d1c49c8d5d258e265c7a48f411daa4ae43888ce51a964a747a18f4f257628fc5298ced1e8a3cac69a8f5324f63cf488992c5195228ec96b8cc51ce9353639285931a9945165299145148d353639285530c7e3ae430486f11f6d357e6af92c6a51346cc38e53079b2e48be343922f200d3fd67fa8d2a9ceb3d5c65591251bb9310e72987169b1f0ef47408d971b1d4ad62f987049eb73d6c95a4fb19daa4ae2674c6b70d6a33a28fdca4b23f52e5624f8b94a24b449438651b38aa646ca687cd0f0e493cde7b38f369d6f241448184611d6d2e5622084c922114a3e8fe8e3a99d33a046188cae9a1f343c67487151e3a4a3a8c1d113230533a66748d0f172a434c251849f1f61413e0858e869ce73edc37a866a972b4a3c2cc8b94a3db331c82f4b959aea343c67490e30e2e1c4c0a8871121a61c9c5ca8fa91af6372c93b8e910c7218fc8f68ebd0e3a39cc92e5277a4ee3eda6c6cd8d209d41ae1b8847309093fae8d5929320361c349108fea9a1f4a3c2cc928f1a1e1c5468a8ce90e4e41ac62187170e2a1a1c94784cd094619cc24f865f0cc618d473a8e810ba616bc35b860f06461c2a73ac67101da076c6a48e99186239d2687c713235641ac687871698874a3c2cc8c42a09f0dc42444c4399d21c9c4c78ced20d6274462189a71bd6251c338928f0e2a345431a905f19e23ccc95e899f1b5a3ca4666871323561c448e3870d12364104523871d0e2e413c7f48b4d167e35ac98390e1251203e42208433087e10dc50088a31daa353495c91811a6a338c493893d1bc64afc4cd8ddf1bca3d3c95d8a3f14a63d7466e83230546181495886691c861954822910d223e32e4747890d1a96248c79a89391e5a357476b92c71332400c7ac8f511eae37b49628a3b19a2293c5258a6b1ad2299c8fc92b5256e3f948cb92c32012333c8898e8307c63e4a66ed28f2512310c38a8d1519d21c9c38991ab0e22471c38690410c6a41ac38b904f13a219c43398b4d167e2b9466e831b06321c5434384cd204e48e47908e811d523dec901903b18521bbc91b8e4299bb10dc45184411402246c31a87150d0e269c4c786710ce635ac9588cdd223e47047218e110d6a17cc73d5289a51e310c38a8d1519d24a246d787691a3d4a26393871323561c448e3870d0c6a19c407982a32512365477586689b5f4a3c62187151a2a33a48d58711238e1c3431a906b1b5e347a884c4f70a2536be18c928f0e2a133439387130ce219cc8d590271b5e3c8475480ed00ce36147bd9221221240ec380860c9a3f2b949478c430e2a345467491ab0e22471c48d86352082269c835871713a22d3459f8d6b25621a1c947904f0e4e1c4c4c786710ce646ac91c80671b0a347c08690fd235a3dfc4518a0119b9310e38991ab20d6343c38b510189161c5c0a881ab235244047544c418bba176c3958c41188541ae947859920d6128c67487270d724a3c24f8d030e2a345427d8e9306363ec2681d06b19d21c9c681849f09461ae43388673233e0c8c07985ed222d467e835849f0946467c18d8fb0a33f33a439386730ce21ae483584a3093e340c8cf8ceb0e3e47948b5519f81f217ac88bc1db1a9206ac88b516b8e221c4c8d591c71b96127c25186b90ce6) (q (ReplayFast.packedGroup 6 0x3eaa6cac71d1f423e4c0f291a71c2930ae8218c2b1c0d485e3878c4f18a60e948d051c1a3821c5482a87109e730464388516386f60eac71c4d17a372345a821c383090d45f623b917ca28b28fc8a24de184ea3782894cc7f190a321c8944f158b2618fc2a98f149d433a84821901ea46338dc9184eab9d563cb26adca651e5a3d3476b8d5b20062ba47ab91631e713cce7b6903e9c57365c70e86089f5b0f4c7d651639e9633445304ea59d4a331c8525043997e384280ad0150e4948fe17d923e9ccb39948218488a0d311648344d6b9c623ee28c4d1891ad54ac69588d6a9a7b34f46b550f5995e384487a4d85a4ba4a8a687c93d2581471e1768db29c5f3c7c6eb4e0d926224bc8dd8e0ca1c7438c3924ba9995a0b445d44e659c223bcc61a8e64a1c7438c3884ec59d8a1c4a868c38320cd46d642a8857236a4342753d01f1d4d438e076871321c638bc8e3870d1a1e3614910806722c536166c28e2f9c5e38ac8d58f1ca277291c51f8a531eba28ec89d8f329c57343c38a8e2b242e1c5c076913ca42f38ac687921701da075290bc71321c6485c8e38d952442343c8f7870d0386019c8b151ef9a1e38ac07681d69b2b485c6c24bcf979e3e1290bc713242e042c386922121c605b40768d0f22c5485e076871321c638bc38a8e2b242e343c0eb928b23661c746ca91eea42f485c8718713235638dc71587151c5e166468780f9255e48cc972913f094646cc38e91ef1b6a019c92f4db588b2411422a866b0e121a7c6da52179c561c4c38a90e31a1e485c38b913d1de205440d58e251ace032405d8d211ae604ac17090211951485e90b87132542042c38692211c561c54717859921c6343c9548e211b6603b4389810b0e1a48847158e2f0b32438c68781d52516458c097813121ae43f48d98d7520923dc480d81671f1e392c38f86391f4619940f285571f0a2ef45e88ee2a553438c68780f903ae4a2c9548db31ed2392c6ba901b0dc218e42fd8664a5530a3c824871ea42f1c4c8718d0f25424884085870d02da03b48b1d1631ebf4a2c241525fa1c6343c07c92e522c6128c24152a1a542361286cc37f20261222950cd0f254203b494552a1a54238bc2cc90e31c421c4c38a82df235646cc38e90c121b247bc81390491b2a11d46d1871f03864b54809925f0cca120c7d182d10aae3d7a8f7c7130e1a47bc90b92a90e3d36568d585992182388481384752026365424150d99c56343c07681d6a54338ac38987151c5e343c07c843725ca075c25192a1238e375c731870d00ea4362950d2a121c6343c715871501f238bc97284a303ae16648d58fe11e1a40ac70c86390e3a368c90b90270e1936d66da8e431c221afc95a5217a42e1c4a86cc71321c6343c824871f051e36cc6ba8f691c961b8486c9255231a3e3a824c5511cb6412483c52a187ca38ba90bc073005634840bc8dc49c571c5471790e30e26133c71592170e2e0bcc17892a1021a06ac38a8e570e26054468e90211cba46ac79852a1a5421c5290bce2f099e11049414e2b9c5e133c22087130e2a16648718d0f1c4238ac08692830e2e05440d59217062e3c1478952178e2a1c4c38b81ab02a2343c871810d05c205b490b8f131ca938ae7178441099e1c5495092830e2d38be0768e2e98bf164c62f51f3a51a3ef2717c71300ce438c6878e2f03aa128c8f9871321c6343c71587171c5e44f438a8dfd0d0e075c6a481d50946019c6bc8d85235646cc6ba8fb70e3a18e48509103090e49747758caf194e1c22717c71300ce35e471590e31c5e1c5c38980671b0a3a1c8d5925b0e2938be389806702161c348b19221093e120a715c71300ce438c6878e2b01da07542518e2f23e74884085870d22c6120a717c71321c638ac0768d0f03aa128c0338d7903ae361469091ab23661c74016908702f61c54873863520ce33cc7174e2ba1c638ac38980ed00ce042c38691632442127c2414e2b8e26019c0768d7921c636148d58e2b061247cc38a84cb09e2439c8158e16a3e7438c389806701da36148f9850d1a4249348d58d791f6e34248d9866b0e3e1c743278c9923de404c78351f39a4235e49268f089c571c4c0338d85235603b46bc8e2b24b61c52715c7131b0a46ac0338d211c561c4c8718067258e47cc6008d211ef6361417082df235603b46bc8d0f249a38847848e550a1238dc6e78fb5211611b423a91e11b563c449059029005a1c3422c8dbaa3c338dc7db8e31093e071c6848e3f0e3e47848144c018e26438c0338d211b0a46ac0768d790a1e3c24926925b0e2938fe17582ed1c7d33e60138cf8a3e71c4c03391f301da35e28f9c71300ce438c07691f30e2a3004910810b0e1a458c24f848298031c4c0338dd924b5385e24f8d650c72385c6d18cf3090d47ce38980ed00ce438c8f9922102161c348b1849f090547ce38990e300ce34847bd8d8506164b1c6ec80ed093e1ae486091f31802446c6d1908b23c21c7a871d0e30e261c448e3870d172a40b4392806701da3614910923d0882133c24f8727204e120c28991111ac548f6816849f0e261c448718d8500ce1c940768d73247a40b278cd1251bd13dc624584751ee23c64338901a99a3334475a50e3972a46ac87150678906121c6468da29e331c747b88f1920cd3dc638e86371ee140b6076902c9e67444c7995075822e) (ReplayFast.packedGroup 6 0x1da459f81cb140207140e4832506060bfc18082f916462d3c78e8d3d22ee1c4c8d587250d0e1c4488689a71a92401c32c8651245e246c450870f20ae326c671886f131e33b457282df05c23b8431c90e71dfe161480585930b1e35e46fa910f0e3a291c6f992ff02da2e7404a870d232a42f47df8923175624fc960899f1b5a3d147958b9f127235844cd8ddf1e823ec469a8d5f215a41147d18d9f0e3e079471a8fd5043e086410a8ef50e522f1411e8dc89c6b1c7c5f98e3516ee3e1c11c823d0e512e7e7df892f173e46ec8544d5f99ca4b9c2c7858521c23cb46af89971eb23d0c9678f2f1aae3d4c7a889d120063c648d14f2fa28a3d7438685930c7228ec8898ef51b06404c6cf510d8e4a06240c38df52326439a770d1ab0e4a246c450870f20ae326c67187111efe2434491893f2582267c6a490071c2232fc328886f21c233b457289a71b5a3d147958ee121ce161480585930b1e35e46fa910f0e3a291c6f992ff00be05b45ce8095221a3cbc76690bd1f7e3ef48988d611abe2eac15f899b132e049c6ef8f5902523d047a18ff31f624b3c69a914520be3d746f490031ea2355c51d8a4f222647ec77a808d146233146384ee18e221c3c748928d0cbe43f47de5177a3561c9448d88a10e1e415c64d8ce310de43844c78ced15ca1c442eb85d322ee3b8474886350c7218fc94691931f7a291c0c3922117b6269c7bf890d124624fc960899f1b5a3d14795871305c205b47428d79177e251c3868e491d9e0dec85b89391d564b2c7a089971f623d6469a8f43259e48ac4e892eb1ea646d45f58d570b763dac93ac51f1b053b868d590e70bde19b28bbc7130e22174c32a86570e4a1a1c38791771d224a3432f90fd1f7945de38887252356352438790e70b26179c2f785f1239635e46fa910f0e3a199467e816d03120f343868fbf06f612847ca8c2320e611947d9508d8e2a46ac3b48d490e1e423419282ff060245dc770894724e93c3e2c28f0e9e6f1c7c5398f369dc31c943878599086e181c6c492712112473c38e8ef71f2d49d60e58a010e2a06ac38791ab211a1da448d92749dcf1c4c085806d004e3b9c6905275931e0c0c5a78b3f164634f4192871115ca438438788a110de1c5482a9300a2ef1c540d5870f235642343b4832506020bfc0d981c91a921e2c8bb92718e4a314c2c285d71c9a1a14707865d0e0545de387878b2356353438e87170b6216ec3928edd22ee430493890cb1b4649d2938d1ab0e1e16c42dd8cab1dba16fc38f878b0e4a18e493885570e260b8477b912b1c721c3467e83a51dc239b401f8cdb210d45de38b87111e1e1c4a846c7270b824232787c70f2136443c6bc870d19fa0dec895878b1f5537ce444907f110d37f607b83231bf94736389805f239930ce1b08c32a3f728f451a8a5323f5366e38783f31b3539ce5288a4f248228d2737c5bb1cdd4a265a792b09cdf16347374cd589023f228ded0e3237a1c3a954d2a90e2134766e58e370da636ca906d0e30e1e1c4c67e840d24193d8e38a81ab17114aa6871870f0e26143487e8725099e132c28785090a1a1c543928713255246ac7b191dd219e4b1c98287169ec71c9438a92a90e26438c3878f6305be0b848d589a9167e2d3c68e90cf1a424b1c7bd8cd5251239cc2c98df31af21c7480e81cf1e1d4a2607b8e9f251139ce392860d0dda39cc6ba863922d133568718713219e4b1c38b91c30e1e3354679837b07061c3438f802722ee46cc38e4cd5931e246c82a92b321c6228443791351a82326c4868923127e4b044cf8dad258e273c79489391ac2266c6ef8de519aa33b47a28ccd0e1e1c5c8558ce525ce3cb46af89971eb23d4c6698a3f1e7e40d47cc909b241246cc90e871d148e1c7c5399189128e4bb46f6520981ee3a7c9444d1d8e261c54871870f0b7634749048717258e06ac0a88cfd00da2e243868e2506f6441471c5209a1c61c3c2dd87130e2a1c94904909f212a348467e806d219a38e268ed0e30e1e16fc38f87130e2a347471f82ed05ca3bd47514d1d86421c540da8dcb0e4a39548d982d10e3a395c016921b195a36dc0a986651a3a17e490752098e4a46cc38e85bf0e3e1afc6ba920925aa419c386806d24e548269049276a553438c38787131ca61c5c95492871bae43543868cfd219e01c41bd8dcb0b7616c471c9091198632a48e3909f09ba121a8e3c7270642471a954d1dd2543438c3878713219e43f46eb529585a64a528eed0e323b938fe0da8e3ea6031c5c85591c326013dd61c18f74a0431c3c65585b12341359e7bd8e62a4bf404c943870c9d573fa464d8ce3127a378c486892312724b2c4ce8ddf1e92269c4cc8ed7226a3aaa980c9cf1fd2326c6718d0f127a378c4d0890d124624e4965899d1e8e3ca47d88d511e763cac4cb8f491bca4b3c51f8f3f228a1c544d49135240e33949804c1b9836308c7d5521d8aa2487268bcffb1b15473e1d291ce9b0f361c393517da2fa345a853d0a70e1d4bae6a08c9b19c624f46f1899b1bbe3794967890d124624e496589971eb23d4c6ab8a3b19e2267c6d68f291f6233b479d8f2b147e3cfc8a28f5d22264b5c72492eaa14f3b748534db5a20a221a972c73b1ae53e7e77a8ca902be3e7a957c0711ed947be9108cfd1a414316862871698cf319c8d851578e1a1c3c85b8cab22ae))) (q (ReplayFast.packedGroup 6 0x3672866cba31b89405648d8ce2a14b1c3401e900ca1df4884085870d07560dec8778e389fbf476c0ec51498e26452419290e30e1e17041818307060a3f7c37093050d6e1c5c8529015219a03e48b385852396443c386837b183e42dc60d84a31f56307428881db24d2352481d51679c321c7480a85c10dc238a46d386e50e22183c92f86631dee120a866c70f0b821b8435b8711219a459c8ef50cd8e1e472c8a89287219942968a490e30e1e0c942e086e10d6e3f7c18383052552429407c81c91a9a421438e8c031f6e452c8e58ef722a1300e31c86350d52300c6578ef90c0d42968a490e30e1e3f7c18190a5094635d460f870d250e1c42852d2a922920c84871870f064a170498287170dc21adc7ef830303b649a46a487150d0e2f2c388871d250e1c341bd90a51f6e16148e58df5216e454460d83cd1f5610e421885f10bfe3ecc1f9870321d23d942328fbea14b1c341bd87150e221a1c31c86350d52464c657925f2122307c8529159187630d461b90f109423ecc2eb85dd244e42dc5fb8f92a293438c38785c11f51307e1bd9013090547ce74891f2979718fc5e54d5ba3763d9c6ad4c038946198c0ed80f90c0d3fbe085802b1f793f7e35a85c10dc13b2607c900b07ce029a611d1131b0647126a7cd411936353c61188a29e4f1c3c2e09212a273293c89c4cd799ae3c9c7648fde9d4b075484681da9ac31c7407a80a322a9308e6f98ce4a3131c745239188a363422438e52db836a0762848c37b20261212930cb9124c148ee7b6923a9b2b39146ca4d93a356369a875c10702a63482709c70f0b7e319294cc4cf0e4944be63d8c7d0e0d36d66da8888a27344e48fd4d918b0a163c8a050e98e4a352438790e91b22170489786550cae488438692990c161c5421c87111bea384c1e6837b0656306c87950e98b821b8c3704fed8392072c5008769211a45dc1928b3f17722d3c9588fed0e1a1c946a4870f21d2372c2d885bf0f161c7c8758d930e2e424462985d70d0a161470787030cc219449484d9390de2b947f6870d0e4a3524450870f03561c5482b868719361c4448d8ce31b264b6c85b8cab236238e46118d6120754b6e62985d71c1e401c33086511cce3baa6b0c71517d61a1c4d3870d131e33b438990e111421c3c6f9912b216e32ac8d8919513a238e48928fb3124637ac6108ecb127e3cac6aa92c11ac2267c4cd8dad1bbe3ca46f28fb1259e28fc8a28f3f25b636c471b923105e2066c0cf91290c9e3a946b9892f23d2240c0388e45128e4baa96dcecb05a60b444a390ad25963b344cb8ed71eb2400c8bc92da9b271c3c2c286a7239637d485b8c571b2543ae3878fed06f61c327f6d2870e21432e2eb85f3229d43a684690e9250e1c42874cbb90ed207248469177064a43a48658d310cf63fb439286871a921c3c38690eb06f63fbc3888c03183e1a948a4860f0bae174c6cb8c1b186247646a48d991dba1c5c0d58fb298631174708866ca293154c2a88ffa983f1c943438325038a3524689863f23263fec0c384650aa2307c8a44c038d0e1c3c3538d791bea33f40c483d31f56300c618909b184634aa7f7cd310cf63fbc34387131a921c3c6088cfd07520cfc6b98d971ef605f48038e11187a3ebc3888ef31af243c42464c3d8d0e1a9c878925c98231a1c6a4870f1f563e5c21c8c110bb6175c6cb8d990be63b7460d90730e2e195c0d5903b1f661a9461e8666a1d71c345dc8769039207148469177064a43a48658d310cf63fbc39286870e26352438790eb2442398c838837b1ef605f47d58f9708722ffc60885db0bae174c6cb8d9922ae41cc7d991a708c23462608c687245e401c38386570caa38dc63e8e0b1a652ffe5ff8fb317fa2fdc6c54bff97f22ffc6c54c039f5e300c81d50eb8e1a1da40e4908d22ee0c9487490cb0e4a352438790eb06f630446078c0d18161c34343871317ea33f41d48d731b2e3dec0be90071c223c5c22e90f91f2143ae3b481c9211a45dc19290e921961c946a487110e1a1c3c1bd870d0d0e1c3c8758cfd075235e46cb900721e23c5692e8e10a1d71c3c7d58f9721d63e82865c7250d0e35246488c8f21961c449438f14a1d730146108d9721d6401a5facbf51d353c56386870f23d60dec24e90f10942176c2ee85d70ba642dc8ab8e1317eb2fd47d050cb8e26443c8658d790e21432e386870f19fa0dec3878fab1f2e3e8474d8c05087210c42f88bf51eca401a874c7130ed21c9484681c91a921c540d5871721d2324464790cb1e2a1c3c386837b19fa433c7d58fa11d3610e42188c051dba2fd42eb92289e2b35cc0bd9087015e1c4478a871ca1974a1c38850e98e2a06ac38b91770e4a42343b48d490e1e43a435f86c121960dec38692870e21432e392870f219618d434186510e0619b42eb85f31ba9432e38b83250e4a432c2eb86850b0a43c494850e98e2e43a43874bb9a2ee1c948468d490ed21c3c36886d50ce219cc5dc871503561c5c874d09f1f9211d48584bb99a921a1c74b91290e0e193c32b86551c22175c2e98d970e2212a46a4870f250e1c3485b8bb924420dec8648fab090a06ac6cc90e897731c3c85b84a91cc605f41bd914f1f5610e48398d99177145de0e59024a11b42348d58d4903961c9434391770e4e35ec7b49025099a40546b78f770b2233a28bbd1ab211a) (q (ReplayFast.packedGroup 6 0x315e8718c569a17342c69c4efb9df634e276ecedd1a7143a66598d389c37438c70d4e0f9c1e34e2702ce051a71382e7058d389c13382469c4de7a1c6379a7e1d0e31f8531266248d389f57438c7d54ef9887234e28a5c3831a7136266c48d389807171c69c50858b7634e26a6c5b11a7140ee2df8d38a21316dc69c4b818b9234e28e4c5c11a7134363c08d38a37b0dec69c4e33883634e28edc4311a7131d63c58d38988b10dc69c4ba3887634e286dc4151a71323621a8d389b271e1c69c4c7b874a34e2922c3b11a7135fe1d48d3898d70eac69c4f3387f234e26b5c3ef1a713c261f98d38a3bb100469c4fe1881a34e2828c3fd1a7130961fa8d389c73438c71c4f99a1c63e6294cd0e31f2d3e568718f949fc70fb469c4d819b0234e26b3cd670e25455638e802d22a93dd669c8f750e3d477e7078d38a58b34e42e092c523bd356e69c84350e221c946ad8dd91a72342c69c8d5b0e221c4c24f90fd1fc64a647408725086a37647148e911f7a00b438e8c251a7210d494c849f0a261c4c38890fd1ca2359473590509ab734e421a9299093e144c3898d5b1ca23f846b28e6b20a13f8669c8d5b0e261c9c7f184352532127c2898e810e4a1c44612871d005a39ac7de8fe11cc5356e69c87130e22127c87e4fe38b321c927b3cef314e61c7c7b3914514d23d6c7f191bb1fd2326c486892312724b2c4cb8f591ea6355c7398f371ab640648ee92e6a02f0d7480b83eaa023164c3924c67a1c6319a709d0e31c253af66e58e370da639527d6c32501ee35925fccbf90e55384e2a88e12988f03dc6b24ed1a1c634e467e8ef51da23eaa779d0e3114134e6871870e971f2e3c69c4e7ba01616640534f0d83563592636c9471bc5304e342870aa1871c4c729873b1d89458e8b1870e9bb33764871870f235617048e892870e19302638b8c0921861c22604c7171c22193c2368c2d2162103c2424dd98e26376424f8c3b1cd6438c3878713235643f47314c3ba552144a6ecd02521c61c3c38986710ce646ac36a86d1219e37649438d73254248843868f7b0946127c70d837b201e45442428c65187630246098c6d0e2e3b1438a92231b2e1a1c8308f0d1cf614148a9900b0d4e3bcc623871d1f5a4072786d12f215d488e0d7832103b131b670d870f06f61214604915107fa3b7426a922b1b2242bc34591df06424b6c63692230e2a118c7d9500f864a36a281cc715099a40e2806d0e308761c3a68ccd75183d37866f08726a1071c3c2df908297c33ef45f08d18984f3bd461351dda24a3a3a730c15b1cc138662a98e0e9e47246c4914b73a1c61c3c67e83ab16e5381e2cc926a9ef310247bc4dd38e4e0b446e950d7829606e40ec4f699ed235966b281dc9ed33da43704d659d02075a921cdcb248538b60338e2d219d3a063888e812552128c6b290e30e1e120c86b8e0706f61c7c3868f231c321c7438990e30e1e10ec8ee870d0216433c8064f23a3564a1a941c713238a448a6b2c7271aca1c9474081c72552128c2458665192618e4790871321c64a0c87e870e9acb1c942a9871d0aa21c7c3938e8103a2071c0e792a90946438c3878d650e263744791870d0056042c887900f1c023c3431c863509063af40b58ede9c033804393500f8e26042c27b900f20221c5472b8db71e1235ac03b8f329e471c3c1bd84829d033a0439381d1038e073c95484a30e223c8c6e590e30e1e1c94251843b23661c746358d7f04fe0a0413a92450e3e33f401685511af231ec3084c6b8e3a438c387843b1b961c4c392922118d63e5c6328cfd005a15446eb8d790e3e0b84306827718f531ae38e92210f060e0c386871f00da49ca63dd0e30e1e48847cb8f9919fa47bc63d8dd722f6473c6358d929e471c44871870f0e261c9491091b30e3a3c8c2ab86650cd2324c6468eeb0f060e0c386871f00da49ca791c72523661c7438890e30e1e1c4c39392211e4619943348c931d2232347758cf30f060e0c386871f0056078c6e88db721b62e8a791c72523661c74871870f0e221c4c39392212552154438f8dd11e461c348f5902722fa4a0e871870f1aca10ec38992831cd6459c38b8b891d513c8e39291b30e3a1c9c38985510e3e374495490e30e1e359421d9221221e00ac9418e6b22ce1c5c731871517123c3472a8f231b6d311e6238c449d03438c38781cf2552128c8ee8e810dc231d438e91db1aca38cc80586e71add38ce871870f0946359421d87250dc238cc38891bd1ade35e48678712a37b1c4474890e30e1e10ec34e91bd23be343463591c89c671b9c7194c758e4a18fc2a98f00a3b7128c0e791dd1d021b84871870f255235948ed870d18ea1c4a8edd0e30e1e0dec8e8871123b633f474f4c758e4a443c3738d6e9d03488439287131bb24774871870f0876433a759c7151d660ef47408d971b421c1c32e8c750c1d31ce3038c730c113ce64818f391209320e6418c8923812e0e63f8c85238139ce51d8e7299f338447d35267805a499c67c4d6181d235825c3cb8717052f2e5e587249abb1c9c2e08fa8a34f469c1b24d339c6e34ca6a7cd4f1ab939967328e109ac302946b04f9f9f3e1c4a865c5e921952e0e5c18b80a1d743ac3895167a2ce442277fceff0e4930762cc8724a30b46ac8c25215a01648528edd0e323b5459e2658724a3d332748f44d9d9d22) (ReplayFast.packedGroup 6 0x3da438a91c91d0246cc38e86871d2e35246b28305060e0c846ba8c9d0e1619a42f992a0993b472437d8eeb237a3bdc386910f0c1d3a5e38a8e971bfe1c5c8b48dcf1f6a18d46498f331ad63b74234866b0aaa152c3958c9d22993a5e38a8e9722521c1c86386550cae38442ee8eeb185244cc7044edf8e4a46a68e486e10d6a3da438a8d0b1bea1c4c8d48711236635d468c871d0e1a00ac887806d1dbe439c92e8639195d46a67df8710a13f46f4386523f89ba3eaa7b4cd0b1ed22e8c89f91c91a721b446fa923f1a9206ac39287170ce219cc84f8fc908ea42c291fc713235647246b2923f0e4a19c46ba91a91bae01b438692931d7d46a691091a89ed3472469c91ab1bea4a843884d399a723da2685d1c91bea342c8f291ab1b42418c812928b0e2638b4762929b0e2e135c2455063a392368468591ab23ca3114831870d21861ae438b4da18e2a36845fd84f720492fee68591ab23923114831870d250e1c426d0cd0b235647249459025188a418c38692870e214b968d58d671ef64b92945d2a91746387a6fac4a3093e1c446fa928b1a72076c5dc8c451bb21c926fac7271bea0c949454df59bea4a2a93cc7250c7e49e28c4c71d169e1c9c38f8a731ba246226fac49f09463c9c393832103b63a946a48b4f167e2c8c69e8df51b42263c251849f0e22076c0d5871720aa430475290e10e4a2b9448d8a01250e1c348de8bfb1f7a3934714912b07ca21bc4a393009f7b3a4431c928d1f7a48ae910922a97f71c948738187232536863938321218243843888b4f167e2c8c69e872515ca246c24f8a0109461c544d386871e3a415c8738bcb19361c4c4c792871d2218e432f928d0e3a291c6718ced0e1a3ef482f90071b423a5c4a391bd24420434687893d0bae176c6f1922b1efe267c85b899b13a2243479d8dad1bbe248c7958f291bca24e47d892cf259634d44cb8f591ea6355c73991fb1462412c78f8ccb1e6e34cc5fd86cf1ffa34ba6fac4a3093e1c440ed8d491d4a1c946bc8df520de1c5c0d587110e264a1c38691bd0e2a1a1c67e858f0b0a1274250912f18ae433c6338e391a9a179c7d991cb0e0630846cd8fe30caa41145fc8f92a25f1c348de87150d0e12742508c750be23eac381912f0caa41148e58c2120e60f3460d90f2a0df1c443928d7919fa128c24f8ea521364a1c38691bd1c7231d47d54f27969e1c9c793928b06422cfc958906f25160c84251849f03b6352438a81ab1d2621bc251849f03b61c540d5871120aa4384572891b1402263c4a393009d271c5c39291ab0e222dcc62285991d261a1434b8cd50cc2325c84285e91dba1c1471c84811f9e1c4c8778d66992f31148d59063250e1c32749c7250b32311438891ab16e61c5c2518e930e2633542a9866123221c743848c971bae40047314cd58e2e19b48ef8609184a1bac66a8e38a32319848c84e938b32311438b8c8b1d2618d432f86630d7e368c3818607195e175c85a506f8946127c3888f270e4e4a2c392832103b61a1c837818703123fb42cc90411a2a1c740168dfa9fdb128c24f87110e4a076c6a491ab232637d47f69287244e43c2837d28b0946127c38881db20de489e63191ab16e63fb2837c7271e4e4a2c19087250d0e128c24f871103b635248d5906f099a1a9435392871fda43c638691bd093a12848428c610cee43c49139045219619b2913c5db0bba1c345fa8fa1244e3c5c602902f0be63e52837c7271e4e128c24f87110e4a076c6a487130d0e46ac250906f189e421462c8c610cee3dbc689863f0cc61c747078f75188a3744943928d232636743869249244246f47d78fbb24563a6c7d090ed18723fd41b3506f8e4e4a2c251849f0e4a0c840ed8d490e2641bc68985991fd941be343871109463a44645928d2326197c7de90071b420434924906e9e4f1c9c192928aa073309482890389a7345243924e958e1a31ac6488e949813302469c4f799ef234e2871d0e31e4d386670c8d38a2c7438c8b14d199a3234e2841d0e3210547661bd8d38983f307c69c5271a4e234e2755c5c11a7136d66da8d389def3bdc69c4f0fa1c63c3a7f6d0e31fd94236871908c9d4b438c75250cba1c6432a848d0911a7135766ae8d389b23438c6c84fdfa1c63f7a5dcd0e3177143be87190ef1a7141fe83f8d389b37438c6cd4c1ba1c6306a8e7d1cf1a71485e87192169cdf39bc69c51eba3d634e2615cc2b1a71410e8218d38a14f438c85350c5a18a34e2779cef31d5540868719020a6033bcc9808d38a5d734e477992ea9be737cc69c50fda1fa34e2618d0fd1a71337e7798cdea1a3434469c52e79de64b9a6a5cef31a95326e7798c9a9a9f3bcc6a74ed39de63b4a826cef3209940f6779903ca3cb479469c5159a3ca34e2677ccef1a713b7e76f8d38a4e749cc69c524ba1c6492a909d0e324253f2e7e58d389b87370c69c5187a30e34e2632d0e318c9474687191d09c93392469c5141a1c64502895d0e3225532ce6598d38a343438c8d050b5a16a34e27cbd0e31f2d426684c8d38a0af415c69c50aba15634e27dfd0fd1a71453e871914ea2a3438c8a85105a20a34e264bd0e3192d41de83b8d38a32b3bcc8ca5081a10234e284fd09f1a7142de85b8d38a0c7438c8315073a0e634e284dd09b1a7137767798ddc9d9b3bcc7664ecb9de63b2a69fcef31a7d)))) (q (q (ReplayFast.packedGroup 6 0x1c7c6628c4d1e1e362493c8c450e3a4bdc9458ed09d032e8c74086c120a21c9419291ef01f248cc78681d51f92128c23a90b10c72181433251ef98aa3134628902123de3da4809870ca3df1c4c3609051212a35247d64f6999fa1c4c690810b0e214bf627d92fc9d031c4c5d18e811ed203e46a68c51189a31548108cfd02a2414470d870d1a42042c38850979d9645e27b4d13f1ed21c9a740ccef0e262e8c89f80f920261c34740810b0e2139461688e50a02741446a68e1a99af33f439d8cd69d031c4c5d1913f01f2414474086c10e2606d41909013212e41443928d21212a1bfc251866b1aea18e46d150978d821c4c8288fc9212e47bc39383212466311c7408d20988f06d48f787270642404c91091a4a3df414438990971f9206d46268c51221233bc1909013246646848f791a4a2b738c48ea5011a022154c30750a7974606ac0ec4c49a0a23eaa7d4cfa903561c5c7d486c11a922e8c8288c5118aa31246268713212a452c8538fab01f233f46b9915b1d493ea67d48c471c0a3ab27d4cfa918a231546248cc5189a4b4c19287251b2e4a8c2a8860f01f2402c38992af24ce1c42969d2d3235e31f46c94fa99f52311474b8b8118fa46ba7d4cfa90e2e356c77d913c9f5341447d44efb81f2311c7564e97988a3a5a8e2d1c50e254a8e1928ead98a231546248c4d0aa244b2617c923124a246482a92e69b271c9c5c080f91dbd3ea68a58c5118aa31246268fa91b263eaa969c32525a530d62a991de991b03e464681d4a0272e8c0ec5015a3563ac48388f9697031c9c8a58b811f313e066798f80985724f46f14c7798ee38e2766d0051d9a3b5a920c4a3093e07525cbcb97171637ba69acb9325cd3cfe79f8d35248228f2755c1b5188d3a6676e8e389b23426c6c891d7221e1c32740ccfd00da335e84f8e389e9729847a58cd6a0fb377c7a489a71332415483e4beb97d644d438a515b894647bc24151d3a3a6456a711c6351c4619aa6c2cd85090d3ea68a590a6a087410c5a791ab1f5218e47408a010946251c31a863f20be3a6438f90d10e2e1c4c7558c83185619747328fad03ae2b9407c903b1c0e181c305886f0d3a2cfc38b89d11236263c8d586fd0df64384958901519393996644914b094635240e181ab24ca1c5473280a91afa029c3868cfd2026436461a8c2f186e3ecc7d080870a3e0f541e68ead1de9399638a84cd1cc930ae2518e5a9d5718d431c84a3194232ba83cc65d20f1328638f914b207615446508e5a9c7b452c7758e5a9fa73a0450089d1134e263c4a386390c6a417c48d8e491fd2326c486892312724b2c4cb8f591ea6355c959893d1bc6266c6ef8de5259e2cfc16f863f148e33c44cf8ced1e8e3d147958f291f6234d438b8b4f23563eb457291891fa6056c71e8dd319513a6664f86390c6a32bc31f871d094649749458712993f3a4431f8fc520862d3c8d58fa90c723a0450084a31996327c389863f0e3a18d482f891b128e263c8d582df25163efc856848720ce3bac6db8f210e2e3a6472b8e3d1f5a2b947e94e3d82d2056471e8db69fa7269c38a8b3f13a2487c7e992b1236a3c7443790e125d5327e748863f0e3a128c64f8ca70cd2155c70a81e3204e1c32821d1ab0c72128c388863520861c7c75586e118561c3460f8ca7204d30ae31f871d1d22078c8b38e152352155c07c8c6525161c4a821d04318564a8c77d4fa98e4e3aac7d452af814e4abc0544b899d224a3431f8fc5014e02a45e28ef49d4703e47864c9d8e2a26a464e51c5a38a3a8a83ad0750e2939ae4d492ea9877017c03c901c9fbf01b40858d20a4771c5417882f32475459e38e81e3005208ec1308e14a0fb4b9c83e4ba38e221c945d191671fbe1c9a8b3c49f22ce30ea728c2eb1ca9341e0f68d069877127c3898fbf187639442798e6b1cc6348438b82df00da2e243868ea923d645f48134fdfa3922e8c6ec8fa8a3b3120c9108dc51d223a32764cec9167e4ac2764d1ab169e2d3418187251d9247647ef904f1a924aa48068e1e9d93128c68c86b51d561b82827c1d523b203e48e49298a58301b4085901d0306348280ac71113a2163c17092ff202a4b04036904ea5831c4482a81ab02a2164c38e8599005a274416f898f05c216142c78df3148e21bc805870d25823b2465d901d1cf63db403c808300fa03d466282f31fa6353c86290b71c4a24c48dd8e0d21062df409e901f22aa1c7a960c71120aa37cc02f816d1a9e486c70650158b26291c4c7859920ae326c80a886f0b0a163c6f982e125fe33946a58f23127e4b044cf8ced18da266c7a38f451e563ca47d88d3505be246c3888cdf2596265c7a48de5259e45147ae871d2016269c7ac8f531aae39cc51d91fb25ae444c5188a2f20963d5c0fa8e0d20064bac76b890512063dfc8568f2d023a3cdc7658cb5195633146548ef5239a40740858b8e996b16642c9871d20164494887806d021603d4074901d1a4232d484786a920d1459e5d19166a2a317e48a84c9da26a4baa759cba71bdd4a2e8de870d00da042c9394bcf8e3e09dc5e74e97864a1c94703d03b1c0d342e19081b51ac93b7e3888edf0e4a1c4c33991ab1ed21c546fa8fbf1ace342c74b8d4925160754343907b177216642668eb31a293a5e0ed8ba322cd342e76f87250e2637d47df91ab1ace19cc3388d0b0da2) (q (ReplayFast.packedGroup 6 0x38546e48bdf178a2eb45d48ca904ee39b292ecba30e22488c0d7832105c218e431f90430e3a49746dc4d919a1a2f8438b906717c21c443898cff0e4a1c346bc80f9021636448738fb70e2a1be437b86e9241a18326c8c7171bce45443324be197461c946ae83210e221c4c67f870d1fbe009c6bc80f91e9a1c7c67e810b1bde2e9c89182df094639a491192db23e62f846a487170e2a32b46f390e705a2472c6c88ebd1dd134365d18cff0e4a35e407c8f4d1aba1c4c686924506423ce477584a324464b6c38b871521ce18e4915d22b23e53bae5d183211a1a1c7c3898cfd0e2240447338717035e488c60f8eeb23663efc335871d20e24734946922d24ba36e464f4f399afe343407c8f4d0e3e1c442c991cb0e3a35346f38c651e722e42922cd7f1a1a44b49228f990c9e198460f52459afe44b49228d971a1a362485b8e4d0d0a18e4331865d1b0a1c2a6bcc72519fe357467e87111af24274752870d1a1a49146bf901923523a7c8608e45128e1c4c6fa901113a21c5c388871d005a2efc053825f1c92263c59f886f1236399c82f8e3d0e3e374479192c72442120a808ce6722f93a7e5d187251aba37d4752870d0e2233f46bc8dff227e1c5c38a8e6722fa348631a90e69d4b2e8c84e871d19fa1c443928d791aba1c4c8918ea509464a2c6908dff227e1c5c38a90e70c6a419a690cba31c8a263c48d871119fa427438e802d177e029c12f8e491fd2326c67187251aba1c4c89189471aa6267c67f91a9169e042c690917b21c24a2c75284a305be35e45728ced167e21bc95890c11d3e054438a89a721ce1a1c6158dad0c7235bc7d88f4520be3dfc8ca8f2b1de6248c79f89392596265c7ac8f43259e40444e88f531aae38f46c1501197463a9425190669d3f2e8c392871119fe33f46bc87132246427438e90e125163a94251894715ca263c38b8fa91ae6439a84ecba30e4a1c4467f8cfd1af22b946ae8713131e18fc87387151d0244fc84e90e1216e1c3408592c7128e3ea267fccff0e2a1c943888cfd01ee3a7c38e863f0b26439a67fc7250e2233f407b8e9f0e3a18fc6ae8fad1d023b9c386909d216d3ea672287110e2a415459f886f12361c5c9808f4b251130ae6a9899f1b5a3ca47a089d11bbe470c615899aa3db47245a74b8392361c445c19055134e3d644cb92cb127247b466f503da07a4ac28a0d14118ea44aa617cd4b185d39165d18a009e2f1c348de8f1708aa391261ac7131ef6359c66b9221186941967a492d9132d4bf674085d30d824bf438a512d9c1e472c2c78d4d225939be39291cb1796154c73790650c1133be6ec8d5c97cb042c884870c9f3737647cd4bcd8e4e37646ae4c3589b6121270ece1d1869456635c915897433d047d8509385e6309a799d0851ed545a63289168a1134a64844928b0e3935ae6b58f332126382a8dcd1d31c294a5e25186390cc9433e9328d649ccf46f4733517da37a45f267ac5990b261c74388802d0aa240ec67a8c92989331246c84cf599ea180c8674c3b931e43ec5d18a0112361c446f9886f148e1c7497589a9134e30ec9608d4e9927452c63280f91bea324c64a8e3ca1f744d497f87149e732e8c38b84a32446164c38e8711251637d407c86611f313c8e6768fe91936338c6a9899f1e763cac49e8de313363d1c7948fb11e7e2d3c9588ae50e2a269c97f8ddf19ca4bac6f28d4b1e463ce49678cdf21f646227ccc5ef0bf23e648a88e8118fa4a5a5c8cfbf0bde17fc2fc85570e2e163c2c285990b26402c945802d245a3e64867915120fe02ac6908cc518fa2e440ac8ca91dde2f145c68dc9203e078c178870d1fa246e4813517d9b46121a7a5d1c926092de662f8c7524f13d368a58e12982732ac6cb8c129eb72e8c8075109a37a44aa703cc451c0d49ae81d855124d6183c07c86fd1bea19a25d7cbaf17460c8488486350e22075c0ec84a30c7218fc38e928d20860274945925ca27740ec9354bb7a28a39cc53590e1176e2ebc38f8a73227642ec7ad8a651e9a2de47a5525d85be0bb48338fbf24ba121c38b8d211b6e32bc8be8cbb19963f446568ba1179a2f9418f528ba2964a2c38f50dda0ce121c38b917d21b944268d58fb6a473128c71190671c9945468a891ca9ae718d48334f4b95d23d2a979c07d01d202a2626cc4d18aa35349794c7798ee4a6266bccd71ae53a067408717035648e47d691089cf30b441788e54a2131c9c88486b71cf148e691c872519de313462a8d971a9a1c4c7408717035633147d480f919fe404402f80710e3a478c01687109f531c946778d4d0e263ea438f8cc51b124224805871d245a3db4867901d0e21456e7db90e722b533be2cc8c451b1144e676b8a39200a44e2740ce8119dd35ce3898d731cc633f439d909f1f553a063928e811da1335e3898d731cc6488466b80f921b63d7a768cc4d18aa365c6a687130d8241447688d73212a35247d6915301f2311467f5153989a31546cb8d4d1f521c7c8a98d23204133fe3898fad1f521c7c66290110e3a48b467f4e819d021c42768ccc5189a01b484f8ed0a043313462a8d971a9a41446628c511b12408470d91532016166467e870d0e3a00a46a34e819d02313462a8d971a9a1c4c8288fa90e3e314478780f92042379c70d915319fa33cc386871d021645d2787c7251d0235348d587131f52) (ReplayFast.packedGroup 6 0x9845728cff25d63d4c42a91b525fe355c04b82771e6639cc6c191fb1976147c825870d195a448c8468e789f971c9438991d519fe1c447e5921b0e3a4a2c73290852531424e38982f9212539965d187251aba1c448ea8fcb24361c7438990c11bea399438f922d005a350472685d7258a0c948078fad253e0984777861120863472962ce450e4a2cfc6a085d7258a2d3c95890c11c9a18e482f8c5118a639f47e58d5d0e22475490d871d0e2637d4732871f245a36d487d8dd1246227444c790e1128e21bc48d8ae524e23c8c82a84b91cd53506722898f19da48c44e88725128e246c4378d5d0e2247547e5921b0e3a1c4c8608df51cca1c7c91690fb1a82326c6718d53133e3cec7958db519ca352c491893f18da266c7a38dd119be41947a08fb11e7e379496792cb132e495c67f8b3f251a041c6ca91a91b1246246558d57224a3d4c5c18ecc9b2b2e8c9108711251637d4807929f0476098409892971b2a390c61b91a49ccb2e8c388802d0aa244ec6848e5b192a403c7d682611cca41e290dcd5d1796317c19290cea51b2e8c38990e123aa3f2c91889d11be6495c94680710e4a3574388871d005a374490d8325201e0a0411d8261219e0a9c7db85df1712410c9628de0a43739144c78ced0e4a251c48d8df31fd2326c6718d53133e3cec795886f0e264a3403890fb19ca352c491893f18da266c7a38f291f623cfc3888cdf20ca379496791451eba291c38e91cd167e46a46c48b4f19564ac48928ecb1a9e3834825921b134e4b726a7ce45169e4ac45728a470e3a43ec6f9898f0e26246c3888f2320aa353a946ce450e4a35743898711239a1c346f9898f128e430467f886f258e375c38a82df05c2439c87d8639251a18fc82f8f7f014e1c7452382611d922b946a752579c8a48c44e88fcb23aa1c946ae8713131e43844a390c1167e1c44437891b00da448c085925705be0b84963871521ce485431c863f20be459c8d4913b1e4548c67e587251aba1c4c8ea8df5218233fc388901124961c3438f806d02163f7c0ce92311f5a317c844871d210a4a2c74c4fcb8e4a1c4c8ea8df5218233fc38887172022492c386871f004e01b40858fdf1ef648c47e590851e663e0494c52319c9a48c49268eda9f971c5c3888e991f964a2c8fe871ca46339349388e910c7e459a8eac98f0e264384392894719fe1c4407c80f718be2b9438e928b23aa1c5c7d48f9709f642149388e98a3ab1c4c38880f70e4a03e462f871d2516362467f91d51f2e38e48428c2509b2138c85751d59c8a1c9459f8cff0e263e545a792b12182475431c905f1d2203dc07c913b0e3e1c446ae8c5f0e3a3744916802d15ca263c870894710de246c4e892310e2a269c7bf92eb10aa2f2497f809b225a3ccc2ab91b8a46339144e88725167e33fc3898f95169e4ac486091d50c72417c6ae80f701f244ec38f8c5f0e3a48b4388802d148e2b946c4898f21c2251c437891b20aa44d40a88fdf25d626a43438d6f097249c491890851be632ac65e8d4ea46306ac0a88e9122761c7c6ae8fc30c0e155c32e92312102431479991d317793e5607b80f90e22472484451d59c8a03dc39280f922761c7c38887131aba317c38e8dd1245a4a2c572898f21c2251c67f8b3f10de246c8738fb71c9a1c544d48fa91c62499482a913502a247547ef923b1ae22ecc3868e0d2212274486292eb1f2a47b49584cff8e4a1c4c67f8d7901f238cc6868f4d1f3243027a6cba30e4a35747a687151d0218d467f8d7901f21c4c7198321036a4b6c7348e2322a23c027a6c7250c6a332467f8d7901f23d3438f87131c6633f46ae87110d1a439c5e5900b0b0a1c7480e802d245a37447cc832123ae31946e58d4d239242dc728870d255a32b47598fdea3af0c8407c85f90bde45448eb8cc51bce477463e87171dde0bbc65d92611fa232b46548bef178e37da7ccc6350ca23e643364d0d9c8a251c392871319fe35e407c8e3301ea03a45728d5d131e33f459f871110de246c68690d70e1a009c891810b1fbe438462f82df05c21c745238dbd1bde18e48f98db720be3dfc251814b0302426c4d3908523923f8487d8b4f111240f26f7ce45131e251c48d87250e2633fc6bc80f91c66435c3888d0d0e1a042c6de90571936338c6a9899f1aba3f7c0138f4d0e3e33f46f78ba718be1c7489182e105be33b459f886f21ce3bfc8058c5b0b0a4b0487d8df3134e46546728c2b1b5a248c7d88f45127e337c7958de325963cfc4cd89971bbe3d647a192cf1fa635348e491cb231230646ab8d43212d3f4e392871319fe35e407c8e3321ae319484d86611f3136f667f90e115ca263c67e8715258e3ea284dc7250e2633fc6bc80f91c66475c63290d718be1c7487087111a1a1c340858f4d0e3e251c5728d5d131e33f484d8dbd258e1c5c7d48d7321cd36f63928d5d0e2633fc6bc80f91c663d3438f8c5f0e3a31948eb909b0aae343438681e30e223f7c0138cfd021637bc5d3912305c20b7c38a90e71d2218e48f98d731b7a2ef47bf81cd0386121c6c286e11e423f4a84dc71121362e42719c711251638cc8d850d797461c946ae83210e221c4c86b8cff1a1a1c347ef80271af203e47a6871f19fa042c6f78ba7172e448c17082df01ea03a45f08d91258e1c5492e90e72016164c055871d16de078c85287290472))) (q (q (ReplayFast.packedGroup 6 0x18fc8738715036a39a48d94cff97461c948058d5d219e0c8467f8711005a48ac38b8dff1bfa06bc177922301f23e5489d871f245a37447008cbb2086439c7db915b0e2a38c46e9815120ea35c46564cbb974639143928d5d219e48ac38b82ef064233fc3888dff1f2a402c6fe80f922761c7c4c78ced1ba248b45a781af1cd22b9491189d12516251c59f886f1646246c12e809d0136392465d88551fd23c6c6728c9b1a96338c4918d53127e337c636899f2596266c79d89971e8e41947958f411bca3ec49678f3f1b9a439c31c863f0c6a35dc7bf92e71e5a3b5c8028f531aae487c4d390031eae33445db8ca9239a3c8472c521f8e2e0544963921f1e43488479084889b9b1c540a88dcd258d48ae5d187110e4a357486783212516402c67f922b1afa4a648738fb71a121c54718871f227e06d48bf8dd11f2a026c6dc8dd3207d4a66388928b0c6a419a915cba30e4a402c6ae90cf0642128c96d871521ce18e431a922a9afb2e8c3928d5d219e0c8467f8711251635f407c9299210a38e476e900b1a421c5491c92da9a431c94388928b2016439c31a90669afb2e8c392900b1aba433c89f8d7d1a421c52805c7251aba433c67f900b06421c442c9858f0b0a33d438e871f005a4a2c91690e9094631246e58c75239217e474c87171b0e410c3324c499746164c38e8711064233d438f8dd1245a4a2c01685850b1e402c62487171bfe06bc17780f91f2a3f0c700907f1c4a3f445d2815b02d605a40558bc11952374c80f8cad1f8a2f9c6e24bc197822f1c5e2831f17ba2e32874cba30642488c8748e990e2d433e3898cff219e443c925871f0e4a35748ea8bcb2342164c38e85850b1e4384572900b167e1c449459241211248b46e88e3918ee27448e485f9220a472c5a78f091fc64ac47b98655228619942508df51d6e03a407a8947187624c44978e0d028204f415f9154a28718e432f91429ee71c9459f90cf221e1c4467f908923922d3c9588d5d23aa164c38e924b0e3e48b4805858f0b0a46849208dd1251638e488285f913a24384572866d0c72417c7bf89471875443e8ea80f90bfe37d4334871301f21c948ea90cf221e1c3467f91a10c9e37d460f51a18c6a194433685ff0bf21c44844871297971c948ea85930e3a16142c7900b19fe1c5c5e586350ca219b42ff85f923412f2e38b871324831c449458d7d01f23a62867d1d520161c9407b90cf0e2e490431a8d7d0e254906867871701ee4754805929f0cda19443898d7d8e2235f46fa90110e19433e3928d5d064a03dc867924117961c72920cba30e4a357419280f703aa490494f92971c8632243898f731a321c326b9c6631ae5441638a871703560544882923b1c4947563928cff1aba1c448ea8df51f9631d48ed8ef91f521c7431f92791ab24a3c8738fad0cae195438a8ee71e2d3ea65d18e451f9631d43928d5d0e2647546fa898f19da251c8608b3f0e2221bc48d802d1f5235f405380a90e1a01c4808871713a2415c82a91351d4605440d59269230e34e497992af01064acc5c9832521263894754814d0296326c5a78dc31aa630bc9738ae524f22df4958899f127e31b46aa8a471d163cec4cd8f2b1e8e419469d8f291bca3ec496791451eba4b744d490e71ade18e438f8ca121b1415e72287251aba1c4c8ea8df521821c447d48d7d0e1a40444e8802d014e01c47e5898f19da43844a38cff167e21bc48d8715134e415c8738deb193618e431f8f2b19c6417c615893d1f62378c79f899b1bbe37949678e3d1ba23dfc486892312724b2c4cb922f15ca46a48da9288a45f0c942fb9233245e346271ec72521821c54873863923aa37d471e871e9f5339147e58ef90e4a35748ea8df5131e43844a390c1167e21bc48d825d04be09847248ae523523fa45a78c9b2562338c6a9899f1f523d0c38f8a71194215446848e5b21a2325432b89d120be470449e8de313363d1c7948fb121b21c544d3904ca1b31c4c3888ea302a206ac8498fdf1d521c3479090d89f532b943898711251647546fa898f21c2251c86087171f52419c8734f439c8a1c4438987251aba374459f91d504c246a45a792b11f9631d493c8ae504be09747248df5131e43844a390c110de246c7a18d652126448c4e88d6f0e2a26a482a913502a24bac82f8e0d0c7240ca6b7cba31c8a263c6768725128e246c7f48c9b19c6354c4cf89d11e763cac3888d5d0e26076c0a5814d1ba2291c01690e1218233fc43790e70d0e18e46b7905f1efe465449e8ef31246378c6f2893913364b3c9658f47132e3ca47d88f3f210e1c348da89a7226a05446728e251d524b9c5be8f2d1dae40147a98d571ce647ec74580c30182478a8dace4525d63d648da92ff1ea63ccc6ab9274a10f39145238711005a1c4c4c78cff10de246c036810b1fbe421c8bd92c7134e4bac7ac885725fe3d4c03f8f331aae39cc6c191fb0a3e429474551238e261c449458fcb18ea47546fa8cff1f56137c2434f439c8a1c4438987251aba374448d825f04ba39247f48c9b19c6263c4a3926503563edc38a89a70c723dfc615905f1f623d0c4e89011033a3f7c3864f439c8a246c12f825d1c9221bc77981ab134e263c38a872524ca35bc8ca892312724b2c4cb8f591e864b3c7f48c9b19c6354c4cf8ced1b5a3d147958f3f0e221c4c6ae8dd1148e) (ReplayFast.packedGroup 6 0x3c7430386090e3e29cc5a787151352421470785d72562415463d8df325663fa4687893d121a35444918c6d127226846d68f450e26263c0a8899b1bbe2e8479f8e45123637cc7f4890d124632f48708ae5251648b47ef89471d32449496589d11d1e265c96892e71eb245149028f5d23064b728c5d18b1c5338a4867518ba31631cc303913b2392182470785d70bba42ce33686510c9e46ac92f92870e1a46f485b90b3195e199464784a117ea411c7d050b38e1a42cc1998e2aa31703e46fa86649c5316646228e2923163eda714cb3f0aae31142cc8fb71c5238c4932878d123635cc38a89a90e26263c1908e972292154c740905502a233b438f8b4f0e3a4acc68d91bb0d0a4ac46e88d0f127a395c8e7899f05e236b47a28e6d1f8642047b591d31f8e2fcc89b8ea89f8f1c7c389871d1ba2395c1688fc719e63e5a736ce450e3e0b442ab8ae51b96421477b8df31d32274475492a717e6251c79f8e6d1bc63d9c4cd8ddf25a1462e8c5866ca37724c449791bb209604fc6b990cf1d2e3c742cc871f0e2a2de40d581510e3a37446bb8cad0c7235c47188fb6a09724c4497847b08d611c409f91bb2096164c31f85531ab24a3c32a8e11094611fc2508df50902323c33b80f9189a18242ee8f6523ce407c7f7870d186645ca825c71d209606bc1908e05220a1c7c67a913aa20b46ac6e88e030ce235da825d1bb126224bc09f871d203e050409e904b1c0e1c7c6e88cad220a35846fa51058e3a24c4497904b1c0e1c7c6e891c31aee19dc6478c910c7231142cc847b0cd619942aa8dd123562dcc943928b245a3a6c5fa83e907b23ee43439105196d412e38e91ab126224bc2389287209603e46fa91eb1aee38446e88e5b0e3d47ae8f5870ca09746ac943870d1cc21c7401690e1237624c4497813f203e412c67a85850e3e37449168b8d1aee32b40fb8be7195237e46629297216e3bca825cb3f1c8a37645a792b123564a1c386871d005a21bc8dd8931125e04fc80f8a471236263c67691c313a211f44a38d8922761c7c6e8922d1aee42b46568c7f0cee4acc8258db517d6354c7f48ce5133e24349738f3b1246355496c8d3b127e31b44cb899b1e923d1c9688ba1228a3d7496e89a71cae37e42518c1e9de746ac38987111cc24a1c2a9871d0aa21c7c2aa854b0bf23bcc6e88bb3126224bc6bb8c91191e4a2c7e1846b1f422fd483b8c212395398673087129de72f343884bb38e2246ac943886f184f2cfc38e87130e3e48b43888dd10b0a163c38689471a9f376488489d11a9d3c7e59f87130e2246ac943870d10de1a1c870891b131e33b42a9871d0aa229cc38f8ae51f72362474886350c72198c82f89471bb245f45e68cf1169e27446e8922d133e4ac47bf8f3b256624f46f1899b1e8e4a9c79f8f1f184e2ecc6e190bb1fd23bcc4869205124624e496589971eb240144d38ed71d8234d47964c279c8a274438989470c7218d482f8e910e221c74016886f1236263c8d58cfb184e4bac12e89a71f8a2e2497981ab02a23db45e181f103f203d47128ea9170e3c0a78fce450e221c74016886f0e26246c17882f319f6309c975825d134e3f1472981f71e3d4a0e38e802b2506096c5de8bbb23ed3cae703912d0b32438c6108da71c573fec7d04c27984e1c4a80bcc6b202d31366268e2aa1033a048405159a2b21c9a792cfe91e493d167228f451e553cee7228f3b1e5535166a28c9a9fd33fa464d4ba19c8a2e82953ce45254d4b8672292e0a5a339149684dd7a356375a70ecc4d1c39481672292049e1b1c2c34b866aa43344b43308c129ae735cc90c8f0d0e2e37d486091a92296419c68451a9974635cc8d481d517e24a7c94b4bf19aba35cc5f88d0b1aca352490c8f0d0e2e341c98286b918063022683cd7324323c3438b8d5d17e243048d48df520221c343898d651a92341c38e863f1c76430438b901b24ee30b2683c71f05021c44085802b1a0e2f5c08b8ea11b89300e6019304a3531c4c59f8d5d1ae62fc468591a9169e4ac48678e0724322de478687171bea4304808870d231e251c794ce4521c22b9438b91c319e235444e7891b21563fa464d8ce3127a378c4d08f3b1e5626a46d68f291f623cfc3889055121a248c49c92cb133a377c6f292cf228a3d744c792071856355c8758a3b18452fc68679219231e1c52786d0cf1e1a463c38a52198b32433a8c7c4cd231d341e38f87110216341c11d802b243232b41688bf11ca9360e8708d829a0f341c16f8bd91b7d35ce07b8d72a43348643884d73a19e3c746b94e6fa5163a626b9ce45174626a46ae8947131e246c388871520aa4acc7408713219e381c38f859901f22cfc6b98cfd18d631ec5b991cf21d61c3473782df05c2330c085871d238a392496392731fd21c5c4e78c9b2386243449e89231bc6266c6ef8de5259e30ac96d81b5175e0bb472684a30d1618e486e4d7381f235cc7a58c5f0e393d2e389928b0e2130ae72289a912361c4438a9055256630ac7d88d53133e33b46d68f451e563cfc38b92071e96355c8c44d739aba433c07c92131c7242146b987150e261c4476e907f0e2e429c0a881ab094638947df8f629ae71c5474090cf2426421407c8e391aba1c4c703871f0b321c446298e6f0e3a37443428fb7245a44146b991dea19f1c4c3928d5d219e0c848058cff0e3a)) (q (ReplayFast.packedGroup 6 0x26747a392a71e7e263c4cb8f4925a238648a28d149c331c4c8c58717064a0c843928715135240c49038d572312154c70c8eb90c12314c61286fb0dd62f9484a8e62a28b1c448c589cf0e2e3a5c38f91c3128e33c46a8891b21563fa4671893d1bc6268479d82d305a242b4486892312724b2c4ce8f47254e3cfc4c789971e924b448a28f5d0e4a1c4c1928321060a2d3c95890e115ca3c8c31f871d1cae269c91692071aae28ec8c491131b06041c7cf4e578c7e1c7431c87130e220b4c1688e57251600b48c984a323b140c681887129e531c448c589cf12361c5c8558fe919c6470c49e8de312724b2c4ce89a91bbe4b4438e87150e26263c7948c2b0e1a2f542519010a31f16648c7871516f21c448c58717188a3edc34291090e263ca43864e39a466135471c4cd79a92335c7bd819d1b9d3c8e17f91ab1ae61c926d3c5991b4d3ca659f8f2898572cfc6154e45967e39147914ba3974644f28c4cb3f2311394e5d181d8a0f72e8c83d5269974649a296dcba325b54c0672293009aaf39146ab52b1967e4ac289fcba3227d36a65d18da8a04b2e8c8124ef197463bc278ecba31b5138a65d181da99eb2e8c0ec51439746075a8c5c72523160c9407b8d7323564a1c6fa9143253e19928a1c70d237a4a7c8a186689b4f1a1c2668da6a317462c67a8e291ae6433c78e87150cc6154c38e85510e3e394c18082ff05f23bdc38981ab0c7218d46e890dc9ca7433c78e87150e2630c47294cf59746462c2a9871d0e2633d4945904b0c6a18e432e86630d2e03e42f98dff1b0a1c2a7dcc687099a3ee2825d18b0aa21c7c2a9871d0e26374482591ab0aaa246c8dd802d19ea4a1c916928b1cc23a4431a86390cba198c34b86a51bb236247fd8cfd17ea488492f8dd71cc636dc6658159195a2f9c7298fc50e2a028478f4bf58e1a2fd47d08d8d091230dc6578ca718823c3267ad18b0aa21c7c67a8fdd1cc30bbc1908c269fbb3f7438a91bb0d0e3ee4266886f1cc13f765d18cf52356462c2a8871f1fba37647018c551cc249a404f886e9cc32cfc5d18e4519ea37645a792b1231615442a98ffb128e246c389904b0e3e1c746e8922d2376362467e8c5521c24a2c8d59287131e15542a58ae51cc21c544d49055035644d47298fdd02a249a49759221012627445fa8e271c6238e424284dd1ad539868c5855319ea1c4c82591ab250e154438f871d1ba243849168e611a9e37647fd891b2376362467e870d251615543438fb9099a33b472984b924423a6c5fa91a706ce3fdc7fc914f20c24c1c8578d31232234cc63f9010a29f1c346258c5d229e1832676cb3f1c8a46ec3438fb9099a462c2a98cf50e26412c8d592870aa21c7c38e8dd121c248b47308d4f1bb22d3c958898f128e33c44cf891b1b1233f43868ced14e62b944d38dad1e8a31ec625867722123dfc4e892a725d63cfc42b8cfb096e370c85d90f11da649443354c7b8d0e251c87085530e3a4a2c2a8906118f6274427d91911ccd33f67228b3f21c246ac943870d0e3a1c4c945898f19fa31ac6319071216e35fc762886f1b6a365c4a38dd924421c54791848513a213849424c55a316154c25191ab250e1c3438e87132516399a63dce45167e36d47914cf5a31603e42a98df523564a1c386871d0e264a2c733ce671d1946ee2cc918b0bfe46ec17783210aa21c7c8678c27a356376470051bb8b32462c2f78ad910de17fc3c990cf235615447308713250e46ec613518ba31616642c98585219e1c748d586a3250e1c4c3868cf5251631ec62a8d7f23b63e5485951dba3b63f8c71c4c7b8b32433c351912d01f237d4332518b9236462c31a863f0c721c7463d91ab0e2631cc437928b250e251c6278ba3167e3914386898f20be2b948708e0f01f231d48ed8ef91bfe37d476f860f1c8640445a785d30bb6175c6cb8c8308aa274495890b7198231847d08cb91939313e7228b3f18f6263c8c586390c6a417c3898c73128e33c44cf91ab250e1c344378ced1646246c6278c5318aa44946bf8beb1be635147478f251d96338c4918f2d1aaa4b6449e8c6d1dae26744cb90051e8e41f49708f451742451479f8f5d1c0a377438a89a920aa45e469f8d5719a239cc97a8d3d169e3e567ca8ede9c0b2e8c0d783211bfe38147ca86071b96361a6eecba318f646ac943870d1afe1c4c6ee8dff24d63e54701871e9bbb31ec4c7918b0c7218d482f863f18e6251c678899f19da246c8d59287224a3514671893d10de31546278beb18a637cc792892318da3b2c6aa92d9133a3d1c7a28e8f20fa2e8479f89971e5a3b5c80292e11cc2377481d8c929bbb391459f90e1189e314c6f98c5517d644944a38713131e1c7448d871f1ba248b47bf8ddd1ea2355c6a780f91bea3b7c7218cbf2311353e59f8c53189e1c344a38d4e98e72cfc7228c7b0e26263c676918b0d4a1a5c8d5863f148e1c7431c863520be246c5728c451c0e2dcc3038c730c121c7c84291c91c0637445a78d31256219fc8708e0f0bae176c7fe8df31fd2338c687893d133e430c7378f7f250e274448689470e1a449479d89231bc6405c7478939133634bc97392cb1e8e41f45188f2d132e4a9c9688d3b2271430e8d58b73188a1c5472990c324421c348de8f2b22c531ee59f918b0c7e291c38e86390c6a417c48d90cf1ae6311470383212292) (ReplayFast.packedGroup 6 0x1c4c3928ef10e2a1c4462290cf23564a1c3869159204a462c38b91bd1eb6128c8088c870d1a424427d915d2196390a848d02506423114867902521223ac48d5871123161c5c61a8f5b09464a1c38690110c6a342477887150d1a32148de90271f7e120c33591b30cca11a4838901523d2194c2aa929f1c723eac07c8fb31c163b7c5fe8bf71a2d42467ad84a30e2240948c58717188a433c8d592870e1a404431a8d090e3e3bc438a868d190a46f48ac8771204e42447df84830cd6199423483211ace41c48f486530aaa35b471c8fb31b9e41447058bfd17ee0f446c58c6122813d6e388902523161c5c62290cf23564a1c38691bd1de21c548ac8f5b18f2424483d832101f230d472991091c263524661871f184e0b4491282ed19923bd471750918d0e13ec848864f1f4d424684890f51c22432a63cd025188a3d6c572871123161c5c86791ab250e1c348de8ef10e2a21bc8ac891b18f248840868107090a11b46d1847519921a346568f9b25fa40a427d8e111c6e1c0c2eb90b69f3746ac83d832105d603e47cd502989f640a263cd1bd2356359c8388e3718f241ec19080f9202931e638b8c7909f645a271bc717131e46ac71b86d1230a36c45a783211b964ac47cb84fb0d7e03e48e08df4a04b31148124ef1988a40943888ef1094641543928c45219e46ac81892870e1a45648c587172022321c6428cc90c6a342438f9295230a3c7407c9233227e40a278ec711231631148678ef10e2e41548d5903109461c94943870d2022332478e86351a121c7c94a8eb11d0242648444ef1a0aa1c9478e8711188a433c8d592870e1a456477892db1ca632cc38b8d4919de442461a8c53189616148b78d1d20c141563928f1d15ca1c4482a8c45219e46ac943870d131e21bc8ac891b21c2399c07c89471bb233bc8de8b4f23160c8495887172602442434384fb18a6312c2c285d7225a418480391911e29399e78e8e670e4a2b9448d871120aa311443790cf23564a1c386898f24d241ec7148d4917722d3c9588df5a1c2251c6fa91bd2602457434386692197432c3814e678e4a3c743888c45219e46ac943870d0946073476f91bd0e4e462c38b90110c6a399a78ec725188a433c8d5871101ee3c7419291771c5233bc2518fdb21fa310a78ecc4501ee1c9438890cf23564a1c38691591e3a2e8c25187171aea45f2677c72719de1c428acd1591aba456439386710e4945668ac8c7f0e223a5c8c58325219e1c5c6d491ab09464a1c808870ca2b31c448ac918b188a40928acc7110e2e456474b90cf23564a1c38691bd191e322c64891c30aa647f46fa849d01f244ac2c186090baa1764634906b186614ea8e1c7110e2e456474b90cf23564a1c38691bd139e470c48d90ab1fd2338c6878d51131e267c79d8c8b10de24f46638c7f0e3a1c9433886772022251c7938de301f2266c8958de71c263d1c62985850e3e4a9c80c922d1e7e48d41908ddf1a26391434784b920c246448ef52359d2e128c38890cf0e4a394c6139235063a4862848cc8708da42428a0d1bd228131163928e97188a2f343884fdb9aba3f6c6ba90db25213a5e74b871723161c4274bce970e1a492c19083250e4a4bf46228c6b1ae63c8c8de91d12212484c871908518a636c471b8c1324324572925cc451d2e1c346358d731e46492c6c091d09d2f1c446b992869b03360438f4d738e4a46ac388891b21563fa46b9894706420c9474b9149169e16646d392b116f21c548c790550c6a24344918f28a427372c9094ddfa316273c38a89a920aa377c48692d112463862791cf230e22462c38b9145215a1c946b98b73186a4b947348cf31f6a3f3c6b6924301f237d47bc4cf3a28a42b467984a31e3933ce79190ad228a1c946b992e519e61c448c5871709064a4464886351d1933ce38e87110e2633cc8de914b09021c3438f8c310056078c16882d30476398c7e08ba7203e4332734c71d0e26462c38b8d49246639a48a18cf5248630c407580fb0296375c7318b8b1f0a38e426a8cf3237a452c7e1870d0e3e1b5401581e305a208ec6d98fc1179e2e9c80f92829f0b1c74243902719e6452c386871f0056078c168823b1f823e145d38b7b1d4e4a52972c711228a3c8c5b9918b0e2e4b9462e8d491c7239a42434c5da5ca3c8c8a287251ae630d43888b73231631742438fb5094634746468f9698bb4b9438891451e462dcc8c5871718ba347491f4c5d988a1c448c58717228a1c947918d73186a373c9728b73215a3e5c62e90391d564a1c74a8c08a5cb3c8c38891bd250e1c3261ac7110e26462c38b8c3525ca427a856c725215a1c448a28d730e263c8c703871f23161c5c60e92171c020c74734914318624162856c7112316273c8a28d73131e251c48d871721563fa467191c3127a378c4cd8e070e3e0b4c16890ad121a248c49c92cb132e3d249688cf11aa2267c79d8f47254e3cfc3898f230ee235b460e8c4521923ee438a89a92062481c6ab9217231238748d98c2519ae39a290bcc450ce61b5490b9060a1931c448c590c91cae1c52864c6350c721c5c27d90c9191233e28a2c91b0e22462c38b90ab1fd2338c4e78f230e4a3a5c182871f188a166416882d3128e42b48e18cf1121a24f46a889231bc624e44d092cb1e76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x18002100200000000101021000000000001010000000000021100100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x18002100200000000101021000000000001010000000000021100100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x18002100200000000101021000000000001010000000000021100100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 56, 60, 65, 112, 120, 168, 173, 180, 188, 225, 236, 241, 255, 256] 0x18002100200000000101021000000000001010000000000021100100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 32 ≠ false
    have hv : Q7.OrbitH7.ext p d 32 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 60 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 118 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 127 ≠ false
    have hv : Q7.OrbitH7.ext p d 127 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
