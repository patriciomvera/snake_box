import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c648c7)) (.fork (leaf 0xbe16c2781f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1942682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x19222424809)) (.fork (leaf 0x1d22a453889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de37c6784f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2844e81d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xea1cc32835) (leaf 0x114621440))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17e2ec5b8b3)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a23346288d)) (.fork (leaf 0xe61ac31843) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16a2744a893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61d439853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc59833) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635469893)) (.fork (leaf 0xe21a432829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc778bf)) (.fork (leaf 0x14227c4e891) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1d239c638a7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x11b806)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e3346588b)) (.fork (leaf 0xd619c32863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b44682d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234467891)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x129822))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea39471865)) (.fork (leaf 0xfe1dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ea3cc728e3)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de344678c7)) (.fork (leaf 0xda1a432845) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61ec39853) (leaf 0x134838))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea35462895)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x109147) (leaf 0x6a054)) (.fork (leaf 0x1c629c51883) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x12622c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc05792f0)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1be17c2781f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1d632c5586b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc35867) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762b45582b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ce1a433847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d639c71863)) (.fork (leaf 0xf21dc33857) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1da3ac668cb)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1b432863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e2644b893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xee1cc31833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e635c69893)) (.fork (leaf 0x102169) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7)) (.fork (leaf 0x1422744c821) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de39c53867)) (.fork (leaf 0x102a03) (leaf 0x126645274))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbc5712e0)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 3 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d636c678cb)) (.fork (leaf 0xe619431843) (leaf 0x123816))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14224446889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10a16f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x620bc1682b)) (.fork (leaf 0x1762d459893) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e234466851)) (.fork (leaf 0xf21a433865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e43b869) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb355f2bc)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c4784f)) (.fork (leaf 0xda19422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22644a889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023846f8d1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1b435865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19224444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc3d802fe)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1be17c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3582f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xda1341680d)) (.fork (leaf 0x1762b4558a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee1bc34867) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x115623444))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1ea3946a8c5)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1a23344684d)) (.fork (leaf 0x107163) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61dc39863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62ec59893) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21e434865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023f460881)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb956b236)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b63346588b)) (.fork (leaf 0x1c619c32863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x11518f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1de1bc2782f) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xea1941a825)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233464851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x138840))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb155b2b4)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be3446788f)) (.fork (leaf 0x1ca1a432845) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e638c69873)) (.fork (leaf 0x1722644b889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1e61cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd212423809) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c72869)) (.fork (leaf 0x18624c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11e88c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842c851) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x10f18d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1101d9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c66851)) (.fork (leaf 0x1ce19c31827) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e2844f897) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca1d432863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61cc31853) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2dc53897) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ea35469895)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x5702e)) (.fork (leaf 0x1822844e821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11d80a)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d636c6588b)) (.fork (leaf 0xd619c31823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a625449883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021c434851) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xde14427847) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62d459893) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021e434859) (leaf 0x1398c2))) (.fork (.fork (leaf 0x104159) (leaf 0xb5563234)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de37c678c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12789e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21d439865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1722dc5a899) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21b43284d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239454869)) (.fork (leaf 0x11e23445883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11f88e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac658ab)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba1340e80d)) (.fork (leaf 0x1722c454889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a2544681d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21d432835) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1ba354668c5)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3446688d)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xee19c2b847)) (.fork (leaf 0x1e62dc59893) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21a432849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f89d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ce38c53867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb8569236)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d6334658c3)) (.fork (leaf 0xce19431843) (leaf 0x122894))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e23b4758ad)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xda19416825)) (.fork (leaf 0x1da2b44682d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c2344668c9)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1be2844f81f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da3a472865)) (.fork (leaf 0xee19c2b837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc738e3)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c6384f)) (.fork (leaf 0xea1a432825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc71873)) (.fork (leaf 0x114197) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61cc31853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x79072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0x18622c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc157b2f4)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 4 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b232462889)) (.fork (leaf 0x1021842e851) (leaf 0x121812))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2744680d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1bc33863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1dc39867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1de3ac678cb)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca1b432863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023c4768d1)) (.fork (leaf 0x16e27c4c897) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6789f)) (.fork (leaf 0xee1cc29833) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x20238440861)) (.fork (leaf 0x1ee2e45b897) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x4e01c)) (.fork (leaf 0x1c22844e891) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x10817b) (leaf 0x13b846))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xbd5732e4)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d633c6588b)) (.fork (leaf 0xe61ac33863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a228448889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021c437869) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x720dc1a833)) (.fork (leaf 0x1762d459833) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219c32829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239c718c7)) (.fork (leaf 0x1021e43a869) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb4561234)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ca1b432825) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22844c889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023846c8a1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee37c6b897)) (.fork (leaf 0xda1ac3282d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c64869)) (.fork (leaf 0x19226444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xc4d82302)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19231c62889)) (.fork (leaf 0x1be17c2b81f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1d638c6586b)) (.fork (leaf 0x19a2744888d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1a433827) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1a233c668cb)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1da3344684d)) (.fork (leaf 0xea1a432863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3746689d)) (.fork (leaf 0xf61dc39833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2e45a835) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21a432829) (leaf 0x12c828))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x5)) (.fork (leaf 0x1822844e899) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1de39c638a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x125643484))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xba56d236)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b633c658c3)) (.fork (leaf 0xd619431843) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14224447889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x10116f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xde19c17827)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c234466851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da39462865)) (.fork (leaf 0x106a0b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb255d2b8)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de3446788f)) (.fork (leaf 0xea1b432845) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23a473869)) (.fork (leaf 0x13224444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc357f23c)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b633c668cb)) (.fork (leaf 0x10218428821) (leaf 0xce595242))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c698cb)) (.fork (leaf 0xde1ac2782f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c64851)) (.fork (leaf 0xee19c23827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e63ac71863)) (.fork (leaf 0xee1cc33837) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1d239c728e3)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ca19431825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61ec39863) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x5d03a)) (.fork (leaf 0x15629451883) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xbf57723a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19a32c4684d)) (.fork (leaf 0xe619c31823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2644a893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10960b414))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x20230440841)) (.fork (leaf 0x1762dc59893) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a433849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021e42c839) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb6565234)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be33c6384f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17a2844e88d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d439865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17a2ec5a8b3)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1b43284d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x15229c52889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xc6d8623e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13a2444688b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1b42682d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a452889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1be33c4784f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17a2744a88d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da374688cd)) (.fork (leaf 0xe61ac31823) (leaf 0x124898))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2744a893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xde19c27847)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635469853)) (.fork (leaf 0x1d21c434865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822844f89d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xb7d68236)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b6334658c3)) (.fork (leaf 0xe619c32863) (leaf 0x122814))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19e27c4780f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b634c6585b)) (.fork (leaf 0xde19c2782f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7a0d416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c48851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1de3ac738e3)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ca1b434865) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc59873)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61ec39833) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023e440879)) (.fork (leaf 0x16e29c4b837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ec35863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x73066)) (.fork (leaf 0x1c62ac51883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14622c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc0d7a2f2)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a232462889)) (.fork (leaf 0x10aa13) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15a2744680d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646a859)) (.fork (leaf 0xde1ac3384f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62b45588b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ce1a433827) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21dc2b837) (leaf 0x11762744c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1be36c678cb)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda19431845) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2644b893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61dc39863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e636c698c3)) (.fork (leaf 0x104169) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x87)) (.fork (leaf 0x1822844e891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xbcd722e2)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe619431823) (leaf 0x123896))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a224446889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x107607262))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233448851)) (.fork (leaf 0xd219c32849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43b839) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11a804)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ca1b432845) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722844c889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x2023846f8a1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c63897)) (.fork (leaf 0xda1ac3284d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11620c05803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a473869)) (.fork (leaf 0x15226444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc4581300)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce33c63847)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1d638c658ab)) (.fork (leaf 0x19a2344580d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646a859)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1a433847) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1de39c678c7)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da3346284d)) (.fork (leaf 0xda1a432863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf61dc39853) (leaf 0x133836))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762cc49833) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d21a432849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c460881)) (.fork (leaf 0x14227c48821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [93, 73, 25] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d63346588b)) (.fork (leaf 0xe61ac32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac728ad)) (.fork (leaf 0x12223c46889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2d459893) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c234466891)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeadce252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb1d5c2b6)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3446784f)) (.fork (leaf 0x1ca1a432825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e634c59873)) (.fork (leaf 0x1b22644b889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1141df)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18628c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc2d7e23c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19e334658c3)) (.fork (leaf 0x1021842c821) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e2444788b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x10614b) (leaf 0xee15c1b817)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be2844f897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xee1cc33857) (leaf 0x13783e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1be36c6b8d3)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xca18c22825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61cc31833) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2dc53837) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x5b036)) (.fork (leaf 0x1c22844e821) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x11d88a)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d636c6584b)) (.fork (leaf 0xe619c31843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da394668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021c428831) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762dc598a3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae35469893)) (.fork (leaf 0xe21a433829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x110a1f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021e434839) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb5d64234)) (leaf 0x17a2ec4e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be33c6388f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744a88d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21d439835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21b43282d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de3b4758ab)) (.fork (leaf 0x15623445883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc658523e)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce35c638c3)) (.fork (leaf 0xbe15c2781f) (leaf 0x120810))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19a2744688b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3584f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1a433863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2744681d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d432835) (leaf 0x11562326a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1da394668c5)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3446684d)) (.fork (leaf 0x103163) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1aa25449815) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e635469893)) (.fork (leaf 0xf21a432829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4e821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xb8d6a236)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d636c668cb)) (.fork (leaf 0xce19431823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x11318f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239462865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb0d5a2b2)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de37c688cf)) (.fork (leaf 0xd219422825) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1422644b889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61cc31833) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x14624c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11e80c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b234464889)) (.fork (leaf 0x1021842e821) (leaf 0x121892))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1de1bc35867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d62ec5588b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1a233c66891)) (.fork (leaf 0x1ce19c31847) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e639c71863)) (.fork (leaf 0xfe1dc39857) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea19431845) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61dc39833) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd219c32863)) (.fork (leaf 0x16e2cc53897) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d61b435863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x4f01e)) (.fork (leaf 0x14227448821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021f43d86d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xbdd742e6)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d636c658c3)) (.fork (leaf 0xd619c31843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021c436851) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e4748b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021e43a859) (leaf 0x139842))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb4d62234)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ca19422825) (leaf 0x12781e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22e44c889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13583a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee37c6b857)) (.fork (leaf 0xda1ac2682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239c54869)) (.fork (leaf 0x1922a444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11f80e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b232463889)) (.fork (leaf 0xfe17c2781f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1d638c5586b)) (.fork (leaf 0x19a2b44888d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d639c718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1ba36c668cb)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1a432863) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023c4778ed)) (.fork (leaf 0x1aa2744a815) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbe16c2b853)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x85)) (.fork (leaf 0x1c22844e899) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1de39c63867)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xbbd702de)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0xd619431823) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1a224447889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x108a0f) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1762d4598a3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e234466891)) (.fork (leaf 0xe21a433865) (leaf 0x12a824))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da39452865)) (.fork (leaf 0x1021e43b875) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3446784f)) (.fork (leaf 0x1ca1d436865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21b435865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15224444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc357f2fc)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d633c668cb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xced96242))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e27c4788b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be36c6985b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1422741081d)) (.fork (leaf 0x1da2f45688d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234467891)) (.fork (leaf 0x1ce19c23827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da39471865)) (.fork (leaf 0xee1cc2b837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1da3ac728e3)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be344678c7)) (.fork (leaf 0xea1b434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0xf61cc29833) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1d239434865)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3746a895)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x105147) (leaf 0x6704e)) (.fork (leaf 0x16629451883) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xbfd782ee)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da344668c5)) (.fork (leaf 0x1c61cc33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2644a893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61dc3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xda19426845)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433829) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4e899) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb6d66234)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1de37c6788f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1422744681d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d439835) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b43282d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x15222414809)) (.fork (leaf 0x1722a453889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1962ac45883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc758723e)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a7457844bf95aa1ed434544bd9316287218ec98b063912ee467827483b7076c56c44b992be24a2255c893112a2bc2253cae503f6129a254cadf110e2e34442448595aa1ed424244a78b0215ca252c8d304e9128e40f8a168943209c50b434f869e2b7a24ec2a90b7d125e2b78ae4892b206c248c7ed10a1121656a89410d1511de56c816d0a2a0baa23aca8714dd11ce0ea8ad888e322245c5888c88db29cc572446b912e224413d4469884615da232c68f15a9118e2ce856a88bb240c22e438187020e0c12d445d920e09ea21fc69315a910e608a811704f110de2cf80a904b910a645b88bb04e910761be837b04b5106e4458ade883302ac12e85530b56265c5364301916a0c02208c4010822105e45a892a882b0d541ad827888073dac7bd42ed85da370a1fac2ed1b810fc61768dbe87ab0bb46de43c585da36ea157c2af19b10f0e1578cd687770abc66a43b9855e334a1dbc2af19a10ade15b8cca87230adc664438f856e331a1c6c2b719890e1615b8cc2858f0b1c656437f858e32aa1b8c2c719510dbe1638ca6868b0b1c652434180163272172c2e518950cee1728c48866f0b94623433585ca311215dc2bb18550b6616c8c1a86630b6460c42db85b6303215ac2db18150ac65fe82b1056a2fba196c2b117d50c96569862485bb2b4416e4321924e2e4c495431d953e0c6e40489d286332b5c0558303880e041a180c95712490bfe1bb825a85ef2b7c28982f585aa0d1a179c27f0c8a230431d42f182162b5a177cdd51bae0b5e40582d715bd0bb66db80011b710bae0e88ad8805f2b5c083802f02190ba65228ad900c22b7a173c999133609d216fcc23184a0b363278ae0858f32841418ca2856f32fc660816f95b205ba159ccaf164e32c2157cccd051a333a156cc8d1916318458f8c628017313c00582e305ca321c1568c3b1896316c00582e50576321c1568c8918de31c46308c6318ae31241738c38855b31e463b8c31163230ca005c2e905d60b9462682e3187e0b7c61782d918420b3415782b3056e0b1c156800b1ef23ddc5d8400b80162efa156c2ad17990b1e1638bd6856f0adc5f242b385662fd2157c2af18090b361668c1285d7313c62f42e985ca0b8c15d8c7318ea31846318c4f18b6312c61e82e79856308c5898c2485630ac45ec827d17b50ac61588bdc85cb31041438c4285c70aec16f8c2c85770b8c17282bb056a0ac45ff8c0117f22fb45f78be917ba072c5ed42e585b6303a171c2d918390b7e16f82db059a304216fc2d9183d0b6e603800318110b6660a827f182d0b3615782bb18050abe15982af17e50ace15b82b317c50ade16382b717a90b1e16382cd1eee3dd45d742cd80162ef2163c2ad17950aee15782b517e10abe15982af17c10ace15b82b317a50ade15b82bb1eea3dcc5d642bb80162eea15bc2ad17910ad615782b117bd0abe15982af17a10ace15982b51ee63dc45d542b580162ee2159c2ad178d0ac61578bcf05620acc7b78f6d174d0ace0058bb485630ab45e142af855e0ac47b88f6f17510ac60058bb6855f2f14156cad11781002e5668bb2801300245b3800a855700245b2800a855300245b1800a854f00245b0800a852f00245aa800a800f002459e800a800b00145808006851b001457f8006850f001457e80068007001457d80068003000457c80028507000457b800284ff000457a800284fb0004579800284f72b4c5678aec84f32b445668aea84eb2b3c5698ae884b72b345688ae684b32b0c00542559566002a127cab1001508e6557800a846f294c0054229949e002a113c973001508964b7800a8447205c00342218fb6000a10dc7d50015085e380800684231b7c001420f8dba000a106c671000d082e3338006841318cc00341f58c62001a0f9c62d000d07c6315800683df17f400141e98bf6000a0e5c5f90005072600385ef0009071e00385ed0009070600185eb000106d600185e90001066600185e70001061600185e50001060e00185e30001060600185e1000105fe2ed800882fb16f4004417b8b7200220bcc5b7001105de2d9800882eb16c400441738b5e00220b8c53b0011059629b800882bf14d40044147883a00220a2c41b0011050e20c800882831054004413f85ea001209ec2f3000904ee1788004825f0bbc002410585da001207fc2eb000903f6174800481e70b9c00240f185ca0012075c2e30009039e15b800081c70ad400040df8566000206cc2b10001035e157800081ab0ab400040c385560002060c185000902fe0c18004817b060400240bb82fe001205cc179000902de0bb8004816b051c00040b3827e0002058c0c3000902b60608004812f02fc0024095817a0012043c0bb0009021605c8004810702dc0024081816a001203fc0b3000901f6058800480f3021c0004077810a000203ac081000101ce03f800080e301f4000406f80f20012036c077000901ae03a800480d301cc002406780e20012025c06f000900fe0368004806301ac002402f80d20012016c067000900ae0188000805300bc000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2b72391c79d15b91c864758ae08573000415c4663815e2b4c331471f91d22b8214bc29712ed11c62388ade8e37223c56f47198506052220fc297083d1c4613f808881eb03d456a40f781ee2b5207dc0fb15a900ce13e803283af075c56c453d851a061a153c2a70a79074e0e98ad880f7000c03d46e585061b921a4c34915bd1c2e1558abc86a30d4456f4347868e2b7a383ca7315c91c160048ac48e0729b4572470194ea2b9237fca7115c91bf65378ae48213042456b4107820e2b5a2b6c56d15c91bee13f863a8d771aec56b46f38f4a2b7235bc6b715ad1bc63cf8adc86e31e6c56e43378012177a16dc371066e325464b8c8d19160ab43788337192a0ab46458c8d192e1b1c63c8c7d18ce313c16d46f195aa047463b8c7d18ce313c16d4337866e1bc43798337189e0b6c6348c51066a19a416f8331056a19d41968be7160e2fa2379c33718c6319c62782da8de331846338c4f05b516de56e87b50b6d1bbe49e83208ddb2b94550873f0c551bae06980d104b51ba656a87b10c9a1192371c925171e24aa370cad902c2077c0ed46df95ae0a7c02d81068dbb10bc12d410d821a2b5a36dca1b1722284a33ac67517f5160e2c18f3e8db3160c79e4337866e320a16fc2df184d19a63348c348dab28fc50d46d381560a7c12e46019426285c2c588450c011b3e1188b2904691b363fc88ec8d7b3c645238f1a8d73055c060823286bb38a41ae8e2a8d6b0a1c32589150cf11abe6b0877d1ac51a8e73c89091cf51a4e152840d0d660422348c02f04f11a3e41d830f124d1a266ce82a51b351a1e6b78d711ac2358c6aa8b3b1a991a1671488991c55188e4858af080c7018c3118ad68caf11ac32b827a83b3076456c4683950629f4578446388c62b92340c51d031a13b233fc70b0e2609d2152cadd0cfe0a9456c467f8f9a2b5a288c51115c919de01b81a8869b0d3456f43418e2a1c5c13a42e3885613cc23d42c784fa180215dc81f1452216205ac0b501ce096a15bc8c1117a09d2088cad705e22c5c08842b39c520db471542af92522e5c492400b856619dc15782b705b232f4163800b189e0aec62b8341055a31aa005c341055a0b8c6378c850016327a33bc66d19cd0ace67c8cf70cee0acc674467785b232e41c883c306ff19b467242d986fe19dc19b8c8505b20b8c638467799360cdc6408c7718f232646468b2119150cde16c8c6d189e0b6e1588c5285b30ac415d8c5885630cdc33b867f05b20b6c33a82b08cff0b7c61446778cd230da33ac6770cea2b5c5fb862317f119de56f8ad917f201945fb467597ee018c5fc46739b52001c6d540059bc600146f246719be220ec6f9466f8cde2b5c757840d1d5919be75684091d5d16be7878a331e21160e2d78f3b0b063ce22d7c5af15c90cee7ad82ab1eb90b967b180091ec90b8e15d8c5d05ca19a41718c3a85770cec33782df057519be3348c3885bf308c16f8ad501263092336ccdb15ba1c6466e466b95b2078c02a84728cd330c40578c3283ab388c71b8e391c5238ac70e8b4d1c25012656a8615159a01220e8c8291282181c42840b795b2074405b81d48ccf18444a084ee8cc30a1c13c465f95ca22fc30746578fe6216232ac947128a2bc2327c9f513b9191e30286008c73231c321863a8c6f1a64232463582de02bc3b1825c8c672b843198b9911d518ce4718ae08c631794317c0a304f118b673c8e7b12262b82315cae514da2e6453942ff86e60bfa312c07d010208ba30ec0b1012a08ba2b8c57115c918665728a9f131629b2079c39901e60e7a181cad7148a0ba41818ade8c2f260c4c282748c2707dc0fc825a8c1f2a144bd8a748c171a4456a45ff831a17f60a981df035d17ee1368153046917e60fc80888bef20bc41a827480c7018c56c45f589ea10b423d45f3896612d413c44418886110412d45f195be0d341a88b0d08122b5a2f7c8a9116609ea2f6cae10ff224e445f8a850bd117ae57088e9171223aa2f4c8e515c1179e13682648bcb097413180b90bc709bc13c45e19de627a477a45dd921e245413d45db942626422ebc22f162208ca2e8c95112ba2bc2278c59f09e116fe36c86db15e116f6321868a8b772b6456f852d0a3a13e41a381d101e216e605b8278894b235425245b795ba1c243a3879c8b6b208c13a45b191a616c22d9cf410b563d0a2d8c823124d16be79c8f3b15122b822d6cadd0f8e1cfc3d045a98f6a1e722d3c825133228522d0cb2b03ad16564f589ef15e1164625d8a6c8b17263c4c6827486970d2c56f457b9a2a34aa2b3cd6104e6358a2b2c6c30d8a145a2afc95f126115563f688ea821f043c56b455191da2b82261ca970985152e2c282328a8f2b640ed8b2d08e5150e79182a71e4915067798ef513ea27dc13d453f95ae0a7c088453b82222b5a085cad7162a042a29cce4d1cc114de75c82971d7514967a285248a6b16042b745338f422b72296cadf0a3a0d2a154c2a91e9d14961548f4c8a3f278c4f08af08813259c2048ade8a2f2a6c54a8af08a27209c42845118aea2cdc2b5450d95361f2c562450b93aa2e944ec45078e1e286a282c1fb0ae113f656c847309f214a45188827097913e656c851d08e512de77984b71de913c60fd857689df21445c6884e85533d241548f4a89cb28c440f870f142d13463a4874704e912ee46884ba8987) (ReplayFast.packedGroup 6 0x334067825a91431fec570426184c22cac131489f948222765118a1c835706ac59281b091371d24384860909a12256572859f0a2118de56a86430c6e1432449c37116ee1ca2447c607058d02ce2fc861304b602cc116488d85261ca2445c26d02c2211a444c19104b5221e1fe80cb07c51c26386870904e9182630482c6910b05340b487188bf30ddc06685f8910705340c48718910309bc05182608fc31bac3f0487995aa192435f846490eb25f44bf827490e31fbc39c486d8fda18fa40bc97d102d21ae2cf85ab0e05219612d86130291218e4f289e704f51946328863a859b0b3456a4861854a1ca242dc1e30082192a423c2651636099a2d0cad90b4211ca417c70f1456287a40cc305019e00e240bc7f10c7d1b7621686dc902b1f143d5874a902700dc067818b0065204616982b8901f05540d7480d95ca167c2b5880b840e081412d480395ca16040ff856c90030a941b847ff8f8a1ea439447f7831e0dc214dc29b0e511fd60b38718887710f421d825a8fd714040ac87e5834e2cc40d447e383be078c13c47e187fa0f8a2fcc0a9011e17e22d6c2930b591f7e02081e303591e1e5728a8513021bf201cc039032e00ca3bec315062e096a100c201029a08b23bdce891cda393c72c477795c224e42f447759da63b921eacec91d4a0f523b9ce551cdd1dc672a8e688edf38bc7224005800a38623b6ce031c3119ce7018e1e85df19cc177476b9ace35ea3b4cd671b011d9e69d8d508d1334ec6ab43b7876e34aa338cced1a0d19b66768d008c53189c3be8e928c4f0f143bd8e80878b0f143bb8e6a878b0f143ba8e56878b0e343b98e46871b0cc43448e30866300143388e1a800b0014198838d078a3732002c0051c090cc631383310ee2364a313c5d30ede35f22e9c5af0eda35a22d7c5830ed6354a2c1c5830ed234f22c1c3b70ece34b21dbc3450cda345a1a2c345076e340a1a2c385068a33ba297c40912d1134e4b686288827293431342e188260b82026c4130099112629784488807174c26942b185621e1a16fc2b118fa0b7c2d78c92870b0ac41c2840318fd150e2a185828f07150c3c1477f8efe1e0a3eecef11e011f6e7778f008fb33bc477f47d79dde3bfa3eacecf1dbd1f467678edc8f9b3a741fa47c99cee3a323ddce751d191ede73b8e8a8f4b39d474547a39c9a398a3d0ce251c751e7e7138e3a8f3b389c71e47958776383a176cd8705d91e4e6c482ec8f23357c6b9478f9abe35d23c6cd331a8d1e2e69a8d488017002c6914789801634823c3cc7d07090ac63c382b118a91e1e6288c6885cb3d4c17243c39ea20b921c8cf531ead0dfe7a88f5685b30b64685432d85b23422005c2d90016343216dc32d19e10b663c3837f07860e4416d82d919751e1e1968cf48f0b0cb467942e59eaa0b92154cf470551160e79b85828f073cd42c146d99e661b623c0cf310db1150e78685428eff3c2c2a146759e1219d2337cf070ce919a6782866887eb3aac1fa43f19d520fc229bcea70a6e19bc75945378a6e3afa3bece7d0ef7399c3bbce530eeb390c3b9ce2d0d13385c338c0051c010eee6e983ba877337441dc438f9b9e0e3a177cdcb071900161e28671000a37241778dd8800b00146f346718ce237d2176cd9905d90dbe6cb836e866b365419a46739b220cc21e2c771078a19cc6c786891b3d19ce3398dac8ee335e43b7cd650edb353c3b5cd390ed334a43b3cd130cdb33fc1dbc34519d50e1664882de868b16bc33683b7070a32cc64783448cdb19b466f45af98f6100e6288c64856b2fa415a433b97ce0ad2172c40305ca0cec7b042e585ca3da2201c4030b5e0cec7af45af85ca3d9a2a1c5431e4216bc78b45438a863caa33ac6751e3e16bc78a46758a863ca2334c6691e3a16bc78946698a863c9a1fac3f50cde3ada1fac5371d850fc61f8866f1d690fc629b8ec087ab0f543378eb087ab14dc75e43bb87760f541778de087ab00146f743bb8ce237f21dcc3b907760bbc6ef43bb800a37b21dcc6711bf50e3e1c783b905de37721dcc0051bd50e3e3388df8871b0e341c782ef1bb50e3e0028de8871b19c46fb42ed85da0e343448da6871b19cc6da436f87ea0dbc3448da486df19cc6d9433587e20cd43448da2866b19cc6d8433187aa0cc43448da0866319cc6d7432d865a0eec16d8cb7071d0cb63368ce285bf0b7c1dc838d06de32d216fc66d19c10ad619a866905be0cc415a832d0ce91d5e0228ad4881b3a8c750893f15c11026204840d15ad191e33f85f704ea187c3234149850606540b381488c4739e473d862d0c45193e3ff864e8c7f000441688050fc918ee13f863f0c750aae1558abc811309fc04780888eab0a0c213814f02911d4e3cd8adc8c7309fc31c475184fe02a404445f984fe17e2307c60f15c9179e0b085e68b7b16f456a450d84fe18ea004c0090a191d3e15287d08bbf0e7c5a283a08a331cc417943ff8a3200241ff85cb0bbd1d361d18b1707391a3656a868d16e210fa33cc0ff027a11fa0c3c28d096a058c0ef8155030d192e0d58b23035915ce32582870f22244433c456f95ca15cc5a9856e8217042c087474b8f3e2b72062c28701891d0e2b98ae48ad715ac57245758aea2b923a0c0070fb11ce600087e48e6f221456f45d98556176207cc0f915a91a2e3458ad48e6b1a3456a47298f42))) (q (ReplayFast.packedGroup 6 0xdac56f4aed95ae101c030810e95d7230c5704ae995ba20dc41c8ae704ea1cec3914ae7906e0d02571ca510b6b20a42da4adb812e08ba3a1cae50ada2d443a14ad395ba1f0c3d6872895a31c544c78a12959f257c49e8930959b207c5198a1c959706c458481ae959304743688ad48637291418d40f981f22b5246bc42911ad2b1e57088c30ddd04c646e8131026e17ca562c13b04f1021e116808704652b0e6aa8d6a93fb2b5463189fc83ab07544d84ac1807a078c0d943b1950e0ec255fc3b115c12af617388370e71178e13685e295772b942ce81fb0add232646488cd04e92ae641b88c9124d2ade466865d0df50bde56f82fd05ed2ad656f834d16820d2a4dbc8bf136d2ace30282c6956310244af802e955f2b544a086110e692a9645f8aa3927a249a54ec93d15c1299e053871093eb132c13c89f514cd2a664f78ed88b6316c4493882909a12a5e049822e9513041c58e810895070e7c5a0839c8b7306bc03385b894fb04bc13c48fb900e23ea539c0610a59293e055839e89f32b64527806f95be2b6402c851d069601bc27c4a7180ae042a536c0ab15ad0b363d8864d0d15024e04982cc94d71ccc5438a76948f291c56c4a698e7e2a8453b400380060ebc13c455595c224e42aa4a67800609ea532cae10fe22a142a84a61900e1ce252dcad900aa0a740ed4a5795b2075c58581d894ab0534529c28f045929464a08926949f01842dd4a4d82a211ea525c82310e129265188a1e82cb050c0b28aee8cd719ac56b4a4780aa0a7c175448595aa18442424a4180d6012c0d64a3b8e520a940ed4a3981560422515c2f100fe041a505ca0b005e03cc13c4a1995be1a1471942238ff228a442c8209044609ea507caa10e05282e56b811501420432502c0ab0731280e4a0892880cb04fc13c406380ca018c56f4a01858211e24ffc097010a08aa4fec2ad070a25b463b49258e1a247630f860891bf0a3413d46bd8d7a249216dc33b19fa2b64674891705b6341468c47cd8d7a237a206c40d0f990f5648e840d07a919a635e86688a6f103429b478586761e12177c8e705dd0e3e473838e8773239c1dc479591ce1e52196c33b065927e619d82da85b30cec16c43318676239c15a8330800b0ad419d88e7000916be19d82b50b5d0f1615a88e706760f121c6c2b50676239c1c68e448ba70ad419d85d31af50ede19d82b5076d0d1619d82b506890e1619d82b507090ab619d82b50559160e19d82b50b06355a3c6c00b0f191e2e005878a8eff1af43bf45438d7a150a3c1c6bd0f0519d635e86748cdf1af433747d5923a1f523e8c91d0fa10fc620683f087eb103474f83f493e3247476549ef923a3b324a6c94d0e151fee3fd8ae093d705ac38c49e985a60e62033c1a900ce06ba4f3c5671add2796204895f12b62b7c16a839881f70d6420f8aee81f303ec58180f893c7201447549e1918a231c13a49df95ae032c08649d18752273e0828278939b010c14787ea928f283c39143b1927a251a1d4c3a907622bba282cae50b3e14124e2cc8d0d8e322a4e1c5a502da097a4e0c2b5067633f41db435986ae0d6457749bd92ae24c24ddc0930bd126de49c892681ef2b5407b8b1101f526d604889b384de08d24d8ce1515be38dc71c89af86ba38744d6cdff1c0d26ae7198e3506ba37fc3b649a78d7a3bb449087dd0f0619bc4d2c2a90f0214944c349a3948a274c402899d13430d04509499d9036208413a467f946219fa4cdc40912be0d1a4cbc51d0a52209c4c4ca2914391e262f882d680170cec3c4800b122e33ea005c32d0015247676289911d8d0cee657815b19610ad615a891d15aa185419d48e791ce2b824c3cf5905c922be4578ae092ef196437d4975806e13d44b9c1590351014e02980350065203e0ef880e92e32a844c58a7692df10244ad83a28fcf1f9c3fe873892db323408e8c8a92d30b541fc83a280bb01744b14967930229da4b1c0370065252e36186c515e122ce4598ad4928f19342f44051806a014401948a58a0205643f5847b007622924a2c51509d923fe51488fe927f215c42c8615146606a2286c6590a1924ee51682aa926700ec019492f817e09e215dc2bb10b1026e1b182788117026c04549259dda1f7446f89219df63bf425b8ee11dcd1fa63f4873885bf161c2ec41ed9a1e07b468842b19cda3a0a156c2b1055a0b7a48ec33b008a0ad248dce071c39246607c804b01e9245e68781e71a21244673c83b51cf5242613c87e3007a06aa483ced51dcd240e56b80ab020d240604885f291ff28cc47748fd9a6e34fa47dc2d7074523e60ac822c91ef16042bb48f5821e03cc21c48f3933223aa2eece790bba39ea478c83f0bd10a9e27d82a691df056424048ed94622852106c551041a17a2475c7ed0e7123a6188830b04b5239e6e287fb1b8d237625888dc85772db442b41398ff20aea099cc8d191604cc09c827891cb39c4743408b81161c42471c05f102519fe33f8a1491c33bac77d48df8efe19bc154878106fe14941e148dd895e2bba46dca3110a523664298b8510a9235e32286fa919f190437d420994521fe4428820910b122ce30686c10c1522be22e827b0fe61c82455c4f50d0122a63088a3b10a1229e32d86fa8f7b2b544a4861115aa19343de868a914b0afc12d48a38da6033c0b789d2819f16940b686d2819b) (q (ReplayFast.packedGroup 6 0x28cc50a4c1b9452260450a4c19827e030413c4ac5815a01b45624405880a0cda60bc0bf017606c260ac7f917b52d5e57288bf16ad304e7098af31c291e2e6048d310f1530466ad868694e729cc56f443f9462141a142c46516d610fa140c285050209e2607c18f15b130360a787f498172b8445a893d0e3d302669281fd1a4d279e6a68d5913cd2f8657283750b3e15ae5728be10ad52ca62418b2908fd301e0948108980b178c3674bd992922f62313ce830c4d300e2d1833698030afc3754be38b3e2f8a444ca991dd520b6416883304e9064e0c9888897ff1dac1774bfd87422c6c1d14ac39a6e159c69f8ac297f716041194bf982b22fd25fbc42b0b0223ba5fac28f13692fce2cf86d2829305440a44345989e2b5c63b89c5068927f62f18266870b313c1c289fc978f35046aa8bc697e324e45f7c2b7124d2fb64f88e2091df13d44774beb904a20ac13a4be9812608b25f3c25b17cb02a41cc4be3885617341ba88f697c32d642b84bdf8e5e1cc413a4bdd88561e421c2c385055a271463c4bdb95c224e42a84bd98c0e215a5c0c4d115b91b9638a86e4921f1fec1d843e587ca2e0246fc3af121e237a502c5a51409239e05085de8eaf0cd46b58d7e80d701ac01881088eab02f413c4627963e3b5229bc857127e1d5a1d8c3b115c10cee5e7827882d705ac3aa42b5975614dc19d88e7056a189c74b433597560cd21ddcbab07750bbe5d582ee86df2eac1b7479397561e4a176cbab05d90cc65d58330800b2eac002438d97560e3253cca7912952f5e4a0893091bf237c13c42c5858a0ae25eac98b0e37291450e46bd873e0e7420482d70e35178677086291dd61af43ee8ed50f9a3b442f08efa97a7034c02d803292df107424b4077881225bc5e78ac480eb01d403b825c97a3094412186ce80f301d403c8398979f0e8c0418398979b2b544a486110d15075671181d488eb2b9445f847497972b9446587028113080c1be80a701112f260ab84b50901261e72c8e730f9210343eb877f0552261c29287810cde3bec7758a99168a3a1c3bd86a31cc923f66b786870d5e23f20b9c17502e612024cfca33133e264423d4bc78ace35aa2bfc57f0bb12f1649c881d12591dd677b8ef90bc23b443ba4ba79de63bd44fb8ba6978738a471582b301352f061368232977f08cc117829301261a2a5dec27104d62bba29dc09f0a752eee4138939124d2ee671485ef1c552ede56f852300c20d1a5dac827136d2ece5198827142925c63968970860320c41804bb18a462b7a5d7cae517061c0a5d6c0ab07fa0e625b8cae513022dc25d5cd8d0526362a16cc2d919fa34125d4ce411c7e230c5704ba79de627d477a45298a522b7c52246cb95be0b241d1813b069d1b2636486cb04f52e8644c836315bd0f9e022828f03610f8e1f183ed07ce2bba5cecadf00c210041a34b1583ca07845774b138c861bea03ecb13162a01f40624b79943a2de45094b9995ae0ff40174b9599d219c468c8d1b122e33ec3364aa3856e2a8a5c9caeb15462b82554caa90e092e3e556859b13a52e363f682b70e712e2e7418e850d4639943b84b898b0a11e25c2c2e905d52e0e45f8ae08c43188430f834697030fa45774b7b8126182a5bbcad50c921afc3054b71917e2dc25b9c58913dd2dc654289ee96771f1c1b8479195ca16043a1478f8f221e3c6b08d631ab2353459d4b6d927222fc4984b698022005c17f82cf07f20e62593c40912be0e641678ade93df2b9437e8b830e011f5671488b11c551a4656b82ff07fa03cc34847d1964e2b921fac3f50fa90e3e1fa87d0866b0cd41c7432d865a347216cc2d91a3d1f564f787d48c5327bc76d43d58a6e39fc74b43bb87aa239c15a833b0c510ee61dc88e70776384257dc3b91c1927c61dc8e0a8a6f14dc4f843f19d360fc2294c52915b116ee03785ba933306d457d48d78332235a450c1c1133217dc4508738966f22fc5354ac7836a2cda4f1c375158d0176064805c9037206c4f148f3904a23ca4d4c7fb135205642c4847a96cf1fb457047ff8ffe2b72537c7310c8a1bea442c1891109205640a8adc90db2b94542897b14dd0c2645e886c80730c2401c496380b6258a466c8cd114d27d626689f48c7b1cac31e86530df5224e4498adc902f22f440b46718f0a19c25b2c93d12552d8e56b809f02192ade3958ab696c320e441b827496bf2a7c3804b5b8ff228a44284b57950e1bfa5aac7330df92d3e3068856969b2a145724b4b82b208aa5a2ce9907e12d0e4c8898b0ad92d0602f8032967b260454287009673262c5724b37830a22dc4038afa965f2a443854b278ada1c44585c4310866096a301c603058d2ade3228ab6882f24f420b48a98ff222a2087cad7021a2c2c087440d881a1f424b1c0c90316258a586caf706d62bba031c06315b114ee56b810d161a14ea03ec07d010208c2590c979148a20ba58fc9f11d2a14da58ec7b515f92c6601080190bc6027c130468f92721a3a58bc1230d8e2b5a58ac095016208c2589c085012e08c2584cad508ca2da43054b078e7a1cec13a41338042007c6468c8b0266048c56a89c515ad2b6e0428ada960b2bac190893915c12c063e38ad695ff2b741498afd8de22e04391436b9c520dac7154afb8c2e2be63f8873895ef38ac714836715eb1a1456f4af39c522d34715436b9132) (ReplayFast.packedGroup 6 0x24f42fe8067035e06a40de8c9b0fda0c245c6853705ae1ef40438233045a09e460c8363074201c41a746998b3e2f842bf869911d20cf45f2469985221c5c4138375194a1a62653c2cf05710cee38b88270bfa019c0d781bd19360c245c686cb05ae0cea652c309171a0b5c47d8c9f069e309e0a18aee8d330a4c38b8ad50682134413f86430c72223412d8c37050a1a64613457f8b3e2c3c1ba83f90bfa019c0d7857f037a06e421b88e89947029c56b4ca18d8e107a04ec3a9013a0e8264fc58d02f60e8a64ec717160e326c152888c80e301c447447bd95aa1ec43de4c9b8e2e2c1c1a0827f1626143412d80af15ae034c083435786ae2c5264cc03b064e32541a7827f05ae1ce41a04c9792f226222bfc57f039a0a7c4408ad704f230ec365457f8c6231ac36580ab18762b5a263c2910afd13162c684c7098a05ec2b58279073e25c431248f7961623da64ac58102b21404585847a992714a460788271499324628089a4987b0344053810691c30e3c1f887d7153223843e64a4d9426285c2ed8979141b28cc4d2490181c6184a417c4cb099a09e226fc4df15be20c456a8529149220bc572898b17aa284c44f8acd145a303c0ac8add0e2e0d0454884d10c86254431585170f5a30dc14281a904362232417cadf14920ff44188529105e262c61d8a1313122b3456c89a515ba10cc21883410dd609fc58580ab0dbd20be1ba85810a09195e235865689c325e4522898889bf2b7c56a8c3b15ad13565728b0b0f2103de07b8ad5007a240407c43939cb639b47278b8a871b2afc56a84db09aa137c27084dd187a2b6428e8adf19222b6428e8adf127220c456e851b0a1230f455f8ad509b6135426f84dd0a52321c37a882f141a2a441ba840912be2b5c065838d053a04644ef8111014e016c526851104b60e4c15c4c91927220c44d287f914522a44493840912be2b5c1f58851008a192c0de81bf1901323e4af8a9081930284087403980b6032401c4c8984ea187c1634c8793161bd2642c7b3127529264c6881a8deb1c3c52446e78dce1bd43724c83840a30324b8ca8712e132060558a88941b28344934a4d8b022932548c939104e24c2546ca91151a2bc232dc65b14dd31fe1ae8dfe94d7262c54f8a6a98eb1db43b743e38fda29821c6c37507fa0e341f14c4583e209ea61ec4db09aa2b944c58c7d03fa2b9456e87490e8e31fc5728c7515ba1d1c3a48abf13162d5456a828f09b613542708beb188a2ca45d5815917f21c0403381af187a16ac05f827901fa04fc6408b6d12be2b7c28e8ad899032b5c1fe80ab073531fe49c8b61124d31f65728bab0df931d656e8ae513161c3c2948c7498f72a2456b4b5595ca2a1c5aa4c759462209c50f4c73911618c2638c09f04f131be54a8700910f054438c47fd96c22a923f4c7fd0fd10fae1ba83eb110d292640f8a4898cf1cf46334c6d95ba1c3c3914b9386ea2e4a417c979105d07d60fa846498d703cc2f2493380b628a440f893298d324f43454c678cba2c4a33ac6750f0524ce49980330c2a31964a487f910a1317e321865b0df53176488827918b739e41d78e7a989f28a440f8a1e935707fc62749659c2a2b7c7048e1d13551c164b287048af322d42bc4c598ba224c2001ce791cf6244400185dc8a1b190c2864c578ff217a262ac8050e71183e2d5859f0c1d02f614987b501790a066b082811ac5314e5b0861b92b624c2301c61b0682180c13a4c518dee09ea627c14d0e3131361ba85108caf23643068656975705645d54c3b90622b3a61ac0a3073527ce584860b0c2a06a2403c8b9100e23ca027c035009d0016002876e93db27b44f98af0986330d413a4c098c0e1a2a5d4c61f111d2afe5d48adc8fe31fc455f47759dc23b9c3ba47818f0214925b2c8b512b62d925d5c589150a11ea3dec64d0f7a30dc0d44ba9986222fc61d498785261c8a03cc2b900f2096a2d9c5b3130d17862d985e0856b2ea46048c4f05690eee5d48c4f18120eea4d3c5b3134d27066048c4f13811f362d987cc8edf2ea43b747a397521e8a29ccba90a7100166278c09000916be6278c090b5d0f165d48c09189e2eac1e245d3989e30242e943b7989e30241db42ad989e0ab22bdcc090af5160e6048c4f0b051e36604878c801730240058d331a910aa62d982a88a4b16cc2924c4b97523922624cc091a61311e6048d2e98832ea47254c3b89b6135426f84dd188e30c40ac84db09aa31040fe87470e922fac5f18c4508f630ec56c4c478dde2b7c3408ad8987716243a4874717d61cfc0fe84d509c214a44c5851d0e022b7c2d5881b0682134461d888f1462187c56b86d3015606e4130821f035d311629489811452287c1a08ad90a3a206c56f4c4189b6135426e898b1882310e2c485810df9310623d886d06ea13c261fc28903c206ba61ec98b153e1c04307858908f530ee3a387490bee30e61a08a1e986f252430a868a8af320c42bc4c358b161be44e94c338c3e1cda618cae509b613742cf84a6985f20244ee404f809e00ca616c93d124d30ae04f81089853053c38c4c2797a62b5a612c03b17a526960ac858108f515e649e89bc871b2b942bc857502ea120a198cc091752313c198876f18260e323c1c5b30f06269205ec153159602f41194c23874e09e23c3cae5117e1e1a610c7690669307e4c586ec983b)))) (q (q (ReplayFast.packedGroup 6 0x303c4138a4c817f2b7c0178529017e156405f883b12720f744934559907616043f389390ab20dd418588f71322262c5a18803109523de0ac85810a7e2c2c2fc48df83fe212e101825a8fcf20ec1888939124d02fe56f802f0a5202fc413893902b22b6458787e70ab20dd42fc8581161614fc653898b1006096a2acc827124d0f3e04080b1150502fe0178add15be2b6458787e7051e14a44138939192e2b44526871702b216041e780bf1322162c13f892706ea329c12d8c82817f1c5c4138a1d0a7e28cc2ac8b0b00ce06bc05f827f05ae2e341a043cf88120f3c49647e79026209c49c89268fab01140218850817f11ec23c8549017d1cae39589768fa31cac179478b814e0e6232bc9490cad1da639e850c8ecf0a4c14244e1903e138237bcb3504bd1b260fb869982ce1b4a31bc82f1de918be39f83708bcb1bac5334231845e2c8c11845e18af635022eacae513161b6c38b886d192e209426845cf8db615fe4cf8a168a7f262450e8a3308f514de130853581e6178a298c2d713a514ae2bd876689bf38a471587d5115a2bc2267ce791cf624441d144bd983e2b92224c669088f1b6429244458b3e23da20cce091c39057e2c48a87046611e40af8bbc8747245446f43898ece2ffa1b3ce33189639621b1c23d047e0e6219dce2906c638aa19cc96518950cd65428c568667145c53b42e195be0b241aa834e817f02fc032407195323cbc03842dd87460e7c164862e82f735fc19a4147811a1c42032c3a3179e01920a2c0a90ea203cc046827882870b3c1cc402f805e2b544138c2c80e33bac77d866f0f0501361198b73108d012656f826f0bc61054164834e805f2b5449e852900e20f841e783d702fe2b744138a9115a2325c0ac802f0b8629342c08c0f0e2e2b6402481fb0a52209c2c083d7009a28cc50e84bd1322125c2cf404d8a52209c5268ad90a1e2c3c38b8c0f192e16042e1815915a22b540bf83d7079e0f741f089a5187e11e44c88549086610c4199804d05ae2e3413a827f0c862c2c0198c3705260cec2bf404d869e0e6461d8ad70155012656f8c3b14922b5c13a827f0c860e244d2847d1466140427d84bd0a5614c4170804d0b3e125c0fe81ff162602bc087839901e60e7c16b80ad02f6051416e833915de004455886910512012460b402f904e2b7403883d7079e0f8456a852915ca262c25e8a1315b21bb45198717005e2b740388ae513161bb441385291426303c25e8a2d144628cc5aa8ad515b2325c0ac8ad102fe0f3c1ee893d161e050c0fe8b3503ee1bf463e862b10d6310c53d8a9b028e0a441b385cf000217542248444805f2b7c61d8a4915ae1344055829f18fa21ac01786df073203cc48085e4880704b4577433986722b521c4cad716160d0e05586de86730a940de829d111a2bbc0d8812d0c2a182a199c3390746327c613432f9322262c29a409d813a2b92038cad5127a33a44fc82d90f1631246308385172a311c6a2878f0a523c0c26f83f900e22b94796898b15ba2d543768d371a9a279c2b38ac30f2636141b783b915b233f42878b0f122e19b42bd87670ed20cd457d882713122a445688a13143a3b4460787171466288c5168159065e31841c28ce90cda245c2bd87670ace3b84732834305f60ccc70a8dff1c5238843d08d771c0e38dc3b58e1d18820bbc71987a30eda312c3b78e5f072639c43e4877b071e0fc42f08a991dd61f743e68efb1de63bd44fb84cd00060f547278770865f050c0fe8b3503ee1bf463e862b10d6310c53d8a9b08f2051c1498367071200041848b8d0dc2111416b89bf088e0d3c20184c5027a133c13c817b1869051e56a81af045606f40dc809304be27cc055894b15ad050e38b8c0f15aa2b94548882715b22c3c293850f13160fe449e841905260a441b38309171a0e2437082d702b230fc37683f90a6e2d5456a8ae507f224f42c985ab163621ac577870109a2162453d830908f20d3c09e83650286051c2f183a1045e0f64049853f065e119229bc34f098a18c41af813d17122bba20cc159187e2c3c293850f15ca262c37681af00ce06f40dc884704e2178c164853715ca262c3768c3b14922b5c268841918f914de1a7813d06be050423c44c583c601a4325438995ca2b5414f81bd15ae192c4b08615013a1a321b3c2930e2e2b944c58ad509a20d0437e862b111a2184321863914f62a6c31b8465015e0d5e2df8108865f25844a541418b0e2bba04ec565129629ec38040718a520dd4413858100e228cc50e899109e101c62948add104e325c5268ad109be2b6464989a5132228740fd8159187e160423c89a5086210cc4c88b0f0a4e143c1ba83f915aa1a640ac8c3f0b0211e44d284310866264438b8827161e149c2878ad506ea0fe449e852900e2056461f858108f2269421884331322209c1ba83f905f6216c42584c507ca1f8456b8c3b19321fac325832f05220d5a038c07105260a4464e87ed06122e343f382d7193e2bbc0a088e906220f041ef8333013a0d9c4c88581155a154c29b8ad50c2a30dc34680930fa2299c1c48ca115ad14de32587e3074e132c1d0841f13b602bc05386f715ae1b243e388790d76311434643678ae20e642d68ca282830fe41a7813d07f20d9c0a1814110ae0e843f0861515ae192c3e387e30e521c9c31240718e2e209c5878ad507f2) (q (ReplayFast.packedGroup 6 0x2c2c47482b90f2e30dc5e98a1915ad12c657286191316201c183c74906821b6a161c3b315aa25243d8864d059a1ba461b8607058626444c6858b17be09fc467865b015e2b5c430848d080223a408481070e4604a406986eb060e2a2459142c38f622b441d986db07c628346078bdf04fe233c32d80af15ae12c459242b98b02056456a81fb0c8609fc5898c5f015e2b5c200829f020e1b8408480d315122c2c3fa8adb04b60ae416182790fc6012c094876703552c96430840117a61b840848ab115122c2c094848d04f2096c591c2c305712c6e1498722860f303c1a086e118be2ac413c4147860e2c6a04cc099028d174e0c5818904b50bbe2e982ee958f2b1c1a04b1b83163092579c7b90f5a147a31bc6371de52ac656b8b1718552ab64188a1295130e0c1c08b0b0919299e6b58c208a7f14fc5e342cd859a2b52427c8571722213a52dc581161615b2526c59f18e528664ad8a9091f3160447c4a0d97d60f8c13a47bf929228b43df49f5961626924f7c57b0d111efe3df8b2e93d32a0438049ab904e256c49848f1927a314a292c66f0a490ac615883f09087210c47849a7835e2c0c0d642db85b6311a4b2ce35189525363e384c691ef0b5c0de48eb8872043a29fc53f1ad5224651687bf1299204e646812919151b664138981131114962a1866905521b641c8852505c9050620381408bb30664551448389062c9423e43ed95ae02ac24a806307d911ae3e2872887db2b7c1cc8a0b05ae0a34235841a853313fc2be83ed05321762408c433161623a4409480d8e4e2cea3f9c18918191e6e3d8872289630c4425888e88ed7078c03d44038fe6224442b412b8256100a3b4c71506822fac475474d8b161b6a330caad154215aa313c69f0c1515ae57283750ad517561468bc28b67252c142455991ee2b5a29fc6af1a990f6e1ed82ee89933bcc77a8541099a132c33044b19616320a24ec48915ad12566408ad6891b0624641448b853e041a05acae506ea2f84406820701691226055829f1511089e11382590d4214ba1bec83106f911fe3e3879a864b018c19243ef899212721edc52b0ed50f362d98e590ef63bcc77a8e6d168a13344fb8a990006189c4d343c988fe2d6423c41e983d21a2a0fac1f50d150efe4fb89f483732b6467e89170b5d06c66748ad919fa245c2ac415f98962bcc50c4035806e2b52017c02f006a2b642918adf03622cd46478ad70156057a0d8c02f15b200d42918adf019e323c56b415f853e270a07bce1d016501e65fe8bcf184500d6017803501ee05640af852915b2148c56f881f00f2262a0bfc15909fe161c23d415f8a52264421181b9159a1752080c5671ad503de29489811312207c2ea4079925a14fa01ac02f15ca108c1f7802f15ca108c2948035181e259201acae502fe00bc56e84230b3614a40ac858100f20ecc1ba85c30ade07f410181ff006a00bc57284230b0201e41d9859b0ade07fc101837515b2148c1e48ade806b057c23e8a330a02122c25984b115b2148c56f881f142e1c5c1df80f715b212c4246848b02fe0ff43a684890732015452d854702ca040403d803504b60f7440840f795ae03dc4a487c70ed222341e6849481ef2b5407b828f10220f6c0d843ef82620eca1edc03704b50f3630a81b0877f1f8c58a83ef179d01e6572858102b200bc56e84230b360efc1d9847d06ea0f6c1e6856f091612cc244881103fa07fc03c8bcf006a1bac56b87c7111a2b64499c7e303550f261ee8c8f10222b5c12d896312662b521dfca290a520ecc1ba83db10222b642918b2d15be207c50e837d13061c5c1a08b0713561bac0668ad70a1a2b521d9c939104e249a1d5c95f16d904d673c8e7b07560ecc577413195ca166c62640f795aa05fc1df83c901ee122409a8130937f0a3413c4977807a06c229fcb730a7d12262458489096a01924b2c82709420df4506492d9312283450e478b9b060dba263c7270f621ca21d1c3b507450fa62e183e9098d1da63b4872b868219de58387c706e119160ac8bfa8bab2ec456c44878682185c50d441f8b36096c20e89e8877b3464623437d942e2e7c50941bd85fe2f9a0dcc991090e27bc2c4847882bf108c4d2414186fa1e2a05fc37d17c90136322872a805f14a4017828f017e2b944c5804d15ba1bb45aa815914921b6c5668c0f0e2e0d0456c81af09a206f40dc886b1886050459a822b04be024c05786fa8283097411680af01261bea059ce331895013605f8ae513162b740178adf15b22ed42fc83f90a5217544e685270a1e056436d87170e2a303c5aa828f104e28745198677158217f40d78c3f037a06e4059833d11d20f4c0fb8bfd17f2013460c87e304e20502059cae516aa1bb456f8b0f008a02cc49c8adf07f2056414783dd07ae259449640b3837206f449c83f90a4e259401b8adf07f20564572828f0dfa21ac63e8c43125a11e41de83730bb2184c0598bf9009a057c31880dd1832107a0a0c479074e050220fc35f083d25960fe84d117f22e343f687e305ae215c5d0834e925b21ac62186cb1203178c13c8091045523de14f83188cef0a3c0ac81a8817f02fc0178add0a52207c52481590b02173c1a0828f04fe19dc3f38375109519de40f85cf181e14fc56686771615212e0fd859f065d200e329863a8fcf24e419045598cda15ea05fc529017e) (ReplayFast.packedGroup 6 0x262c23b800d06ee01242fb8c550c8d012664c8ae503fa222c56a87b50ff6147463e834705ee01243188847072a05bc1c387390d8e181426840fb87ca03ea23bc98b03fa1fec28e825b18be11dc13e82eb09a205bc39c880511411ce6445851d18fa0d1c31882d70b561ce450389d2903332645c18ae4870f02a44458c7d068e01246408279070e023406247ab99322b9411b87490e8e1fec3d58c9915ca08dc3a487470ff6206464c8ae5046e1d1c4f0827d118a05243a483f90a3a17e412d80c30c422fac44d481998ae2b523d5c92510323264572823702920fe428e85f90f55206662b8ad48f571d243a38beb10320b5c06188f30f5520661a3806300be096c000889a8f57096c13e84d0846f1c3c11b4253848a094c119423782921c8c3da8ad50bf208dc15f8818846f326466387230f561fec51882369203326c65a80b704b6014c480423795ca1bfc540898b046e18aa0a4c1f7029108de49c8a91104e254c42c8a1f046e145a664c25b0c260522663cc99117e2b92662c5f91033206412d4cc395ca262c3764c4d973a31344ce82ba826f178c09b8bbc88ef317c12d805f08ed07ae0f5827899830a9465d4925924a31242684cbf95021c2a62bc94918ad2cf659e8ae4997b0a345dc4cbb8f6a1d2a65ac7fb01860afc65a4cb992be20b4157443784f2105402c8352838b081c0e181c5086d32d649c8cb492b7256c3714cb795aa19342424c5f832e317a65ac34706a6207444c82ba82ef05bc175417582ea05dc29e4cb382c209a2442c1ff1109125656b8061053e1252432c14b10c922c64588af09963058c0ee4caf868e0d4c40e889910b132b65b089308c0b1814346407d812201f264cc42b193132a64188b20993332a42e68c99194932ae09b807a995310ac1d98c99118616046514ca583f61e42651c1fb0b3e125a650c5970809327e27b868092df07ec2c081490b3e25ba64ec1570bae03042404887832a07fc0b48886993703ac07f83528a772b5c08a853a993328345da4c9381d603fc1a44c5384da314a24acad7080e1252643c72914ee1f1428b4c818bce3202641cc7d0c613206318810505b931f602c835b156931ae56b80610b3e15640558b690dd5317e0ca825a98af18445188beb10a1314e0ab85d69033017c40c4c4d80c210045ce889906a5312e39987af0e4530e640f8a2912f230e2624c99310351bfe37f8ba50df9282e56b80cb15ae0a7c05583fd1415311e3d88722988b35ac1b74c4386821d32620c9911425140e156838518f2140c6314b7593ba2dd44ec4c3d9452207c50e4c37917a23041a085da986b2b5430686c10e6930be043827893b704a413c437d86820df24bfc97f0df2276a60fcad51292307a615c01b0032007448446af9c6e1e8a1c6cbff0d5e2af215cc38d0571309e4268a1c972f1fe44d241e9972e07a415b457f8afe284a612c7f910a1308e1858ca68c0318042384c1f964a0ada1f5c30507d513be4a4860709dd195e40f865692e72b7c70a835d01ed026604c825a85cb0a3c4b942a985520b9260cc7b10f4d15de2cf841d0aed30361ba8c0c982f0b5c4048bac981b0ff434c4c099d060fc25fdc39307e11ef610c82150f792f9e3d6846497cb2bec7104a4b9d0a0fc22eac5d5177121d643a8a4b04e92e7e5428b9e97c7261c1164a4f9c2a2b7c7048b8d1c3a37fc1ae80b28d33167c52742058b3e081434c43c3953e30ba1bfc37f07852f1e14f80ab07fa31aa05fc59f017d17a632185e8978b2b544a4860705992ec6156866c8cd338dc5b943079ce61dcc18344479dae3b9c77e866f0a860aa417284470cd212dc77b4ba99bfe2e325cfc97b14d11a264ab8bc4820334dc69f868902012e561fe80ab021d2e4637586de971b19cc05989650d0a38543b64abb8846160455d4abd9a6e16bc5ff85668c0706043014823904607045c64821830a06d455e45d983021762373c98f0e5e1b9a3c9c82117510ee63c983b885db0bb41dc47958f261e521c8c2ed0f290aa6154839086ff0aa41bf47a398821e8a5c4cc411cbd2dce6208e5c865b0cb462442d985b231221b7cd8506dd2d6668d8c4693e727cc56a43ab903a0eaa222c1fb088901de4ad8076901b203456e46778cee2b7235eca830d7927a64f48ae4898f131c56e4335866a2b8259dcc3d15ad11fe23f8adc965f131c56e4b2d917e30ea593ca45190d2c966048ad494e330dc56a4a0d83f62f8a4ccc1851331235e0c088d693db256c59348a1836a22824a6c421031a13d44a24503929a2b72026c8c100991236219848c8533170c14c43e98a060fa2142c28515a9031e414888e8113031c044492590422492479c8c511e50e4e1c98ae0925b02c460c48e18b16283215cc2b9005e207c403c93913790ae615c898b15ca26441d9858103f6167c2b7411795ae045c53843079d0e3a0c47042b98a5200bc56e83070db627b456c827f15be0ecc49682b8860f2b9440383070c3124b65878529104e20444964b0181962c0439449ed8e2a1c5c50648cf8dd6041a15cc2b9005e15e456a476793da3bd22e7cad512920b343038bde80af015c09482f089632b940fd8a8914b50b0e2c0856c85732b7c56e802f0a522b6458784b10766209c2c082b91322262c0fd859f0add0ae656f82c302b216042e78717181e2b441d98ad5141a24b413f86430866))) (q (q (ReplayFast.packedGroup 6 0x6825b5c05908e519ae56e834106e20a943e3866a8c5f18bc56e41a18a3a2e720cfcad70802018451540f58342067c07a485596d6215262fc82b0682223a62bc8b5143131560fd8bbd04650a562d081d900b20a52041c0b1010609a25f7c98b17dd00c60ec803105d531364af82ae96fb1bc45be8370952f0a3c0ac82e51662069a50bca97142d05de0bb8c239662074a557cadf0a4601845578bb6984310241fc86e298032a144ba48ed8e1e23b2181cad701560c0a5f7ca4510622de2530c017002210742cf83988be32b7c20485f1161e0d3a3f7c40907fa24a2396c7ef14c111b6572872d154211b2086cad702360fdc086453f8a7e05ea5f1c0ab04c12f361368cb28a770a7c29d404f809e09e2016c04b005a042252bc95315e10d7e4138a5081732b6413c87e30172295a107c35f1779056e0ad820f17c52f2e0b6829f04d12eee38a871709492e7e42d8278970722fc37741dd82c20772507c18d141d0ec657088bf07612d2e5a5893915c12d2e5a588bf15c12d3e1a08c4696971734413892691eb23d456b4b4795b2063428e857a8eeb0a24119407d851e178c03e81530bad17d60ac85f48a4b3b8476b8ee70eea3bf42924b11903a2db2145c28b15c90db645f836d15c92c2656f852905d20d1c557cb470691144e3fc8a290a2512862508a9797462852541c0ad00fe0e7a529cb6117dd23f669f89e71ab623f2501c8271405293e56a864d127a119239bcadf12ae20c44048736947b0a4c0fe8722946b13d40ac87e3031a269a507c4f5101d281e5198a31035d281656f82d507f22edc05388e893b717dc644458385aa2f3a29fc3850f0a34141de8d410b0614fc2b249ab85a628123c1c66f0f0525d657288bf0df9256e0f1803d0355045644b8b4e81932b5c08a80c885df353417747678ece3bca245cad7014a122a27ec08f09f9249656a89490b79240621085f311dd238636e8cc88c77082c31d487195d622fc2cd85748f6f2a0c1ce8adf05ae29144ec4307900a21c2121cae5094a1bf20f6cb730f6e0c1a0f5cd0f1a222b640f681ea8477090c11d81068d5b02bc356810691bb0a4c5a548b182c21b4a454cae50e7e283a44dc29302b206a2449c5ab10cb02ac079483f8e7e1c0a3d5c1fd0e6608c239ccae511961862347c941119626aa344cae5153e2f2a31fc41b107e18fa2cec28f12e915ee0f180590b410a7640f8a3309ea2f52092cad70be6237402a829d024a0bc21c4cd371a9a159c1c44565870a1e1468283bd0cda15ec0808d370b5e159c610435597d6266413a403380660c3c41d89b715ca10ac019830d06260c3c41d89b715ca1a3c46184e901b10a2e2ce849680cb0fe402c805f05fe019205bc4d110d500ce019828b15ca22fc1d940338aca2b5c0308033016e0d542ac81490dd502de21680b68c8f20744034171911605c4641456585162b94344864715aa1ed430889490d1a159414586890c8e2b543da86110d1a1ce43d548198b6a2f5a2b2ca59174a1d243a387b50e1e28c41558beb143e28fc2b247ab95ca1d243a3870f131628c44f48beb0e02287c53d8a3f1486252a39ccae50e921d1c3da88c513c21c24378869d1056226a344c64715aa1ed438787228c8f191c2fc88e30db9191e0a4803306aa17e4471825a8c3722b4458460598a601f227ec15914a50db646188bf1945026e1b6809a89cf24e42da8926885310a44704477916a186a22dc8b50d110a2e22d842b0b0224e423b88c3051511de49c8ca3117e0a2a22dc42b141a329445f8bba87ff0d2c078834685970b2c2564177854a05da1f2c4d10df90d561b98c2282e30d540b843ab917e2e7a1c3c1fb04c10cee2e688b50ddd0bde0fe872285870b5c4eb42b385960d541a9429582c209e2145c5cd104e249a12fc5e306ca2ef20eec18d0fc60772128c8b512b5070e1508ca082e30b241a840e18166293c19d82b305022ffa06cc8df058503164a488a880930b5c4048b9c80673264572803310760c3c4db403399321474024899100662b5c03084071936031457288bf15ae101c03089390dda1254055829f15aa04243da8aaf0b62070c435816104da097a062c0330092036405bcad700c210bc375855880df2b943998474806732645728033117e2eea019c7fb193201244c88033016e0b0457288bf011a116c22b83f915aa16dc45f87b50e1e330439186f103fa1d2456a893d09ce30ec656806f0d42178c54b8b08816f2b543da8aaf104e184449e8ae5117e2f5c4288961147a28d404e405387f20184055829f0dd6044a019c04908b6115c21783f901b2264464c8ae50a3a17e406686dd18be017c02980331936178c45f808d0bae07f44358893054a13f41ff890105d602dc1458b11052a03841288279018a0eac1d48171156908de2d18404811b2b943998a870dfd01f62f1807d04f1012664c8ae5009222fc5dd404987f2012424a8ad700c2156414f8b3b0156042456a87b519322b942db808d029230020e1cad71562276a046cad701a614740308c9b15aa0a7c3fd8bcd129218443218735189a2ac409480c304f2219437540498e1e3264661823703fa14743d58b3f02920b0415f8cc515aa3304445804900b2017c13c85e304b60bfc04688470ea2070c1f084ec8093206464c8ae50f5608dc0a482bf198a2b5466082c10e921d1c66183f90ff6) (ReplayFast.packedGroup 6 0x2954147858908ae11442c385850bf608d40338a75005e269c48485ab05920d8c03c84051629039e5b68ae0818f031c62b8ae0818f20ec4c588ed15aa318c1c281b101ce03e456c816702ca0cfc19e80c703ae2a0c07a85ab17ea2cdc5704165931623b407c8d7719fa2b6448b832d19d227e468283bd1a8a318c1c281b11a82356c343878b13e2002c3c7839117fa02b456a898b1e062b8472788bf191e38540b587f3091a38847708f2d115201bc3ce8d4d158629541c48539051e05ec22c844d1c122e343b685fb123226c47688ef31cb231745e1876f03d9040656f895f16222b82073cd7719fa2b6441d898b11da245c1968ce913f234141de8d451a82356c343878b13e2002c3c7839102ce3c0c0498ae11c9e17b462b88bf191e3b447328e1502d612340a78e211dc23cb4454806f0f3a35345fa8ac3071214e414780c702f638245c6876d18562ff44d88b891cb218dc7388e6d0f921dec1c787d70f9a3bec7758a9907e23a0c5c58e7b18ba1dbc48a8cbc818f2b6419f833d05921f8c0eb4007800e254c5b68ae0800f2b641418dff0012262c04e821d018e1a3c4a0828315b21f1436187ad03aa1cd43038615094a001c2948283094a1eb456c81671316220c2998b8116ce208416b89c701ce2b64139836319021d02073c24f0f55001e3d6800702ce262c4768a13143a28cc246814f035a06a445481e503ce2b843a086430ed20a44446827305ae211c3d58bfd054205e457781e507520e9c3f140c78a8a0a0c4c5809d018e039c3268ae0818f262c04e88ed1bfe0874004868f15b214a42bd816504aa31841c281b11282059c141891719fa220c6bb81010e2e031c34e86f0820312945eb836f0d422e043788b67104227ec42882d7138e19ec1008101045115165098a1d0e2e28b424684a50a2e2bc43808a7b15c105964c5809d15b20a4c0a687b10f72059411687f50a2e151438088bf15c1095656c85290af61a3c4a08167050600244c587350c0e129412a888306de2e045b3882105ae271c127820197fa053456c816704021eac2f1892d06c60ebc08281d914ca068c23c436f93161c8c4fd8ae1197e2bc453d8c8684ab262c399868311220cca127c5890453151453a421d9282002404981d5131623b456c809d0506024c6bb8c61070a06c44a0891719fa08740808165050a2c9429984a50d422f5a10ec98b013a0a0c0498941043a262c04e87b90a2e123438088bf15c10876592893b094a145c2468a7480132584521800883ab1b0c5f341658f722bc453d8ae082030cb44c588ed19d227e468283bd1a8a35046ad8687013a0a0c073810106de27c40bd8e0703aa002c3c787951c461e743d1814d0ace34dc4a088b318c23c0c39f8a6314be29646a6838917ae2e340b289c513161afc53c86a50a823b4463b816b06623b8472d8ae113d209520b2c46501be1e5c5198a1681cf25044c587330f620a1459286c50d8612945eb896106661a0c49d409d947e227204ac02b010a20ec05a83cb07a60f7c04e80b507be02a41e9871106220c2c01580851076262c4768ad907962b8438a8717094a09fc1a080930026262c49c8c570ed20b5c0de8bfd0b46164c43580950f2e15541d785f902b21f8c56a88b314e20a141d181ab035a1b1c02c82890522059204ec0a90e22262c4768ad9142e284c1148a33145a14a45218ae10af624e462b8b6d117e08740ac809d01da039a04ecae10126262c06f809d0d42167c3178536843b17e456a416582ca01ea073c0ef0351037e232829313e500ae042883b13162b640c48c0f142e284c1148a2d148a290c56f88e915c22db445f8953005616ac2cf870114f617e45788ad50f8a037a015c08510760f7c05a8ad9131623b460781891426291456f88e915c22db44a988bf18ae24e41e983cb00560c2c07380a90b4a27945b68ae081cf02a43888093148614a450b8a2d146608a459881bd05ae0cfc47980e70e7e1344130821d0bf205643f28ad50c2a189c44740e790020dc40e987c502de145c578824f13ad037e3d686f0816b0f2c1ef883b016a0c4456f880715c102d61ee83d30c26039c44a861301be0c2c56f83d30169201e56c834312be2db40fd8ae486870d0c56b4535856e323a05ac1fd03f62b8445f8c8f15ae262c4358bad0e71021656e8317062a0f7405a8317062a184c042448595ae0a7c5cc4085862e0c5456c80850026238216fca45187102de25280b6825b14d41344085862e0c3c1e583c107ba0f4c1ef883b0efa17e4054871115b2024c65a810f010a2b5c14f8adf15aa12144a0818d15c222fc40384f502b230fc6628293141e27cc0d78691025a07942d1859305be2bba662c28514e204b432581a90fc60a4466080f2998716ac2cf8b569983168c2c98b14996b2b7c4af8b6d15c124be240892f035d093e1278a7686671a0c1994cb3900a02dc60b435186a200fc1a34b9995ae02ac5cc4c9b966a08b253fc3a30e4120fe41f8ae484ab3cb44a5809d04aa394464d4a7994fe29e2545ca8b151e2bc23aac41519490f961f28ae4806307640188754994b2b7c1a78b0f06a11bfe37f8ae48f831f043854c9b9cf607b233acef71e5a19d264ccb4b191310ac4554c838dba22aa640c1e703b12e7e13681df0a791ade13681868cfb19f435b40bd8f6a02f45cf492f80ce24ba0d0cadf061e)) (q (ReplayFast.packedGroup 6 0xd1c56c834b01e21f8a38dc8310e352c9602a811286c30d8410742f595be0fe417a471f856e24c2319cae10c661c7c3fd8baa85a32b7c20082d083432b7c0d0830f08020184078852c861b2b7c167830d068d2c8e47e878a806b1ec401a417195be0fe40b845718ae22d7424b49b5830a06044da44639016118a587c42b0c7d2c26204895f18f519ee3fd867a95fb1c5c55149b18766230445e89b095f324945f54ac38a4e328255dc0a314b2098a4f9c9f315b122164c885ab0aa605923cfc341142500a63d687b915e1009e0148026887b10f4442479d8f3a1e7c6098e2093cb207c404882113c929860638428934f018428e83468287096c20e814290a7101c05582cf14c119b61c2866c8c1b170c2e48aee88cf0dd45d6446188c2119c4d34219822a225c3068852842b085410c81a8954f0b5c5ba4a8f9a0a0ef2526cadf0042008c5264a7991860dd44934a7586ea305a0e1c5c9038529ae04985ec94cb2a7c45c8a7693af31a456a49d593ae2e8c4ea4a6395ba1f1c3944a5f9ab235ba52dc82704cd03de56f8e130d0a03da52cc08101620e7a013c027068d29561a08beb183529361fc875492df0d044b74a37927a1a563268694943320ec41887108acb33f456c8ce90ac920ce41983e492570abc49e8839056e24aa507ca45106228724fdc827192d24de49b892a916f1ea445b47078b56167c38349f382c2077c0ec46838d062b92168cadf05a22eda4f5c93d018e2d84133488382ce220a19ec2750b6a0cf226bc99109ae30724f2caab018e30c24edc527066d26d61a0893e93630d0413249a195be38545e187a08d132b943a3868893272b943a48738910f284c29482ea84cf24a45cd8926812f2504443407f95b207643f1807f012e099a132c8271452285a12ec25d04ca02043f14705954e1f2c521870492fb14a45c24565922e15924b7c5f70e0125160ab8bc0927f291455644bf8c2212fa3aacadf05f61d52181c8310e010b0e161830289232524248493b8b12160437f492d95ae015460348079462201a3c9c7170f25229e46888a692332b640f18b6a919b19044664915903a12e2482c905181513ce2798abf09d9243615e8b22888b0dd422248f18c0e2d6a471c2bd05892376572898b010922ee043892e8be30b3c2f848b78f8a1e9a44ec831189905460a889ea913714a45228ab48b532b7438785a890a72e1c42947dd904e306a0f3c7dd03cd140e0b38bf28363140c0d8489589ee077c3254893917e21b2448c2bf0be9221e2da892890d7054400b88df0b02021a106c20d0aa2243413d4857857e329a234c59b08d1215615b87e6904716242c08ae1117e1bfa304c1810b6a182227cc4f915bd20864c681d4900f209c40341d995b2076458781da900f1c3c50b4801931a20dc50e40318062058c13c47f592be20745eb433d91920cf230bc617189d1f3618b89628f57096c36e8c288edf077c0aa81b28e8302ac4fe472d86ea2eba388cadf080e0b545db470d92723092385cc0f0a520e221e1ca4507851c064c586f7948a284a362c6f704b91ab60c281810d0f262c52289a08d072a7c0428b7f0e05182638686088cf7185419588568cc32b5c2cf80ab053e03cc0848a8304f1196e4a48a8f146e1ee4385464783f6293231fc7fb172d189e2d281bc8c07041409f84788b23257c588413195ca10d42e681308af70fe416e43fb8b960fea2aac85510b1151616b880917f914fe2528ae487f70fec19b40258c9600942d0453b8b3e0b72292c15503be269a242cae513c22d5222ccae50976186222bc2d713260252196c18d12890a561968d0f05b227e46748b331a2105c60b88ade817b1ec405e414583f20512015cae70055084614a8ad882b708440ad445392de2b92228c8b511e1111e15d893e880b0d044ed43b7876e14fa070c0e115bd036606c8ae487e3296c57243e3916a28621efc1850c050f2e0c08c5e87832a7c44943898af62b621b7c53b15ad0d8e3d888dc860f25f4183433f8f6a226a19ec97d0e590c0e5228b0884e3312c56e4255916a191a127cca315c908d665d8adc8453311c56e421d887a221a100c2fd193d07b663e8ade83cf111c29241d5916e0f8a0d6c8b914d505e660a8ae082d72df456e416594ea2b920a7c2a50d590526217814882032bf456e40f98622238a07ac8c51891039e55d8ae4818f22ec63340b59176196a04ac185104502165af8ae480f306140e08ae5153e1642017c61313f900ae38b83410e2a0adc57c4007810a2b641e583d307be20ec0038ad701560a7c083806300c200ac56e802f15be2b5c181898b17aa2b445098717094a02dc659863e805f2b6405a800715ae0f7c1e5829f0156041c0308adf00560f741e9802f15ae121414f80ab020e018403183030e6e03cc2f1402f95ae0a7c055826104d22f2c0b78303182e262c33089d2805702d41ee8be0800f02d41ee8be115ba04040158085016a0f2c1e083dd07a60f7c18582fb062237fc04a825b018e0c2c188809504b60bec0158085107602d456c83cb07ba0f4c347800700f203b40778ae1131623b445f87f3091a053c0d5806f035226d43f1845109fe114c16485d7005e2ff41b18271074e300c58a407990760f4c1ee83cb010a02d401582fb06220c2c04a825b000e1a3c56c898b11da039c48f8ae10fe612340a7806f17ea) (ReplayFast.packedGroup 6 0x3ca432c89d06020abc56b840910c925be38a8a1491e7078c02c807a89f32b7c18784f88d2b1ec434a48eb851e056427a88a1831a2b02443c39b16a20e8213bc41504ee0d6243bcad707fa23aa437c94107d5216e70486728c5313d44d241e78c523bac0f3484780521ca240dca4315510ace291806108020aca3d1cc7113f90cd64a483348e5b063427b885a8dfb185432545eb89ee2d5a1c9ce650725160e2cd85828bd32f0c57a44c18d5e0f4c3d1446b8f5a11aa23cc66916e60f4e6098e1c869b0d345a48348822f2b5c200811687a320e4447438b898214f213bc0a30b2609dc13142d195c2231c2f4401795ca07ec517401595be005c00a88e905a10de627a8159165211e44c8858901090dde27a833e86a72b8415b85ea863321dc437885880971f8c13c804b0c9503fe05580cf166a270a02ec05d15b901fe2fb8b7880bb0f441bb837300ba2384007814702b20c6202ec72d06ea2b8414f805d03fa2b9425e837911161d1c3a4837706e60184203807f05f6051c12d86c902ce0e2c423826f0eaa10544b7880506a6228415c407f86ea2b9457084bd13160de439686fd053e01743a3874903fa01842038beb02b20c6436481670716221c175807f06820ae440d80ff07a60d3a1e8c72d0dfa0dd4570829f00ba07f457284bd13160de4055874906ee0dcc030840700a6044c00786c902ce0f44470838b12fa211c13786db05d6076c1a082b90fc6292407f834e86331bf41ba8ae1053e01740fe8ae5097a262c1bc8b5511160ddc1b98061080e23a417f86eb04fa2f4c07c831909a22b5440d88f30fda1b1c30a894905ae213c346860b069e026c149809313651cb61ba8ae1053e0174572898b0e8e1d24019838c8dfb0ddc1b985d286c720ec476405d86ea2b944c58ae100ba2b7425e872d0b561b240c582fe80bb01741ba8ae513162b841b986eb15ba12f439685ab0d9101761ba8ae513162b841bc837700c2101c56e84bd16aa1cb437e85ab0b1202ac18c86c9022623a417f8bd300ba1b1c49e80e50c2a182c346809305260d8c0ac8c9a80bb017456a4b5983fa0a941b84385870a2d6467e866c975f1f8c655827885d70bac56c4a4795c2291c56e8b2715be00cc56c4a47948e1c3c56e4ba597fe07ac2954a6993de1d5c2b343bd922e0ef22d9c5b315a924d64a989351261291e4c58bac94732b5c14f8a38943714a428e8a1a875b2a1445f8a68874f1f8c1d383ad162900c6405803093cf16d45c641418b360b540a0425f83022b7c4168c32841f083c1b485e2841f083c12f46999382279a190c66d0a5509a615b832081070adc3774031853e291c2cd8ad902da02ac34c826901e6020c0184b3f8ff224e442c46e388120ff4371454b95de2ef42a5447d89022cfc23e4ba395ba1cfc1b84b899a9a159c6aa8c44964722fc572858106d90ab61568b5919fa2ec23c6c78d16452dce71c8b7295f738e45c447a39c721e8a53ace37171127c657d8e228f3b27c43ce417b9ada05ea14ac2951a850b6616c8d4293830b646a2400b85b2002a338c9c11a810e161c286708f0b0e143c242ad855a19c204cc6eb013100c60188ad888c7118c572440b8b3e29d2106c20d15c10cde2058336832b13d45d9414b832a052a5cdc8bf12e1070e29381c290af3004572415183ee054217cc2f910ad28be5ee8ae48c13060c304489391262b924a7c5ab17c50f7e0c183de8887110c56e45e586ee1792286c8c70a19040e15280af02061aea2b8c57115c9250e008894e8f8328bc4a187c0910707dc441486b801e21aa410c82510410f2e0c283ca937b207449c82b70abd0fae40e89bc85db17341f541b199fa0a5416d8b9b1aee0bb43c58ba503622e8a244c3fd09112c8e3c78b2305d92eb65188bab904e28525d2cd4513cd2e8e6a28d411821297e6a6856714bd266e167899a9737002c6a2878e8ffb1d1c3fe4b998f8e2cba0d3c2951a6e002c6a1878e80d716242c08164805b00b403581a6972f04bc4974a8385261f922d7cad701422a0c084403f807e09e2177c5af05dd2e364a0826696632b5c20084fc8ccb19942098324944b17cc41783c283a70ba42948ad903a62cc44be417795b20a940b7817693b7123447449a783f6314a36ac9a715bd103e151840f13b50e365f588ec85df0e3417744fd95ae0184245400d802a003446f84fc8b2f289436a43378546165c2e48336971703042eb4b8795b618940874b258e3224ba3d5c1930f55156656b80610ab125ce16481050735236e1ba8a0a8e3304bc23d46bd92161af221cc0ab053e22c455d8439164a09e2221c70f04e1052e0a5815d08861c6223acae505ce11d20afc97302be02ca469cbeb11b50c1e40e88d3060d2e1616786ea81330bfc04c403f807e01b4085496595ae0284541810e85172b942c0842303f60a2a3b6c0b312ca304c3b64ac385422b0a5c0cadd16ff00cc56c494f802a253a5bec20311be253e15f8c948e8b2b743878b1c8a1b1d142864937929e24da5b5cadd160e11fa5abc3050b9a13b22f2c0150026179258ecb1d15b917ee14785fa80df2b940378ba516ad17c62f88ade943f28fc5118a1e96cf39e44858e7a85d7308c1754b0f89ea2c3a5afce1515be1e743d08c7f13e12d6e27a8159045a024c06f4923924630da59bc2c104f12cce2c0824e81e314a452282e90b42))))) (q (q (q (ReplayFast.packedGroup 6 0xe4e3428668861337fc5d4867315f50bc61c98b1e84bb0a942a3421595ce2b1a105c515086a053a0f7c7271601053e0c685ea81df122456b408b81162b8404b87b10de21ca40f7873117be162c18440cd95ca262c17686ad0909022e57080970f620bc404580cd01dd022e57080970f62053c12e8adf042a025c17887b1100e198c570820b16a61bc439485cf03de1cc45ef84290002022a12ecae1012e1ec45e2865d0f62025c57089490dd22f1456f821504161ca459785cf0e6210a412e869f0b75197657281f10e6619ea0a7cae5029e023439988c50cc903be3d886f10e5207bc39787310b6a2a8a066c5cd0cba1ca2045c59f07f203e424680cd037a096c1648751011603bc07689328e03167c000809505ae12340de45bb856e2a4210acae1012e16ec10a849517891bce41389b685e3025c5708adf05e2125410a87b104161ca43998be085e3025c57087b1178a1aa4572873313161bcc3d34215842a0bc2379c71509091aa65e285bb0f62167c105856b0e661ca22ddc8270b751a5e4f789b28d2b213439a469395ae0ff431e4325864a2b5a03ccae50c32207c46880788d031db472c43bd9a0a0ef233dc7150f4d19961a087a680f32b944c580790d0d198e0c7816a8cbb1ccc572463d95ae0a7c4814325853e0c92269cd4d09a5085e4048a4513ba085c18d448b891a122c12d45cf8e5e1c54379420b83fa1ca20f9c1f30d2e082c33286628b77085455141dd83ba09e2178c92b127a1a7c35486950a32072c52942158e5e1c5460c4097842a00d43998ae50e621cbc0fe809715c20bc42e68be0812f085401a873315ca1c9c398872f03fa0a940318adf0a3a2b840c686e11232025c10a8adf006a1ccc57287310e5e140c4f340978b3e025c1ba830f07f22aec2dd409780c6025c57184090d62230c3304503861e173464442f180c61bbc65c893d105a0adc56b8929039602ac5368692842b00d43cc87310e5e018c5f582150aea187c56b8ae112922f143f7849c842b00d4393872f0e621ccc572821503fa1ec456f82f104ba1a74358850315c10bc656f82f115c1140e5b08a37127a072c38f42f1806a1cbc3988b6112562a8c49e86b103961254166425d95ae140c6354215842a15e45704215806a1cc439782a500c62b7c31e8ae1085220842e781cb042a1a7456b84010196047417841db84b6174c0b3825d03b5196656b86eb1662096a31ec0350e621cbc5b08267127a2b822cac7fb109d163618786808aeb29143a6452f9662276a24fc49f176d00fe56b852903a60ffc1a58161007d13e64138b8c89db2f944d7421b9c0e086a03fca4500fd134e2f089c288f317844f74475831e1c8a090c12104f10e961ba8ad707fa0c940558a390b3e1b841d2412595ae17cc0938124882704cc2f443a595be0b3c18583a5158a3292205cad701561b84496866086c70c3c1b143bf8eb60e1e20589d2864b2b5c1fe82050dd6240a15dc18f031a1c02151c30f1905096645f8970844f166c2118574843727c423c421592921a520f8cae513c202320a7c8c70119046e464886e814302ac2cf8386806b209c570893d00c61d3c01a8aeb169e2e4c49384090d620f6456b814f05e611d201acae1006a1ac435382f3162d00d6570806f15c224f456b87ef00c60aec0f8864d0e9e0c94209896b09a61f4c3d884ed04b2247c10d822700c61ec4570893d15ae1fbc0f8874f064a134c3e982a5042a0aec276825904361f0c050891f0f7e095443f887b12a227ec5688a49173609d43e8863d077e10c421986eb07fa09fc5858b510cb2197405783750e4e016c087810705462cbc3948ad505261ebc01a811b0ba60a640d58b1503be163447a43bf815e2d543ae87590d262c241f08a4f0b0204a42ba859b13aa0efc2ca848304f6221c4df4227844e1c5408042278a5e0a943e88ab7015e089c27c452f84ea10a43f6852f044a1c8227ccc7b0dd113b649e8931117a23041a0822885db291456842bb95c20ecc2ec88bd068208a210ac2ed128e1734570893d15ae1fbc03182a503e21d3c19284d30fa60fdc3d8842b09ea2d5c12c80a1043613e44348007127a13b455f8b9b0ff619ec15d82150f212d5e49e8931117a23041a08228928f2b843a78aa30e2a08a23a7c1ef0451086e3a7849d0436293a176cae1127a2b5c3f783f70c9a0a943d88063008e13dc5b9814716760bb42e6830508822f1465b84ed0d022afc56f82550452251c38a8309056e2a445a480a1015e221c5ab4b738766176445e834104512d5e3f1864a969f2bac4984b17927a24c445e8b4e94db24f43d88a6d059907c60f981f10d29028656b82a5014231ec3498b17149d011e021804713ad217642e886912510fde0c7822882432b5c050812107ee0422392c83d184d141e3928506955f2b7c16a8407155d2c6e58d87e4893f126c24f82ea96ab2b5c0a78b2e96a3053c02d8ad896930d043cc8b12910f03ac0828886966716ac2f3863095eb2ccc5724ac1919621ba251ca330945064e12d81930b390eb64bd83ac955322fc53b403f945600fa1edcd4d0ace0f6a536c11d146d27f62c08604935f19a44d78b72938735544d9c5670ead065e0cb8ad88f93057c5d446a39c12385419c8e1d1cb22bec73987c9071e3a1c74486a31cca39b24bec4f50a491cde522873692af10244af895714da) (q (ReplayFast.packedGroup 6 0x139a08ec119009a022c2c5872708fe0d0438a82b715ce298c3d987ff006a2b942cf80230b761da43f68c21126a02744b088fb151a2bc44898bda8233008c24a8ad50f62156401a8ae515ae214c055829f080e01845278ab1125a0464011849515aa1ec45278ad7053e101c030803515ca1c9c59783f70ebe102c28c8ae91725046603a8827172501d656b80ab053e167c07986610fc60584458807503fa174c51d410d8ef6039473840e99cca1eec7388e4f0435039653a83d315f5022e38b880c80ff2b942e1857d044d008e570802315be022c38787af0de21c8c04b872f0e6217dc03f8ab30b15022e56a8adf00461c3c01a8ae5148a1ebc4188c6d127e176c0fe87310e4e1bc42c582a504fa022c1ba8af48117167c44e82af15ae1024055820511621274131841d00aa2964432827880b7162c102827d083900c656b80ab07fa2e42011cadf15c2008c40f82ed00621e4c4de403195be207c5228ae10046252432687b1006a2b9401883750b3e2b5c14f80ab182e0ff4606808b0952106c44b805b123e293c166892d108229fa02dcad707fa02ac14f859f11b6277c07480e502aa077c0d587e5031e128a011cadf148a00c4570881f05da008c4af8c8f0a6a230413e87170c3e1802011cadf148a2b5401a8ae506ea207c2cf8ad701de236c14f80ab182e0ff460680cb00c6015402d801f004605544ef83ed021a106c08e8119113206fc0ef8ae5181a167c23383fd06ea108c25a81871356126c0be8463054e18320dfc647103e0bb42708a450ef21ad43b287630ca6268c4ea8991131a20bc1a084a30b021202018cae1006a2b942cf8adf0062278c0f740319c9e384c56f80310d0a35dc6ff8ce913f2002c570889d18f20ab44e0878f07221e8429c8ad71d1e245c01a8f2f1e062b54631896d0ce230443c58bed0cd2138476881bf1c0e3874059829b1dc2097c57587e684bf00d414541ef84e207a63978715045106fe6bb8cfd076d00c656f883107260ae40188adf15c229145678923164500c656f82ed07262b84018803515ca0ae41ba8a450b3e2b5c60b808b0836097c570864d0f6221244eb4031806a2b9415c83930f622e642cf837515ae02ac1fe80f303de1404570864d17322b5c0a383fd053e1c9c3d8803515ca0dd456f8a451062131c11483f7008e293c17681e90ec21d7c38b840b05e62d24325858b000206fc0db8031077d07be56b80ab0e4e140402181ef06050e4e4e68ad484bf2b7c0218375148a14042cf80ab182e032c1fe814701e610e40fe880b060627b412f85ba860721dc2928155031e2c6a15cc03515ca167c56f883105da0ae44f18ae104e31ec4418889d127a09c41578ad70fde07f43938957053e02ac55d88b104f20154496849d149d0ae64e68ad48537399473887bb081a393c1e68ae084e308a46168717056d07c67098adf17ca0e4a066c41511e609e201acae1006a03340f8827113161b6c51f8733150e2aa445f853315222eac4a98a2d0a2d0a5e1fc82c911c606f2138c71515c21c5c3998035019a07c43ff8733150e262c5548939190a262c2dd8953104e027428b4259859229320f8cae104b21ccc56b849500c20a7c56a87b10e461c5438b818f03e227841d283b2819b00d45708271165a00d4138889d15aa03e41fc873313162a1c3838a45103e1b6c07a8ad10d5a03341a0848d04fe050c32e42718e66262c543870704b22b5c24a806101562b543d88b830e462da438a8717064a07c201acadf17de1ccc13883f715be20c44c5873315c22a1c5548a95153609c456f864d052e1ec45ea8035113e28b42d9403584e22b7c57080cd13c61ab45228ad113c22f54399898b150e1c1c5c1864d006a2b5c60b884308350a5e56f883115c209c456f8b8317aa28cc292829684e32b8456f8271031e0c0a138cadf053a2b542928271103e0a5e4c58733150e2aa454a8a9b0e0e2b7c01a8bd5019a236c3ff889f145a12ac578895508e109c645f83b2847b063c36d42078d8e044a0afce091c3a057a0f9c5811791076e0e38c74806b1ccc0ed80350f621ca20edc1db0e1e09c20edcae11316121456a848900c61ccc5438aa90e0e2a6c54a81f315be0fe407c81db031e062423a84350db60bfc3d487b30a5228fc4e589c91372145c32a800711360d1c30d82cf0ba602a43db890b052e1ac43fb41db931609640f9848515aa2b7c07c83f90e662a1c383848900c6001c1e787150e2e081c0f889e105260dd414d88610d960d043b4800105ae202c05f81da840f018c0f9848515aa262c12c8adf000e03e41fc8733150e1c1c38a871703e227841ba86cb091a081c48487e302c2149437081550b4228cc29482b9143a11845f5853d04fe08f21e7cadf13161ccc36d85290b420e240ef867300dd050e0578142847b08f40a1420781460f3c0a1820704c119ce0f081e507f20dd414c867286670b5c3b441f393161ccc5438aa9152a2a6c12c8707090a122430f8b6f148a207c07a86db019a2b445ea809d06820dd445f8a2d0cba1ffc19984ab015e07cc32a86bd052d19ce0e186658a760ea41d3465d93c229ba14dca6f0d4e0a6a299c733116d12263998489006a1ec429945eb831e0dc2139cd6304e635822e7c023004217a20e3c1c703922ee22a3c019003617a2244c48515aa018c0774485976a2b8221ac69d0cc5) (ReplayFast.packedGroup 6 0x12144c5831306ae062c0c786db0a52074c0b0840b028605ac32c8b9d06960ffc21880c304f226940bf836506d2066c62a440b976a2b821abc47115b22b7c56e858103f62b5c0308159053e101c2428493021a262c56a858103f60c4c56b8407091a0564249816b01e21b6c38b871509760a7c0308941104e24c404e8a1d12b228b45198ae1104210a426886390c8602bc06f840b06ad124e5da8ae08627123464c8b4b08560c4c2bb431f8db614a4193831f0695122617e8c9888e32b7c56c84710ab10bbe70a8dff1c0e387467e8c610dc20bba242c62515b60422238cadd090a2b5c23883e101a2034c2224485897a2b82240c2cf0ba511c65da8ae082af2cdc0ab86b908f911be44d85311949002e16c800a88d72b544a486490d7e037a233cba70a82021c1498c3488c70a4c3da81ae88c3181c41e81d509a1039663c8ad71a6e37fc7038e1d0612039455e812701663234645828d15922ee2093cdff1c0e38741774123824e2ef202bc12300ae09e222ac15911750bbe1778ba888270a4c5f443fb8ee20fea177c0b308260bba091cad702462d8a229cee11c9e2b8476884c9099e0f4e7328e5901160f4a221c87d10e624c221cca7b18dd102e53d8904826734dc63a85cf0a8e17a41408132877719a44d785cf0a8e0a043ab433198c22b5456b8c77081504ce099833083cf0eec0f3436192c224d40144335892612642404273866a0d846048c751a6e244462d8273174910d635784c106ba26b2213cae50b3e07ec2c089e30ae1061e76a8b45030d0abe62285668007399472c8e6d1dc23b445fd877111121f6c15982a9055e19bc77d89211de63bd476a84cd13ee000c19640f781ee396220dc5ab0b3e18aa207c643114d0f4e73683d282bf3bec0af440b938a0cc21fdc32d120d0fde63b800487db22241efcefb1daa3b9c0af406d80da0d320afc3030ce903be0778adc81932b5c1fe80c881ef057c07b43d595ca232c4c5868287a730241c78334879f0abc15443cd95be2b5c00a865883c3078c0ef81e503c219920b1c163096a12b2179c2f3038219fa179c2f30e262fc21e2c7cf12c2206a1dfcf030cdd0c0641886f685e728c441384a0830f3b4417940ef802e2b8462b801715c2125456f818700c603bc180411795ae032c08b43b78fae302403843b195ca1ccc39c43a58fc632c413c4361859a1dc41c78a4b06690bce17989210cde0a841b082a88727245c5474379859a39b420682dd06f10dfe73681c706cd0de63eb8b4500e10d862a187db060612dc77043358fae22241598efb06fe19bc15742b5878a3a1415a432d9d060f52181ca990fb10bce54c8eec85bb39cc74442cd9ce21eea15cce711d11002e005878e85673cb43bf42af9e5a1e02153cf2f0efd0a86797878085372fdc1bc40318e62235a011c5a3004500460088030852f13d42514271866a2b82131c361041d097e17d82b284b3096456f41e983d22b72114c8c11625089e2358adc829707fc0a54151884e05420f8c83507bd07be27681f0837f13d43be832c807f291456b829f0802018401f41bd82ce05aa0d8c979144228fc50e40f79bfe03da0c3c73715bd05f603182ea82d70c2c1888658828717242cc840e80eb22fc567406f82b2208c23d402385420fea00bc0230886005a011cae1004601d40c6897d09ea005c0a1873300de16445a5842b0de6163456f414380ea125456f881d002e1ccc03788bf1272330c46d8926823b1c7433340f79c0e03da00bcae100462b9408e814315be005c2e6881d1899050e0118ae50a0610ac41389391646249a08ec023002e01d45728ad7004613a44b1842b08a503fe14f80fe82071afc081407580ea2b94399806f15c101d65708ad5004601d458783b080eb008c27a8ae1031a0474011807515be2b545e2881d0b9a07a4551411d885616043de874280eb01d4572873300de2b8203ac07515aa07a43d8810115aa008c50887170a062a8c570407595aa008c2468075083a2e4c13e8837023901d60118503168e2b543d8807502fa2b8208eca1102332f7c11440758b3e2b5c2ac8061080e0a7c42985af00e9043656b820518d5008e403802315c1022e732810c809b11bc22a856e806b078c0454023806a2b94011837515d60eca011c023136200d408c81b11aee33a44fc804d05b61a643c58023113a2d7c08e8cfd122e0ecc46088bd068205ac4e687c50f96230445e83411da2227470a8e8f13f21a643c58f031cca37fc4138bed055e285c4a986ab0d421ac43598a2d14461d9c5788c770c4615cc5d884d31c0e13043d2840d028638ac5dc88450dce0b1c15b41439c3a3b447978e65016603947388e87168a2a643ec87831df63bac1458ee0804700d4572859f00460fe408e80f9091a01340a1818702d6209c50b8a33054a001c0de81bf007a2a5a0dfc0350c8e2b920a1c27f028614620dec3f90b3e0b2414b84310379061e38b83410b16000447b8094823b04640be8ad503d204720becad50f62293c49e81e912561a8434d816b0a321c5c529415581462964130411d95aa193408c87b1149e24f408e83f70cc61cc43508c1f19590476003802307f22b5432681190f62275c30a8a4f006a2b945e285bb183e1a8434d8a6f0d52162c13a83e116821c02045c3a705b9013608c804d0e4e00d4572847f01161c5408e82b706ea))) (q (ReplayFast.packedGroup 6 0x1d5c21a80e91c0e245c56a898b025a33a4336852b013e0f6c1848bb512923c0c0ac8293052230d443c8541030e068c0bd418782fe22fc54880070b022b7c1fc8ad512920dd456181e10c9618544928735177e1a8413186f1066632920bfce651c9e39647368ed101160e3c77084530a8e09ca0bdca3307f23c0c4138195143a14a438585a108a6017c1ba859f088a02a429b41758d4a31da096cad50c221ed447685b715f1014e5da83f915b21cfc3e385ad097a1fdc1ba8645049a0904123824b03b2078c096402d95b2245c0ac8ad515ba04a47328adf0a3a250427a818d15c200cc61f8bb507f20c3c281858d085e10b40118e4f0266014c2c28587161a399470a8dff097a159c6bb8d3718c22b7c56c803319d20e1469f8d4d1aaa1d5c7038e1d016639647368ed10f0a0b6447e8b8900161e545af8bed086a03a4045838f089a3bcc2c48ad500362ed44c58ee1117e01ac44281751aee159c6a68ad5138a2b647688d3718c20a4c10f8c35129e133c67e8c77181200b41f641758bfe3174604888902be3b9c76a832d0ee231d41ed834500ba2f1a029cadf15b200cc56a801b176a140c25e815909ea06342358827131633a428e88bf152210e4029829306ee0d845ad86151446287c34d84910f2e2c4c1a0405382b2006c2338adf1aee38546ff8d3718c20e1469f878505b223f45c48bed1a9a35541dd800b0f2a2d7c2b38757086a2b6448b8ee11da230d467e83890cda133c29583db11ca027c3518e591cda3024444815f1dce3b541968771066231d40298adb0ba904ce56f8059098a14b2095c73f08fd04a600d83e315c1049e25f8ad4823f252c30584130d19042e38b834109a2103a084c8210a1a1cfc3e3834106e1038669b80b30f92173c0f583da81a72b544a48ad91de6119c2258b7710f2185454140d1904a124204fce1502f6246c07040579cda151c1b3401b95be2b6400d8558805b393c15a401b803600b4572858115be2b6456b805d01a2034c585824e807f1ed43878100805b2b7c0ac8ad7007e101c00d8ae515b2018402b8501013e0a7c0fd859f01562f340168ad900362b9456b8add00ae027c403402d95ae02ac51c829f15aa25044138b930cc21f7c094802d031e0a4c34a8a1681cb14040ac80410fbe1fac0c78afe813f2b7c20382fd085618a41918a7280af2b6456f801b15ca2b747478d7715aa245c0ac8ad7007e101c732858100c231e470a8ed118c21e1469b800b05b237fc1c88567053e07ec2cf80ab090a2f344d085e900a23c0c403882719d22e4c156866111fa204c3c58565037233f45f68e0717fe0394093843518ea0b3404582f1081a061a028c35f15d615c2024cae501a2034c46f83f0807f006c5728049013e17345a985c90b862b7c56b84010b022b6456a894107ba0f84413815900ae062c5e980510c2a07ec01f86df177e09242f18263065e329450e80fd01d628cc1e4405780362b94024809f02b20f841ee8ad512822d4c2e485c315be2b5c200858115b2018414f81fb0916042c0cf8107086215bc486858f04ae09243f1864504620a4c049846500ae0e2c095409f813e012400d8ae515b22b7c2978ad515b22b5c024810903162f4c30a827d15be006c572850315c220844a4809f02b22b742008581104e07ec01f86df177e310c0578249124a08a425387971881042604f804900362b6456f8ad7080213f4258409f8092006c56b8ad901a60344258404b9a6e27bc157404989f22b5200dcad915be2b5c56a84710266027c4c58add02fe012c56f8ad702fe100409982fb13162b64238829f00c22a7c57088b900d60bbc0ac84850092006c1ad8755069614a40de404b8ab202ac069804b15be156456b840100c228e412c805d053e066c0848019015a1d045fe81671709042656b829f11162b7c03082fb1316105444d843e8097012c0fe861316d2106c570404b8a02056456f8ad70802018451c829f1676096417d898b1116012c00c8b19023e121459987410b46161c0b7827708dd012e12c8adf0eaa120402540498a02056456f840105f60a7c030810903be09b40b085e7128a14f40ba877503a60a4441789dd05ae01241a7852706b1042613c810914010bbe0fe81fb0c3106f616b83951145066e0fe85a882ff2b8445f83b282132b7c20a827901fa329204fc13315b22b7c56b806115aa14740a4809f0802051c1868658813f262c56f8ad7080e2b7456f848902b2147417e8ad7053e018429683ff06b6077404f810915c222fc6168839106e28441f284d10b12261c4ff413395b22b5c56f80610266062c0c6818f0312262c36d852902fe100432c816b059e0d1a0bfcbb515c104ce56c8adf15ba245c0bf8c610f0a34dc16c847114be002c6ff879515ae0a7c2b38d4d00c231e470a8ad506ae33f437083bd1a7e35545c4879d17da0d940cd8ce90cda14ac53384351aee0bbc07283db0266396c56f8ad708023c0c4c58159053e0184768882715c222fc72787730d460b740018a9f0e72264c410806b03fa1e7c24281d3037a03c21b2cbb515c1066e4c58a310e1e23b42d3882b03350d5e56c8adf15ae0a7c030851d09ea05241ab8401061e06841a5836515be00cc5704365898a0774515830d0dd50d5e5da8ae086272ac4142419b89a216a20bfcad915ae0a7c56f80610b0207ec0ac848d080e) (q (ReplayFast.packedGroup 6 0x178c5df407195c2315c00d406f95be0fe40ac8ad515ba17242e181fb0b022b643088a310e1e1ed41b18127177e286c378809304c60a9447c8ca5034a0674164821080d31f5c5fd807080cf07f41e588f90d3e2dea01acdff0036385456f8ad91da231843c28d3700160b6456a8ae11316291c6748159122e0e1469f88fd0f2a159c56e8035097a35345c48d5516be2fb4034806703fa18ac1138d77152a2a6c3ab8e07086a03a4084801b15c200b456a8bb5148e056456c8add006a01a47328dff00ce35dc69b8c6119d20e1469f84bd1a9a355448b84e315be13640fe8cfd0cda14ac04f898b09d6393c72c8e6d1da21e1416c88fd1712002c3ca8b5f1c2a2fb42b38757086a03a4703808b071e07dc0fc88e907f204cc3158a9b152a089c4a48ee1117e209c49a897500de2a043fd84df15e201cc51180d106ed04267818cfd0cda14ac1ed809f01160e3c727800318ea137c540897481a31854428406795be2b5400d8ae1176a00b4523815915b22b7401a806907f238546ff8d3718c233a41c28d3f0f0a0b6447e84bd17122fb4005879516be35346aa8567122e262c4a48ed1117e0f844138b6d087203444c58ae1006a22fc21c801b15aa2b645da802d148e2b74413893500120f5c1ee8adf02b201a41fc8e651c2a37fc69b8c6119d20e1469f878505b223f425e8b8917da002c3ca8b5f1a9a35542b3891712923b8476884e309b213ac2e585c5187e04cc2358d771c9e019c3ab85391c0e03a470e80b3011639641c78e6d00e600a41bb8a23143e185442887970ff601ba068cf03013a33f41b0866d10f214ac5338e07086a393c6bb83db013e1a8c0458003066231d4030829f0156173c2a385d502262ccc0358ada80e735dc56a89491da234dc6308c35099e132467e8c090cda22241ed815f18ea0fea034cad51316252454f88b910421c1430c82ef087227a4035810b0e8e1d242688beb0c0e287c08f403595c222fc016855d1696158c56a801b15ba262c0048827126a027401a82930f5a1ee401488f90a2e29ec0498aa90eee1e5c0ca863e806b34dc56c8e151bfe00b456a801b15c22ed4523891719d2153c2b38d770ac601a46308add169633f433685c90b862b7c1fc856103c201cc1ed8155006a39944a483dd1c9e1dc476883851a7e29a43c282d911fa1e2c005879516be2fb421a80e91c0e3874070808b071e3b845fd88890fb6396c73681590b02014c7818879186a119c77d866f0a860aa42248ef71dce3b5419684cf026a01642878369069501ce0ac850d0e7e1f1c2d68ba30bd606ac50383410c2a0342034c01b07c62b82033c5d5161a164c0aa405384d61dd201acd4d18ea0cc445885e8805b00b401a8ae503f500d66ff8ad915be00b45708c6115aa006c0fe85a9044e2ed47708ed107f2393c01a81fb03f238542b38d771a6e33a41c28d3f1a9a35543ab8e071c3a262c3158a9f1cca2a6c54a878500160e4416c88fd0f162d7c29c8bed122e2b7c45f8975104e24d45408cfd0ece2bc426f866d013a02cc1ed851d09ea06345a382a30116396463a86a3004a39b45fd877103be222462e832d07bd00d60fe8227176a262c56e894902b22b7c3e385ad097a2a842868a630c5e1fdc0ff8203104e155c2b48503117e0424554876906821ee44748a7b05ae088447d8bcf194a111c09d861b0fc6290c5038a1c805b00b4572858115c22f841d98aeb0a0900b656c891700362b740948dff1c2a2b7c7688c610f0a34dc00582d9005a3c0c4c58cfd072634fc47e879515c22ed41fc80531a9a2e242b38d5516be2fb46bb87571c0e10d4074812d19d219b429583db013e022c1c78e4f006a063c36d8069005a262c56c8035031e1b6c294818b025237fc56e8adf00362b840298d771a6e31843c28cfd072634fc6a68d55122e2b540968ce90cda14ac04f85670eae381c70a82d911fa2e245f683db0612002c3ca8b5f086a03a45da83f912923c0c1498291186a21e43a58541054a05fc11b859f088a02fc0e280a905920984107806680d305ec56c818903160bfc0c781590b02167c27888f9088a251403981c5104e051426b87e500d2019a0bdc00318ea151c0e3845280cf001c44d40359c9e3b440948d3715b231843c28add005a33f41c98d3f05b223f456f801b15c2014c5c48dff00161e545af8e1517da35346aa85671aee1d5c21a80e91c0e245c56a898b025a33a4336852b013e022c1c783db176a252478181591dc2061c0338e4f1da204a469b8ad918c21e1456e802d19fa0e4c69f82d911fa2b7c00d8ae100a62e246ff800b0f2a2d7c70a8bed1a9a35542b38d770eae10d40748e07122e262c0968ce90cda14ac04f808b071e0f6c1848f03006a160422f80031de631d40e3817e806b13fc0c38e4f1da204a469b8ad918c21e1456e802d19fa0e4c69f82d911fa2b7c00d8ae100a62e246ff800b0f2a2d7c70a8bed1a9a35542b38d770eae10d40748e07122e2b544c5812d19d219b4295809f01160e3c1ed8bb507f225247818159010e251411685e9012631d4459800306ea167c561803502f5019e407806708d6068c2c0800303b6114a0d1cc5d07f23b44043846704f20f4c30183750a75061e0948d3715b231843c28add005a33f41c98d3f05b223f456f801b15c2014c5c48dff00161e545af8e1517da35346aa85671aee) (ReplayFast.packedGroup 6 0x169417f8627179e10941858351000900b61fc82d50a46108c21e841d02c601942c18969139e120a00fc18902a1005600a868f15a9005656c8adf00062b84011852315ae018400a802d03c6007c37582d5140a01b4576402d95b2000c570802c803f062400f402d804600b40c58189079900b60118ad7002a00b40a8829f15be2b5c20080610a46067c08383a507fe029c474402d8dd606240a84027921a09e2011c8bf0765007e0b481d680372b7c291805f06220bd2002c5f3059609e2001cadf15b22b5400d801f005a2b9402982fb13162b74570800300b20d6c02088f300d2226c363802f0fd62b7c17d8ad500820d6c47986c715ca016444d898b05261c943464003805a2b94039800303fa208a001cad515b2007c013801b005a2b94029807115c22b7c4c58add0dda01cc2c28587004600d43f5861519d2096460280931e060d7470a8c610f0a34dc16c8d7700de1e343d088fd0f16159c69f8d4d1aaa1d5c5f286af1cca393c0f782cd122e271476889491166182c67e84cf0cda23941ed838f0672000c00288bf02ea2a42017cad50f6a141c346402384b22b7c1fc82fb0a02056428e818d1702008c61f8acb0fd60d643f1803b0a5a329405181b703760b3c0174073804e014c56c801f04b22b7c17d85e307f22b540ac823303f207dc0cd88a50fd600ec30980e3064e3292013c0270426014c56c801f00e2096456f802d15ca262c56e8ae10dda178c1498291051201cc01a8ce91e060d7470a8c610f0a34dc16c8d77003601bc3c687a111fa1e2c2b38d3f1a9a35543ab8be50d5e399472781ef059a2b5448b89c51da2252461a8cfd099e19b447283db071e0ce40018005117e31dc4a7806a80e7161456c8adf005a2b9400f805305f6262c56e8ae10dda0fe428e802306b214b4652805f059e238405482610b5622fc035402785262b7c00f835d1c2a31843c28d3705b235dc56c801b005a2b94037878d0f4223f43c5805313162b7457086ed0ace34fc6a68d550eae2f94357807104b22b5448b89c51da2009c781807303fa066c0fc81f7083611d44308ce919fa27cc336827907b6028c72783391c122da4351808b04b6000c0a383f680e7009c149805315b2007c12c802d15ca262c56e8ae10bc6006c0ac822f01262b545728949050a2efc3038725107a21345218a3f12de278421c894b15020aaa01ac01b005a2b944c58add15c22b542db85a90e1e165c3a48235102a1f2c01a402785120a44149805315b2007c12c8adf005a2b9417d898b15c2178c1fc85010a3a06345c08023112201cc0fe8a3d0c26106c44688611412017c01d8b41004e00940ee852d02ee0b5c0f283a906b20fbc4ec4073803e2b7c56c802d15ca014c4c58add15c21bb400d8b8104b2178c2808159045e024c28e8023031a0a24148829307f22b541428a710d8e225432580cd03ca028c30e82610b2603ea038c02d15ca262c56e8ae115aa006c54f862b0e921d1c228406f98c21e1467e839280d32e04396406783fa2b544a48461177d014e0168ae5176a2b82025cadd15ca2a8441f8bbb025500d6572898b117e24f401a843914ae32b201aca810f8100b600f8adf15b216040ac850112862b84016803505f6140c1f4804b03f6014c1fc825906ea167c0e1884b03c22b544a4806700b20d6c3ef889b0479019e56a85370bc602a45df85d30df9014e57083e30035012e56c8ad50036007c01680e515c2252456f804b006a0fa4281850102b216041fc825906ea014c0e185e303c219145df8aff0c2a063c325405395ba05640638821068219dc57f882b07961fac50b80630656267c18f404b95ba1f1c28081fd16fa298c3fb803b067d00d65708ad500362d94732893d1d1e2b7c00f835d1c2a31843c28d3705b200b467483851aee1e343d088fd0f162b7469f8ad9122e05642c08ee11da20ecc5da8a0315d622f44608341006a35342b381fb0b3e2c8c6aa857101a61d5c7818cfd17ca19b435783db067229d41bc8e4f1cb100d656a8add0cee11fc57f860700cd00b65708adf15b22b7401988068053167c0b8401f95b22b7c016803515c201c4572859f1cca07ec56a89490b0237fc00d8ee11c2a3b4463087851a6e002c16c8d770722012c2e685c30b922d4c1fc856f1e06212c0ac891719fa014c1c98d3f11fa1e2c5af8bed00de33a4069866d0d2e381c21a80e91c3a007c03980691c2a37fc56c8ae115aa2b7c00d802d006a01c4572804b0b9a245c69b8c610f0a16042cf81fb0ade33f41c98d3f1aee25245a9884b00de33a433686971c0e387416c88fd0f16002c1c88b5f17da10d4074815901a6014c2e485c31e0639947708ed11c9e01cc0598827078a022c72c809d071e39b41db8add15aa25245b3862d026a00a42878101186a063c1c484ce80d302cc1ed808b18ea0e3c034401f83f6006400f809f8c3a14ea039cad512922bdc1b585d50a960a4c43c406f95be0fe45a98add0b3e07ec56c8ad5007e0554037404b98c21e1469b800b1bfe2b5456c8adf003600d457080711aee0e4456e8ae50b3e07ec4a485811dc2385476882d91d1e0ecc4138aeb117a2304591884b0ae20d041798159122e3c0c2508ce905b633f4069866d1a7e23f4025869716be2fb4703843501d2387420687d7054e0aa4150866f1df622245a2808b016638ac2e78547108a)))) (q (q (ReplayFast.packedGroup 6 0x8c0288b531096008c00a8ae500a217340018a4515ba1c3c556405395ae2b942c0859f049e2f1c21880550649014600a8be10045013e13a85f70fd100d65228ae50b0215b45a1842b1559008e00a8ae500062b6456a802315c200d45228831127a12e45bc85d915ae016c425403595ca1604215836d0ddd008e56a803f15b9005656a8003002a2cb45704015800a000c56c8add002a008c56a8ad715c2252440f81470a02056407a82ed0d5a2f5415d898b0d0e13444f0884d145a288c13f86430c7216f406f80af067e118c19589f5097a10e431585ab15360a7c1fe85bf0d8a06dc51c402395b200540028ad715ba2b84011820b01fe12f2011cad515b200540028ad7028e2b844a4818d0a02056456e800301ea00d43ef8023132210ac216842f0dba1bb4375827f0c2602940278ad9000a008c4c88ae115ba10ac01a818d0a0205643ef800311722a7c035862b00ce09bc2f182c1144a0a6a027c3fd05fe18f43a8853700c6024c20d874709a22674303888f0f2e1a2a011cad9031a00142808159006a1f7c001801515ae051c57080f5060a2b7456a8a451316013c1fe805115ae005456a8ad90006001456e814715c206342808159006a1f7c522804f0e92008a028c341053e014444182ff00a613742e2805f15ae051c44182ff01560ff407a81fd09a2222c29b83cb00c6041c23986eb19820afc162812080bf2b5c055815908361c8c4c380f30d8a118c407806504f1014e18284f3057e0ca43f0405195c214040ac873f0dda16041718b7d0582261c22a404f931622e454f821707860c74035816f11de22442658a250c9e1334309829f050e09ec3d181f113c900d60018b2715b900560018ad517062b82002c003000a00540738b050515005600a80030b222b8200acad9000a00d400a8add00062b540348ae1009e2b84001857915a9013e572859b087a160421189e3092e01bc02f807f15ae01441fe820303fa144407f83dd07c2013c51988ff03e612cc2f9812500a601540388110809f207c52282ed094220040c7871706820adc4018b130cae02bc146841f01e6013a038c2a50fed01be57281590846160440f8c2d0bb222f41a08a4516b2285c14b857511fe0cd41e5848f02f901b64108341142d01a60028ad515b22b5c3a280fe806b2b8456c800515ae03fc56e84bd00062b7400a8ae115ae2b5456c800501fe108c01a8003053900d631f803480bf2b5c1fe8965179e0b4c375405382b21f8c13c892f00aa097444640518a420cda01ac8bf12921cfc40f8b6d15a6254401a8a2d144617442618a7b14ee0b4417383cb10d22f6201ac949103e13bc2aa8867143a297416882e6802b2b5c002800315b22b54210851515c2252401a8ae50b0205640c684f517ee2c3c31481f3095e014c09880ff0b36207437785d90fde278c00a805110e222f461f81fd0b8e1704335890113a2239a029cae5043a108422d833b129a06fc18a83170706036201acae115ba2b5c002800315b22b545c180ff097a10842c0821d16960dd42348203037d00160018ad5000a00d45708add0f26207c1768534806b000c01a8ad5084d00d656a800500062cb4570402f91aa1fd2002cad90006001456b802f15ba00d402f8a45103e01a4620871705da2b942a4855b086210cc3758ae102b216041fe8b8700a62b5c14f80ab00222f343484053886610a413f805280d300bc57280050b020dd4282405f805e2b94002837515e9014e0088b0a806b000c0178ad5084d00be56b800500062b6456a802f148a207c4c58add0d5a2b3415d82ed02b22b844a480f513c21a1c268893b04fe190c31c80df015e18ec01a881f0d5a03d426882ed0d0e18e432189e1129229144c58acd143a0a7c54f831b042e299417780790c6a22bc2a989a9022900d61fe841b006a2a843768763070d00d6364801105fe096c1cc80e3018611ea017cad7000a000c56c8ad515ba2b8407a829f029200bc0ac829d031a0ff400882ff006a07f439f84d1111629144c583cb00c61a4c51c8b3b0dd629043be86dd11c62ccc3d1827902de02b42a289d2806b262c56c800515c200bc001829d00a6008c02f814900220bfc56b80ab07fa00d40c68159053e03d456e862b08360f043628341130e06bc2dc8065836e16ba02fc03515c212f456e402395ae052400882ff01560ff40c68159053e2b544a48add04fe231c321877d11c21b7449d80df11c617d4319892d01862ff41da80230745014e56a8ad715b22b740018ae111722a7c01a829d053e03d44a4805315ba00d40cc81810e921162029c0530e8e13444ce86070806262c18d821703e20f2c0b7827b08ba018c175864909b618ca029c8b90c3100d65068004805f000c5938adc805b1b140b0869080471f8c23181f4800b2b544a08003103a0014572858115ba29440ac802315aa000c002842680470bb45228ae10bb222f415b83410796072c2bf885d0b29005608e8b1c800b2b540018b8315c1000e56c8adf0006148c0028ae50b02108c21e801505aa166c01183f9003615bc10188e905ea0d440164023800a2b9400184230b022b841d9836c802b2b8462b8ad900060014572843d084616045708adf15aa2b5c00a81410e2220ec4748c2d06d900560028ad5000613e4073400595c22b6456f80030a46008c00a82d507f2006c0b686b7003e) (q (ReplayFast.packedGroup 6 0x2b92026c8291239012664e8002808f0d3456f4011801e004201fcad715ba1f1c4af8c3b118222f41a0872b0202060c30f867d080900c64a08a5a805f2b8454988bd0fe1008e3a487fc80172b6467e800a800b008c0fd800480472b840178ae500462b740d6402f80462b7400b8ad88043008456e402395c2000c00281fd112607ea005c917064100160058add000a0ec400b8ad8800b2b540058add000a000c57289811452014441380310db22b942528ae10bda2cf43218355138d00160058ae515ba2b5456c8023005e001400b88cb06bd00be0058add15aa25040118ae512f62b8457288bf0b62215a011cad915aa2b740058ae500462b7c5608017000625ec183802f1152235416f402f80462b7c40e8ad512822b6456e800b15ca2b0400b800304320c1c4bd802f019e2b842f688bf10ae1fe458886490c1e134443186d317b205bc433885f0a1500be56c802315be002c5728add15aa2b0400b8003060e2b5c01782de80472b6456e800b15ca008c3998739002d008e56e800b15ca000c01183ab15c1008e0018ad90a3a002c0c68389004600fc0138ae0807f01745e385ab0cbe2b82011cad900162b94001897b061e147456e8ad5128200fc57085ed117e215c3fc860f0c92190c0118747002a16d440c8a2904462cfc0e8828d10ea026c3c4403f95aa002c5728add00062b5c183802f05bd00d60b08048804f2b9454f897b150a22e40b2402395c22a14366400b804e2b740118adf00162b5456c803503d2046a01ac7b10e2e0f2c04b86f0806326144b7402795ba002c00b8ad880472b74005802315c206b400b8ad88047002c56e8ad5008e2b540058add15c22f1401187b1129219344108bdf006a2b5c2008be116a600fc13f80310f361ba45388729015e303c56c82a5091a24b40b5806117a627cc5588b0b004e1962023cad909f2005a01fc82106821c8a01ac0b506821c8a011c01715b1008600b8ad880372b5427c8ad7080228a44bc80510f62209c19e804f0c820c4a005c00315aa2b840058adf0036002c56f800300461734270401b8ff228a4277894902722b7440f85d91406020c43387150c2d002e56e8ad515c2000c3fc8a290046006c02a800b0042002c56b80230b9a2b54001897915b2018456c8a2915c21fe44a4805300a20fe441383dd167e265c65789fb04ca25bc0d88ab5115a0b5c52182b7008d00860868ad880370ecc41381d11186230445f82b7004225bc5ae8af480172b6456a80231aee173402a83f90b8617245a98ae11292000c3fc8e4f145225e40298e1500363b8400588270006008c57083ad15aa00fc2e68a2900aa2d4c4bc83f90b8617246328a150c2a303c2cf81e1009a192a005c59f03c2209c6ff85671a6e31843c28cfd072634fc6a68d550eae381c70e82d911fa1e2c00583910f3a14e40748bed07760fe40aa891715aa27147818e651292000c51480c50412262450a8ce90a521c2c607866d0b422f1c267853701c2018c63b8331006a173c2ea810318e5006e0018a2915c21fe456a89490046173402a8b5312f2014c1fc843d0a46166c16a8583003605b405f88e908760d442f984ac80ab2b7456a8ae10006008c27c89790b92170c2e6805507c62b8202acad915ae28a43fc894900a6014427c83f900c201541928205014205ac1678263069d01564108ad709f20fe451480c714c22c1c036848706820a0c41d852906e20d1c15282cf072e233a029c3191879014638b882b1429013e56c8ad7053e287450a81d3181e059c0b5840101e101260a98b9e807725bc15b40238046000c01d8adf09c2283201dc02317c22b6456a802315ba000c2cf83f906ea2b8401d87f9129222fc54286430aa2140c4bc88270fba27ec10483410ed21c2c1d188fa808f2b843fc809500562c1c3218ad315161dda01dcae1117e09c201ace591cda0b7460483f50ee20cb40f3402395ba000c01a8023145d00d64d88ae080472ed457040219292260c4c2827517d623c200ccb7f15bd005600c80208007005457281fb002a2b9456a8003004600d40238b5315c217345228add0b0200ec1274021804222045958c72808f000c00a8023006a2f8201dc831186e30ea01ac89d15c1008e00a8ae5000a250c280800315b22b5456b802304062df40288add0ba609f401d833f05ee2a74570871504d1008e56b8023002a2b94002894315b2000c56a8add00aa01941f4814706ea0ff457080350b9a172402489910866152458580990bca029c049839f01e60e9c023818f06010126002801515ca008c64882c10b02056423e803515b2019402a837500a62b5c57083fd0a022b541f0893d170e03943f1805f04f22bfc060818f0dfa2efa023c5010b02192c05e8046806b00545728ad9000a0194001805515ae008c0a38a4506ea014c57083fd15ba250c28081590b022b5402d856b00922d0c26a8035136a09fc2f280a70e2a063c49e82b70682024c087804f100a037c36886d718a22e3a032c01515ca2b740018ad510622e4c213884b05da26d45518ae080bf05642c0808702ae324202ac00300aa2b5202dcad7028e2b941f489430a0205642c0872d08560b8c0c6814f0ade15b41608c3f0a12146c0b9838307022bbc3d5814b07e607340e7848504f101562bc8ae080472b540118add0f6a07f46364051828e2df2011c01515ca) (ReplayFast.packedGroup 6 0xfa015c00315ba00ac215809315ca065c2ce808b164e2b7a015c08515ba0104572809710461d243a385b515c22c8c49c84f50abe03d40158ad709a21b8c055827d01062ca407e813f073616ac035408595be0fe416484f502b20c3c33c8ca515b101ae4c5806a8107000c56e804115ca025c41187490e8e16d40fe8ae11646023449c8589051e1fec07582bd020a26ec367808300060a3c56e804115ca025c5708b23011a208c0fe89390b121fec4dd86cf057a02543d58bd1048a262c04283f912e5020e56f855f00562b5c371808301560e6c12287aa812f13d40ac871911dd02562fc80028127000c2fc86dc811703e456c4073950a2a840394083811e179203fc25b11d2243203cc8cb15c901d656f84070da9010e02280430e1901ce39f89668063086c334803114cd01c607a868680df2b94550883e80db2b9446a87490e0501a601d802880cf13d4172400d8b02003202bcc0f18562b62025c0bb1715000e014800280832fdc0978628807f2b6401f801b15be00142158200807f2b5400b857915c100a60148adf002e2b842bc8ad480532b740208ad515c224f401f8017003617341338029157220e408c4041800a006c01f842b04022b6201fc01707a9009648d8e65004900ee0778ad8805f10640368c7f06cd00ae49c88cb07d5009601281c91cca393c57088e50572015c26740259c9e086c48d8e4f15c2239415c837f0bb9008e50383e711b1008627a8159164a23ba00bc017003600ac56f8ad915ba00cc5704017802e2b944c58ae10042008c00b8ae116e20082011c003150e11b2010c0230042000a011cad915c22b7400d818d00562b7c28e800505fa07b427b801715ca2b540a488bf0f0e008c30781fd04b200542f187e304f2098401280350152238417f844f05f100ae56e801715ca00ac0108003075a2b82015c02100062b746548ae10036001456c872d15aa005c572802100062b745c188bf112600ac30781fd15ae00445e386c905fd00ae572897b15aa22fc5428817106601d200bcae1002d00a600d8ad50e2a284457e40178036005c2e68b5d15aa2c8c1af401780360014215801715be0bf44558ad8802f00a456c883115ba005c5908002805307ec00d8a2f15c2006c56c818d000a1cb4215883115aa22fc01484f3165a243c56b800315ba0eb455289e3005500a600d800515aa0c145c1401b805200bc00d800312f200145708add00ce0bec01d4029803600bc0018979000a2b840148adf05f600ec56e402995aa2b8401f8028805f006c017800300522dc4570402f95c2006c0018add136200bc570801b000600a456e8ad907560dd42c08035089e093a017c02915aa1d1456a8ae1127a006c0018029005e25e4002806715ba2b640208aab018e22d42bc8411042a012c002801b005e000c0148ae116e22b6456e8ad5008215e4033893d0822031c10a814715fe0184170806e809727ac49b84170df21cec4ac804b02022bcc161897e809700bc0308371054a127a020cadd15c2006c001897900762b84017806715ba2b64025840700c2001402082e10036000c0148ae116e200140a380670b020394034815904f2237c30e8c0c80df1604072806902b209e446f808680832b54570893d0052006c0018979148a20c440b871b06fa26d41768a270c86230439e8353088624c4020822516ea257428f404b8036000c0148b71005e001456a8aaf1432012c52288170bb20df2033cad515c224f400d800300522dc44bc8adf148a20c440b8add141e278c2bc837d136a06c41768a270c86230439e85d907fa0d4c37d8931015e25744a8804118b2147c48985df154e0e82025c37507fa097c16a85230b0610da020cadd0f861eb439440318b9e151c140402f805e2b8456a8ad700ce00a2017cad7003600bc014800312f2012a017cad500521d14570801b000625e456e803b005e2b84018801b000a00a41fc837515b209642c0815901ca09e40fd809e80632b5401f8028805f2b7c0148ad5007e2b82015c1fb0b3e2f1a011cae500461e1a014c01b000625e456a8ae1145225243fc802915ca2a1416886d91756197c4e3802b15b900a65708ad90036000c0028add09c200a401789b08053006c0018add09c22b7c0fd8ae10ff22b544a48a2915b225e40028ad713620fa441382650cb6315c0d88c9712de1c5c3858c0f132e290c15b859f038609641fc8375005224d400a81e10a6e0a9413c85a1015e0a3403186bb0d821b0c4a58a8b041900be56f814307d200ba014cadf05f607ec014402f80c20bec14f81fb0b3e028412c888b02e218c428781230081006e00d806f15ba00bc0188ad4805f2b54570893d15b201e41ea882708ee2b5c0398070803701fc56e826515b20a7c037807900c21c54017801a80ff2b5c017cadd00de2b5403f8717010600bc5ef408395aa233410a8ae080ff2b7456a806f00fe1cbc398845115c101fe56a87b10e4501e656a8adf0af22b82020c35b00821daa039c943000901c6030829f0802001456a848d028e1bac12d8659127a029410386e880df2b7400b8ad880db216c340406988620dec17c405d91120c0c02e40659c2603da02ec05d00ca0f3a01dca290766209c028803a80cf2b7406384510306070438a8b6a80cb3bec1df405d9e060aca02dc539059901562f08c1080a72e5456b404f8872))) (q (q (ReplayFast.packedGroup 6 0xfc131801d00b201240f1803d09f604dc03d4023809630ba010cae111820eca004c939104e002200fc18d0041006652284e4802b23ac001401195be06640c088548017006c5198a9680131024494400783f627f2002c015004e2b84014801915aa2b644038069139a37fc0088e1505b6245c01d8c6319d233f433680551a6e11e41578bed015a0ee45af8b39104e02d456f801501f23b440118e65097a025c6a685670bf212540058e4f14ce00c448d802500b60e3c0048057003e303c38b8715000e020c0ac882715be0fe40008373059e17c41a080b717fa02ac5e7807702761f8c14685ef0009007e12d861300a2007c6bb888317f2112c77083db0c6e00d402e802f18ba0ac2004c0291da2201c16d8ad9122e00ec00c8c6319d233f43368055015a01a469b8479055e0ee40088b5f0046399456a84bd1c9e353400589cd1bfe38545f6803100b6159c5338025071e246c041882715be125449a8009002a17e400380971672013c05a80f9013a1b6c5d581950a5228b454b8af1008a1f1402880011336018c3a982c70055014603480491c9e174c12d86130bfa007c5fc85e918ba3b8431b836705620172014c029004e0052014cb39104e0294514898900a21c5429f8ae1169a2cf403589c70ed1008e59c899300ca2d8400a802715b200b400c8ad50e7207f403c88dd0b12056457085d703aa025c1f1879f08122b5c29480cb05d20a7c11d82ea8033209c5708b39003206640c08085048601b411c8089011a014c001801500222b7c49e8b131262009c56c849512a61aac04e8846803300a40298003167200540088023051e02cc030871515c200643158027032a2b4456c89c9152e1b94076815b166a01ca030cae100a6004400a800300462b7c59c8083127a18ac4ba804f195a0224045802715b212544a9809d044e2bc2011c02915be0fe459c81fd000e2b8400c8061000200a42fc800703fa2b7c1fc8019127a0a3c0ac8bf915b227342e980a10fda008c65284471742026c03e803508be1492030c3410056009c1478a13032a2b642948a970092125407683d1180a0b24310405396720054570808310da2cf40378085004e2d8402981850151014e13a8999138e014a00ac09915c100465708831012a0054008808500e100464188095014e018405180b91672106c56c86c9053e004400b40b9897a2b82053cad7014e2b82030c25515c1008e14781e312ed00165658023000900fe01f806900c102de2cf80b715c9015e3878056816b0a3c00d40b38b02208c572407f90962ce2032c07f0d1100be0178064815f0a6401fc03f003502b667e8069034d00ee67e80691a6e0a52014c03b005102ae57287490ca1006600c8ae480e301c4572404380862bd2054ca5515c9029e2c88ae4814b1f7457240a38b222b92050c45715c900260048ae4813f010c2584099976a2b9204bcb6d15c902564db8ae48127010c282408f808615ba046c8d515c9022e5408ae481132a6c57240858e922b92041c8bf15c901fe4ca8ae480df1d1c572406b95ca1d2446386fe803301ac593801880d7262c3878bac80c303e414781fb0b021814006848d15122c2c03f405394522872021c04315c1012601e8a968087010c4c58add0036201c1478ad9009230ac01e8c0f032a2a5a024cadd0086201c45f8a910812014c56b8bb503f600b40ac80430036003456c898b104e0a3c2c088f90c8a021c5358049142e2f5450e8c0f15be14a417480b91022324c241813d01fa011a024c00d0b0228cc54b8037161627d447f804914f9014e56c88bf0766164454880530ac60f742e4855d0b862b7c021802d003617e414780f90fe6191412d82630be1014e0218827127229e42c88adf117e0ecc2c0801b09e217e407c8b0a809b1604215886b03220082021c02715c222fc1d9402180060a3c010402d807600a2008cad70022032c05580c9005900ae2688ae4804f009c56e4015802a2b62013cad9002b00545728a0c802b009c034828f031a021457088bf00d61624045802b00d2009c57088bf00d61624045801514d617ea00ac06f00c2009c57088bf00d61624045860f002a010c505804d00c2009c0218ae1117e183c505806b0b1200740bc8591075e15ec56f404d84f20224019859115bd00ae015808302b213d44118bf9146a1f8c00088a103661d242688033180a036c06e870915be01340294089851e06344ad406b95c20214021806b00d2009c2fc8007051e056427a8a0d11c21b74450889311c60222035cae100d2009c147818d005601ac0ac84f5166a08ac450809104f228d43b7803301b6037456f859100a5022e0fe81fb0dfd02260fe860480e70564115406f95c222fc039806f131501ce042802700e616442818ade80e72b5c0448441011622fc039408b8082032c0648a350a062b7c5934085804e1f3456b80f915be16445704043804e0f1c1ec837515ca2b8402180f90686164456f404395d60dd4572898b00de2b841b98027051e063417f86130506059c0a6808310ae183c3a486d315ae16442da8adf09ea00cc51480430351020e0138069051e00ac0ac84f511c222840478c0480c3018412a8ae080c3009c0418adf0a3a2b5c08b80cb0342018414f836f03b9020e1f18ae080d7009c034828f0056056427a88a10c09009e00b8003007e009c570403f8b9a) (ReplayFast.packedGroup 4 0x64c06180d501ae094448a839d15be1534455400f80022b72003c00700022b72003cad9001e002c016800300222b5c01c800680232b8456e803315be002444e400f95ba003c56f800915c224e452280110dea162c4c7860903962174469400f80022b840198ad880170a3c001400995ba009c0004007885600545be805e800300140038825131a000456c80690036002456f8a45143a28c40058581006e2c0c0ac800d11be021c2e98b0b003100265708007104a1fb44c681b503822b64034801b051e0074009800f03fe06240a68581161630a4435815d071a006448489cd143a0b242948a4500421f5442c81ab013606dc1a480470011008649c8ae0803b2b640038001003601a400e80f9001a096a00ecae1000e06140e082b7127220944934019946628a447f8b9713e9001e003800500362b640348581134e07ec010827f051e05640578bf90c8a009400c8adf007e03e4015801d00b200f458585c9011e098c129823f175e0bac2878c54804b008413f80af15b2160400d83750052010c03f85c91616009401b8adf152e29145664007800a2b640348341104e285c518801b1452002c01b828f005e28cc2c0800d13ea2c2c47f812f000d009603481fb051e0092017c01b146628c4024402b80d2003407c809e80530dd404940258c8a)) (q (ReplayFast.packedGroup 2 0x144a003cadd00022b640198adf1952000e56c800f001200b40018007001a10ac005804d15c224e431481930186035406b81590b02007c048822b016202040088ad700ea116c40e87ef07410046004802d0b02003c003842b003e05640058003012208ac04080b100822fdc00a8023001a013457089390c52) (ReplayFast.packedGroup 1 0x56e800515c200240008ad509f2005a000c00315b2001c4e6893915ba00040c68067008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880080020000000400004000000000000200090000004a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880080020000000400004000000000000200090000004a0200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880080020000000400004000000000000200090000004a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 58, 84, 87, 101, 154, 174, 205, 219, 231, 235, 250] 0x4000880080020000000400004000000000000200090000004a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j10.mp hpred)
