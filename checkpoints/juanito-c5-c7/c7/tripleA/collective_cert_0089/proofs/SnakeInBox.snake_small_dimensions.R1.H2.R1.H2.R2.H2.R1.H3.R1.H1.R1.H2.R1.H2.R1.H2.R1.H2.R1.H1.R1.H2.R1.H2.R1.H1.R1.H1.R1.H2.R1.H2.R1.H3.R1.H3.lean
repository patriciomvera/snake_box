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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x12b8a6)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x173ee02a0)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x11e635270)) (leaf 0x1be36c6989b)) (.fork (leaf 0x13225449885) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x105603262)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1f22043c869) (leaf 0x1722d44c895))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13866927e)) (leaf 0x1161e9)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12581a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xf8dea3d2)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xea19431845) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x13c8c8)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1b22844c895) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x134838)) (leaf 0x1e238468851)) (.fork (leaf 0x15623c4688b) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1468dc)) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x16e29c43827) (leaf 0xe3dc024e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 55 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 24 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 38 7 (by decide))⟩,(bitC h 51 1 4 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 20 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xf4de2258)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x15787e)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x125643274)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x13225c49887) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x109e0c416)) (leaf 0x1d232462849)) (.fork (leaf 0x14621c42883) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x143856)) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x1c62cc538a3) (leaf 0xdedb624c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xfddf425e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe1e43b857) (leaf 0xa213424845))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x13165b27a)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x13a26c4a88d) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x115623444)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19a2b44e88d) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x15eeb6294)) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0xe95cb252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 62 0 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 22 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 28 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xf1ddc3b6)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x17e6f52a6)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12163b272)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1aa2644a885) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x107607262)) (leaf 0x1ca33462885)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1c237c6e8db))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x13e6754e8)) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1c22844e821) (leaf 0xdc5b1360))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xfb5ef3dc)) (leaf 0x1f22e45a899)) (.fork (leaf 0xda1ac3184b) (leaf 0x1322540c815))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x12de544a6)) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1762744d81b) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11361f26a)) (leaf 0x1ea35469895)) (.fork (leaf 0x19a2b44688b) (leaf 0xbad6e238))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1546a128e)) (leaf 0x1f23d45c879)) (.fork (leaf 0x1d62b45582b) (leaf 0xe6dc6250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(prev h 18 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 58 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 40 5 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 35 7 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 46 7 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xf6de625a)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2b9)) (leaf 0x5209404805))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x128e4a492)) (leaf 0x1c2374688a1)) (.fork (leaf 0x16e25c49887) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x10ce12266)) (leaf 0x1de37c6788f)) (.fork (leaf 0x3105209411821441004) (leaf 0xb55632c4))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x14968b288)) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1015fb260)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x10a177) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1346614c0)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1378be)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1a62cc4a893) (leaf 0xc057923a))) (.fork (.fork (.fork (leaf 0xee1642b853) (leaf 0x14d8ea)) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1e2304588ad) (leaf 0xecdd2254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 20 2 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(start h 4 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 34 4 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 26 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 43 6 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 23 2 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 37 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xf0dda256)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xb215424819) (leaf 0x1528f4)) (leaf 0x54028))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x11f63746c)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a25449885) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x106605262)) (leaf 0x1aa32462885)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x13ae6e280)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1822844e899) (leaf 0xdb5af35c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xfa5ed25c)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xf21a433829) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12ce524a2)) (leaf 0x1ca38c51863)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x11161b268)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x15626c4788b) (leaf 0xb9d6c2d6))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x14785e)) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x15a2ac5182b) (leaf 0xe55c3250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 57 1 (by decide))⟩,(filled h 19 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 31 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 21 2 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 35 5 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xf5de4258)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x18ff182b0)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13b846)) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x16e2644b887) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x10ae0e41a)) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x12621441803) (leaf 0xb3d60234))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x146685286)) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0xffdf825e)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1ee1e43b837) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x13365f27c)) (leaf 0x1de39c718c7)) (.fork (leaf 0x1422744681d) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x117e2826c)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1622844888f) (leaf 0xbe57523a))) (.fork (.fork (.fork (leaf 0xea1642a853) (leaf 0x14c868)) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x15e2ac5388f) (leaf 0xeb5cf252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 19 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 63 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(prev h 25 7 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 42 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xf3de0258)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x1558fa)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x12363f272)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x13a25442815) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x108e0a264)) (leaf 0x1ae32463847)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1428d4)) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1c62ac528a3) (leaf 0xdd5b3364))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xfc5f13e0)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x108a0f) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x13065927a)) (leaf 0x1ea394718a5)) (.fork (leaf 0x17626c4581b) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x114621440)) (leaf 0x1b235c69897)) (.fork (leaf 0x19a2b44888d) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x157ea8290)) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0xe7dc838e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 19 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(pinD h 60 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 21 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xf7de83ce)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x63e)) (leaf 0x6a0940a805))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x129e4c496)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x10de14266)) (leaf 0x1c2344668c9)) (.fork (leaf 0x3185309611021c41006) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x14c69128a)) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d452885) (leaf 0xe1dbc24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1035ff260)) (leaf 0x1822fc58841)) (.fork (leaf 0x1021e43a869) (leaf 0x13a25446885))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x13f8ce)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x11be3026e)) (leaf 0x1c23644c859)) (.fork (leaf 0x1a626c49883) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0xae14c23817) (leaf 0x14f86e)) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x16e2d4598a3) (leaf 0xee5d5254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 20 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(finish h)⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 34 6 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 23 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xf05d9256)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1776e72a2)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x11ee36270)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13a25449885) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x105e04262)) (leaf 0x19a32462885)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1c236450899))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x1408d0)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1c22844f89d) (leaf 0xdadae24a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xf95eb3d4)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xce18c23827) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x12c6514a0)) (leaf 0x1ce39471863)) (.fork (leaf 0x1722844c819) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x110619268)) (leaf 0x1ae34c49853)) (.fork (leaf 0x15623c45883) (leaf 0xb8d6a2d2))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x15069928c)) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x128820))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 56 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 20 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 35 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xf55e3258)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x158880)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x126645274)) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x13225c49817) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x10a60d418)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x14622c42883) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x145683286)) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1c62cc558a3) (leaf 0xdf5b724c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0xfedf625e)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xf21dc33837) (leaf 0xf21a42c849))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x13e84c)) (leaf 0x1d239c718a7)) (.fork (leaf 0x1422744a88d) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x116e2626c)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x1a616c29813) (leaf 0x14b8e6)) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1622bc5588f) (leaf 0xea5cd252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 19 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 63 0 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 33 6 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 25 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 42 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 5 (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x12c8a8)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x181efc2a8)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x12263d272)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2744a885) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x132834)) (leaf 0x1ca31442845)) (.fork (leaf 0x104a07) (leaf 0x119882))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x13f6774ec)) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1c230450899) (leaf 0xdcdb2362))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xfbdf03de)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xf61ac3182b) (leaf 0x13225c0c817))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x13d8ca)) (leaf 0x1d2394718a5)) (.fork (leaf 0x17627c4d81b) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x113e2043e)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15a24446885) (leaf 0xbb56f2dc))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x148860)) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1622b45588d) (leaf 0xe75c738c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 59 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 98 [114, 66, 34] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 40 7 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 21 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xf75e73cc)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x10aa13) (leaf 0x2bd)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x12964b494)) (leaf 0x1c237450861)) (.fork (leaf 0x16e25c49817) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x10d613266)) (leaf 0x1e2344678c9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xb65652c8))) (.fork (.fork (.fork (leaf 0xb212423845) (leaf 0x14585a)) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2b452885) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1025fd260)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1021e43b875) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x134e624c2)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x11ae2e26e)) (leaf 0x1c236464859)) (.fork (leaf 0x1a625c49883) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0xbe15c29817) (leaf 0x14e8ec)) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1e22c456831) (leaf 0xed5d3254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 20 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(start h 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 34 5 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 44] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xf15db256)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x153876)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x11fe3846e)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x16a2744c895) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x106e06262)) (leaf 0x19231442845)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1e23a4688c9))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x13be70280)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1c22844e891) (leaf 0xdbdb035e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xfadee3da)) (leaf 0x1822e45a899)) (.fork (leaf 0xf21a424829) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12d6534a4)) (leaf 0x1ce38c51863)) (.fork (leaf 0x13a26c4981b) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x13583a)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15a23445885) (leaf 0x11c808))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x153ea028e)) (leaf 0x1f23dc74879)) (.fork (leaf 0x1762b45582b) (leaf 0xe5dc4386))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 18 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 58 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 31 7 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 39 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 21 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 35 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 46 6 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x12d82a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x2b5)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x128649276)) (leaf 0x1c237c68861)) (.fork (leaf 0x16e2644b817) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1338b6)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x12a23442883) (leaf 0xb45612c0))) (.fork (.fork (.fork (leaf 0xae12423807) (leaf 0x1448d8)) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x15a29451885) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x130830)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x106a0b) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x133e604be)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2744a81d) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x118e2a26c)) (leaf 0x1c23646a899)) (.fork (leaf 0x1a625c4a893) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0xea15429815) (leaf 0x165ec4298)) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x12a8a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(start h 2 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 34 3 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 3] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 51 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xf45e1258)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x15687c)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x13a8c4)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1aa2d44a885) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x10960b414)) (leaf 0x1d2324638c5)) (.fork (leaf 0x1021e430841) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x14267d284)) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1c629451883) (leaf 0x12689c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x12f82e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xf21d42a835) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1422744d895) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x114e22442)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19a2b446885) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x14a864)) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1298a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 19 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 61 0 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 41 6 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xf85e93d0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xb21240c809))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x12a64d498)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1422644b889) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10e615266)) (leaf 0x1e2384688c9)) (.fork (leaf 0x19226444885) (leaf 0xb7567236))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x14d69328a)) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x16e29c51887) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x131832)) (leaf 0x1822e458841)) (.fork (leaf 0x1f22043c875) (leaf 0x19a31446885))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x13766727e)) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x14227c4b88f) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1388c0)) (leaf 0x1141d9)) (.fork (leaf 0x1a62cc49883) (leaf 0xc257d23c))) (.fork (.fork (.fork (leaf 0xf21842c857) (leaf 0x1706d929e)) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x16e2d459833) (leaf 0xeedd63aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 20 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 34 7 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 44 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 38 5 (by decide))⟩,(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(pinD h 31 1 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 54 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xefdd8256)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x151872)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x11e635468)) (leaf 0x1f636c6989b)) (.fork (leaf 0x16a2644a893) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x105603404)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1f22043c859) (leaf 0x1722dc4c897))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x140850)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12589a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xf95eb25a)) (leaf 0x1722dc5a899)) (.fork (leaf 0xee19c31827) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12c651278)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1422644a819) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x10fe18268)) (leaf 0x1aa34c49853)) (.fork (leaf 0x19623c4688b) (leaf 0xb85692d0))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x14fe9828c)) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc53827) (leaf 0xe45c124e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 18 2 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(prev h 31 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 24 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 35 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xf4de23c2)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x18c7112ae)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x125e44274)) (leaf 0x116a2b)) (.fork (leaf 0x16e2644b893) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x10a60d264)) (leaf 0x1d236464889)) (.fork (leaf 0x12622c42883) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x1438d6)) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1c629c51883) (leaf 0xdedb636a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xfe5f525e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe1e43b837) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x13165b4b4)) (leaf 0x1d239c718c7)) (.fork (leaf 0x13a26c4681d) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x13683c)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2744680d) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x1a615c29813) (leaf 0x14b866)) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0xe9dcc252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 19 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 62 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 33 5 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 36 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 4 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xf25dd3b8)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xf216424819) (leaf 0x1548f8)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x121e3c272)) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1aa2d44c895) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x10760740c)) (leaf 0x19a31442845)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x119802))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0x13ee764ea)) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1c22844c891) (leaf 0xdcdb224a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xfbdf025c)) (leaf 0x1f23045c899)) (.fork (leaf 0xda1ac3182b) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x13d84a)) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b62744d81b) (leaf 0xd3da0246)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x113e2026a)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13a24446885) (leaf 0xbb56f238))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1546a1540)) (leaf 0x1f23a45c879)) (.fork (leaf 0x1622b4558a5) (leaf 0xe75c7250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 18 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 59 1 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 24 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(prev h 40 6 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 46 7 (by decide))⟩,(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xf75e725a)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x2bb)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x12964b276)) (leaf 0x1c237468861)) (.fork (leaf 0x12e24c43817) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x10ce12422)) (leaf 0x1c2344678c9)) (.fork (leaf 0x3105209411021441004) (leaf 0xb5d642c6))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x149e8c288)) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2b452825) (leaf 0xe0dba372))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x101dfc260)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x10c177) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x134e6227c)) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x11a62d26e)) (leaf 0x1c236464899)) (.fork (leaf 0x1a626c4b893) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0xb215c29817) (leaf 0x1696cb29a)) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1e22c456891) (leaf 0xecdd23a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(start h 5 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 34 5 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 75 [73, 67, 11] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 37 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 52 7 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xf0dda3b2)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x17aeee2a4)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x11fe38270)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13a2644a885) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x106605408)) (leaf 0x1ca32462885)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x1c2364688c9))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x13b66f280)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c22844e899) (leaf 0xdbdb024a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xfadee25c)) (leaf 0x1f22e45b899)) (.fork (leaf 0xf21a432829) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12d653278)) (leaf 0x1d639c71863)) (.fork (leaf 0x1762744d893) (leaf 0xd2d9e244)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x111e1c268)) (leaf 0x1b235469895)) (.fork (leaf 0x13a23445885) (leaf 0xba56d2d8))) (.fork (.fork (.fork (leaf 0xba1342580d) (leaf 0x1478de)) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1d62ec568ab) (leaf 0xe5dc4250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 18 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 57 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 24 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 39 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 6] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xf5de43c6)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x2b3)) (leaf 0x2a04c02803))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13b8c6)) (leaf 0x1c237c688a1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x133836)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x14621441803) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x144858)) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0xdfdb836e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1005f925e)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x133e6027c)) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ba2744a88d) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x11862926c)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x340580a012223044010) (leaf 0xbed7623a))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x14c8e8)) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1de2bc5588f) (leaf 0x12a824))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 19 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(start h 1 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 22 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xf3de03be)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1857032aa)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x13a844)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x10960b264)) (leaf 0x19231c43847)) (.fork (leaf 0x1021fc3c841) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x141e7c284)) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1c62cc528a3) (leaf 0x12681c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xfcdf225c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf21d432835) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1306594b0)) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x114e2226a)) (leaf 0x1be35c69897)) (.fork (leaf 0x15a27446885) (leaf 0xbc571238))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x15b6af55c)) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x129822))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 19 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 60 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 41 5 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 21 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 36 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 48 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xf85e925a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1c21842c821) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x12a64d276)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1422644b895) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x10de14426)) (leaf 0x1e2384688cd)) (.fork (leaf 0x13222443885) (leaf 0x11b886))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x14ce9228a)) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1ca2d452825) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x103e00260)) (leaf 0x1822fc50841)) (.fork (leaf 0x1021e43a859) (leaf 0x15a29446885))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x136e6627e)) (leaf 0x1e23a464869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x11c63126e)) (leaf 0x3b03e06c8d61a83204c058)) (.fork (leaf 0x1a62cc4d893) (leaf 0xc1d7c23c))) (.fork (.fork (.fork (leaf 0xee15c29817) (leaf 0x14f8ee)) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16e2d459893) (leaf 0xee5d53a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 34 7 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 23 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 30 7 (by decide))⟩,(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xf05d93b0)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x152874)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x11f637270)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x16a2744a893) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x105e04406)) (leaf 0x19a32462845)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x1f23d45c8b5))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x13a66d280)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1c22844f899) (leaf 0xdb5af24a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x12e82c)) (leaf 0x1822e45b899)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x12ce52278)) (leaf 0x1d639471863)) (.fork (leaf 0x1b22e44c819) (leaf 0xd259d244)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x110e1a268)) (leaf 0x1b634c49853)) (.fork (leaf 0x19623c45883) (leaf 0xb956b2d4))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x150e9a28c)) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15a2ac5188b) (leaf 0x1288a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 18 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 76 [92, 108, 12] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xf55e33c4)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x158900)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x126e46274)) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x16e27c4c897) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x10ae0e264)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x14624c42883) (leaf 0x11a884))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x145e84286)) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x1c62ac51883) (leaf 0xdf5b736c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xff5f725e)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xf21dc2b837) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13e8cc)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1422744a81d) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x11762726c)) (leaf 0x1c23646b899)) (.fork (leaf 0x11518d) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0xba1642a853) (leaf 0x1626bd296)) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1622bc5388f) (leaf 0xeadce252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 19 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 63 1 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 25 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 42 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 50 7 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xf35df258)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x15587a)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x122e3e272)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1aa2744a885) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1328b4)) (leaf 0x19e32463847)) (.fork (leaf 0x10617b) (leaf 0xb0559232))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x142854)) (leaf 0x114a27)) (.fork (leaf 0x1c629c528a3) (leaf 0xdd5b324a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xfc5f125c)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xd618c2582b) (leaf 0x14226410819))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x12fe5827a)) (leaf 0x1ea394718c5)) (.fork (leaf 0x17626c4981b) (leaf 0xd45a1340)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x11462126a)) (leaf 0x1b235c698c7)) (.fork (leaf 0x15a2744888d) (leaf 0xbbd70238))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x1576a7290)) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1622b45288d) (leaf 0xe7dc8250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 19 2 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 60 0 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 41 0 (by decide))⟩,(conC h 9 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 21 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 47 6 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xf7de825a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x2bf)) (leaf 0x3a05406805))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x129e4c276)) (leaf 0x1c234450861)) (.fork (leaf 0x16e25c43817) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x10d613424)) (leaf 0x1e2384688cf)) (.fork (leaf 0x12e23c44887) (leaf 0xb6d662ca))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1458da)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15a29442825) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x102dfe260)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1f22043c877) (leaf 0x19231444885))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x13f84e)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x11b62f26e)) (leaf 0x1f23846c899)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0xee15c29847) (leaf 0x16ced229c)) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1762dc5a8b3) (leaf 0xeddd4254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 20 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(start h 7 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 34 6 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 53 7 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xf15db3b4)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xc216424819) (leaf 0x1538f6)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x139842)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x16a2644a885) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x106e0640a)) (leaf 0x1aa33462885)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1c2374688cd))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x13be704de)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1c23045089d) (leaf 0xdc5b124a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xfb5ef25c)) (leaf 0x1f23045c8b5)) (.fork (leaf 0x1d21e434829) (leaf 0x420740c815))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x12de54278)) (leaf 0x1d638c51863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1358ba)) (leaf 0x1ba35469895)) (.fork (leaf 0x15a2744688b) (leaf 0x11c888))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x153ea053e)) (leaf 0x1f23d474879)) (.fork (leaf 0x1d62b45588b) (leaf 0xe65c5250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 18 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 58 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 24 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 39 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 46 6 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x12d8aa)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x2b7)) (leaf 0x3205404805))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x128e4a276)) (leaf 0x1c23746c8d1)) (.fork (leaf 0x16e27c4b893) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x10c611266)) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3105209411822042804) (leaf 0xb4d622c2))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x148e8a288)) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x16a2b452885) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1308b0)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x108177) (leaf 0x1f23643c859))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13466127c)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1ba2744681d) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x13783e)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1a626c4a893) (leaf 0xbfd7823a))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14d86a)) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1e22c4578ad) (leaf 0xec5d1254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(start h 3 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 34 4 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 26 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 43 5 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 37 6 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xf45e13c0)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x188f0a2ac)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x124e42274)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x13e2644b893) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x109e0c264)) (leaf 0x1d2364648c5)) (.fork (leaf 0x12621c42883) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x142e7e284)) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1c62ac538a3) (leaf 0xde5b524c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x12f8ae)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ea1e43a835) (leaf 0x1021fc2083f))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x130e5a4b2)) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1422744d88d) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x11562326a)) (leaf 0x1ee35c69897)) (.fork (leaf 0x15a2344280d) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x1a615429813) (leaf 0x14a8e4)) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0xe8dca252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(prev h 19 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 61 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 41 7 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 36 6 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xf8dea25a)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea1b432863) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x13c848)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1422644b819) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x10e615428)) (leaf 0x1e238468891)) (.fork (leaf 0x13222442809) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x14685c)) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x16e29c51827) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1318b2)) (leaf 0x1822e450841)) (.fork (leaf 0x1021e434859) (leaf 0x16a2944a885))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x137e6827e)) (leaf 0x1131e9)) (.fork (leaf 0x1be2844f88f) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x11de34270)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0xf21642b849) (leaf 0x150870)) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1762d4598a3) (leaf 0x12b826))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 20 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 38 6 (by decide))⟩,(bitC h 51 1 3 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x182c0228128967325dc59c8978947b217459b885e96cf2d8c3ca8b6714792de602f80610c1a2c9c19c8b3f16512d8e5af8b6316f12d9e5b18b670ec52d7e5be8b5f0e812d8e5af8b630e892df639c873b16f701243038319009a18125bcc75f0eea1ddc5ae875896bf2d7c5ac873096bf2d7c51f872096bf2d6c5af871096b72ddc5ad86fe96ef1bdc37c8b7196e20b8c3034b71805a0b7c3024b6996de2da43f44b6f8fb62cf43ee4b6996d22d9c5b187d70f8a2dd45b787790ec21d8c3a7874300d61ce25b7cb6b16d22d6c5af8a3f16c62d643eb8b750fb21f045b987ad0f262dbc37f871116e21c84398874496eb1f1c3e286570ed12dce3e387c50f36196c3ce4b7196b62d7c51f8b590f8e1f143c987950f021e0c3ba875f16de1bfc38887210e621d0439c873b011e0d743034b6f8f061e043e387c50dee1be4048835f0c0d2da65b58b690f852dae3da8b350f6d2da65b48b6316ce1ec43d9879b0f3a2dac3a18763147a1e4c5b6c7810cb21e0a51eca3d0ef12dae3ce879b0e72194c39d4b6796c62d9c3a44b6396c62d643994b6396c628fc3914b6396be2d8c3894b6996b62da25afcb5b16be1c025adcb5b16621bb25adcb5b16ca2d5c36b86d90d9a1b3c35f86ab0d4a18d43534b6996d22d7c5b18b6716b228fc3cc8a3d0ef21e5c3c187810e021c4c39187330e921d8c3a187450e721cec39887210e221bfc37b86f901260d843034a3d96ce2d6c5988b5f16c628fc5ac8b5d147a2d843a386d70ec21bb43bd87010eba1c4c3a187230e652d9e5b38b590e692d9e5b38a3f0e492d9e5b18b670e292d8e5af8b630e092d7e5af8b310ddd2d7e5ad8b5f0db92d6e5b28b5b0d812d9635c8b2f0d752d865b0876896d32da45ac8a3f16ce2d8c5988b5f0efa1dfc3b48b5d0ec228f43a387350e4a1c5438286ef0db62d86366863f0d9d28f63b487390ca21cea5aec7690e9e19543a84b6996d22d8c5b38b59147e2cc45ad87650ece1d3c3a88b5d0dde1c1438a87250e6a1d1c3a487390e661c8c38987010dda28f436086d700da1b3251ec6b9147a1aea5aecb5f16b61b6c36e86cf0d822a4c35d4b6996d22d6451f8b6716c62cc45af8b5b16ae1d2c3a687390e6a1c9438a87030e0a1bdc37786db0dba1b34361800d0d4a1aaa5b1cb3116c61bc2598c6e516621b9a5b4cb5916d21cda5acc72916761caa5b4ca3f16d21c9a51fc71916661c6a5b4cb6716d21c5a5b3cb6716c61c1c38486f70de21b9451f86e696d32da45b3870a96d32da45ac86f496d32da45ae86e296d32da45b086ca96d32da45b286b696d328dc51a86a296cf2d645b186f296b32d745ac86e096bb2d845ae86c896c32d945b086b496cb28d451986a096c72d645af86de96b32d745ac86c696bb2d845ae86b296c328cc518869e96bf2d645ad86c496b32d745ac86b096bb28c4517869c96b72d645ab86ae96b328bc516869a96af28b4515869896ab281430c8a0296972d2c48c4b539696245a5a8cb4b12292d3e5a58912969b24445a5c611121d2d26004867500152d1e004867300152d16004867100152d0e002866d000d2d06002866b000d2cfe0028669000d2cf6004865d00152cee002864d000d2ce6000864b00052cde000864900052cd6000864700052cce000864500052cc6000864100052cbe000863b00052cb630d86130c512cae30c86110c4d2ca6309861b0c492c9e30886190c452c962c4800a9647161c0054b218b0a002a58fc58300152c762b6800a963715ac0054b198ad2002a58bc56700152c562b2800a9627158c0054b118ac2002a587c55f00152c362ad800a961715640054b098aae002a583c55500152c162a9800a960715440054b018016153c0044aff801615340044afd8016152c0044afb801615240044af98016151c0044af7801615140044af58a06001a579c501000d2bc627f800695df137c0034aed89ba001a575c4db000d2ba626c800695cf135c0034ae589aa001a571c4d1000d2b86267800695bf13340034add8996001a56dc4c9000d2b6600384c700092b5e00384c500092b5600384c300092b4e258800295a30fac0014acf87d2000a566c3e700052b2e1f2800295930e9c0054ac7874a002a562c3a300152b0e1d0800a95830e7c0054abf873a002a55ec39b00152aee1cc800a95730e5c0054ab78702000a55ac37f00052ace1be800295630bf40034aaf85f6001a556c2f9000d2aae17b800695530bd40034aa785e6001a552c2f1000d2a8e177800695430bb40034a9f85d2000a54ec2c900052a6e163800295330b140014a978586000a54ac2c100052a4e15b80029523095c0044a8f84aa0022546c25300112a2e1288008951309140044a8784860022542c24100112a0e11f80089503088c0024a7f8442001253ec21f000929ee10e800494f3086c0024a7783f6001253ac1f9000929ce0fb800494e307d40024a6f83e60012536c1f1000929ae0f6800494d307ac0024a6783d20012532c1e70009298e00281e5000d298600281e3000d297e00281e1000d297600281df000d296e00281dd000d296600281db000d295e0ea800094ab02ec0044a5381720022528c0a90001293e0538000949b00ec0024a4b80720012524c0370009291e01a8004948b00cc0024a4380620012520c02f000928fe0128000947b00540004a3b8026) (ReplayFast.packedGroup 6 0x33c61fe81110c1933be216860a99db0fdc6164ca587ee3292675cadd17dd33a6132828899cf05ac3074cdd808a3372672c29d0329338e06980dd1655338660185a499bf089c1158b2699bb00840384cdb855e181266cc17702e205e430685c10c01335e645860099ab17b430e4cd3837218cc5ee4cd1835606b430f4ccf96622dda666c2110515332e48d8493123933260838b98998f181c6548b2700820282662c60f021a01fc0b64cc38c0e31a404f805519513306191832b165132fe015805118d132f608580bd024d32ee2fe86890c0532e62f3861c9933181c02080810141326e64d8c98996f17a430e4cb5897a14e2659c46508d2183c083860c99630fd41f88198995f183421e8683086932b6095860a995712cc28e853c995301fc0428b26994f12ec2d14ca58c1a118c220843c994703640688b2a99430f741ec8b2117ed327e08381110859327630581070255326e0c084670c1d3266235860c992f18742ed8bf4992b02cc0ca4c21811630845934ae58a7a2b9429c4c9381aa035c30f4c91861210042134c8f8c0e0274327809e991b181415a86770561322e13485c90c19322662d85a2990f12ec2608c85839a185a641c5a50d1a168a640c3790c0d31fe2ee861c98fb073c30b4c7b8146181a63cc38f0c0d31de039862f00ed31d60a4860c98e705a43074c4996e23122638c4bb0c2d31be1f8848098db13a42718b2898d7181c1bb867906e931a604d860698cf011c01e8b2698cb18341fb846f0879318e0bd817102fa183c2ed860098c3176c232860098bf06dc30a4c5d8c0e31643108373153a0f6a62dc58f0b1a2cb262cc2cf05ae188262bc2e107b131561c8838f032d314e5bd804b085931460bb8196989f0f2c22f4c4d82fe05dc61683f70c1d312e07a860898930fc41ec4c47842e1852620cc411349311662089a6988731044d44c3f987e279a620c9a11682268a61fc9e3168e279261ec17702f62e7a61dcc2b16520fec2164c158796305261cc17b0c1a05ec0bb817f0c1e0fdc21d4c19983226e261bcc19137530d660c89bc986716bc2d88c31824a182a617c60706e20dd45718aa3165130b622e860e98570c1c18d8b28985305343064c278a2e1872612c26d022d308e07b860898430d44046860e983f12e429c4c1d8376185260dc20904022c9a5cfc60f0c1a101c5cf4c118a0e14345944ae98c16041c5cc4c19936a2d0c4db4add84be30262dd860a980f02d40ca4c03849e1822575c61d0a1e17925c8c609017e03445c84ad18c0217fc5688ad30c412bbe577832b15d618340bd85fe982b0f145964c0d8bf62bc43004bff82ee05c40bc8bff181a16bc30685c1182a06142ba85d50cde13c427284f71806301c30a4c158b5e18342e085750baa13c42728c030c2a30541dd8c178c12304e1268c12982b18341fd8c150875304e01080f2981b2ffc0bc817102ee30346098608980713ac6014c138b5e18342e08c13182e17646048b2d15ba15cc12685d509e2185256ecc13182e17646048b2d0c1a2b741fd8c190b5e18342e08b2915d217545878b15182217ea574c60d15d22b9421b8b1b0bf530663068c170bb2304c6048b2d0b5e1704275856f0ba92b762d7860d0b8210f421d8b1b07862c542fd80f90baa2bac1d98c1516522b742174c098b5e18342e083f9181210f421d8ab9182a306407c80f50c621814217831d16522ba401085d50af2185260cc24f049a175430a8ae909de2ca260bcc130b5e18342e085ff0c02163c59683f9181210f421d8ab915d6305460b824f049a17542788614982f03e407a86310c0a10bc18e851916513056550842e982718342e085d70b1a1802608c60d087a10dc1fd8c0f95d62ca2606c60d0b8218240828be7181a175c2c68600981b18345fb8b2d07c20fe4560843c981714645944c098c1a0fe41df843c980f0fec21d833500e600843044c05808a181a601cb290a3230062ec85fe97ff11140b8860c97fb0f1c1e78b2c97f701140924bf98af612f42d04bf787620eac5964bf58c3a16bc2f54bf38032012c0384bf184be2fbe2f5861c97db183c2f0835b08b92fae5a38b2a97d308140fe8b2697cf163c2b785a497cb0f241d583e097c704a43054be1897a2e240ff861497bf183406c814a97bb06f430a4bdb945228e259ccb3913012f6659c897e97af2ce44be4bd5967225ea51eca3d10d52f4e51e886897a328f44334bcf947a21925e6ca3d10c52f2e51e886096d32da43fe4b6f96de1f9a5e4cb6f0fc92f1e5b787e2978b2dbc3f04bc396de1f7a5b5cb6b0f812f065b587be977f2dac3de4bbd96d61eea5ddcb6b0f712d9e5b387ae97732d9c3d64b6396c61e425dbcb630f1d2d7e5af875a976b2d7c3ac4b7d96fa1cfa5d9cb7d0e792d665ac872e97632d643964a3f947e1c7a5d7ca3f0e392d6e5ad870e96ef2ddc37e4bad96ee1bea598cb310dd52eae59886e896cb2d9435f4ba996ca1af25abcb570d592e9e5ab86aa974b28ac34b4ba38c320a4a5d0c61904d52e7e30c8112973b2b842828b28973714e429d8ae10d222ca25ccc12d0c152e5e131860c972b052c3064b9382e2052a5c8c0fb0c112e3e25a85910b4d2e3602e8045040601da5c5c615034207640db4b898c2a12ec2608617034206da5c3c61d0a2217925c2c4bb0b412e0e2d785b102512e062ed85e696ff)) (q (ReplayFast.packedGroup 6 0x23746b54d1391b635aa6b6c8d91ad935e646b8d6c9af723546bd4d6791a635ea6bec8d11af935be45f8d6e9acb22f46b74d71917635c26acc8b91ae135ce45b8d72988322d46b94d7f916635fa622c8b11afd36064578d80975f2ebc4414a3d90b628f25e9c85917a5310e42b8bd297a321545e84c1990a62f425e7c851179d2f364278bce986f30dc5e64d1590962f325d7cbaf1a2930de4268baf975e20c261ac835175f2ebc40b4c2790362ebe5d788029abf201c5d7cbaf0fdd2f165d787f297931f445e44bc78f9e2f1a6aecd5d17892f0e3e58bc4975f2ebc5e14d5d975e1f325e0c7ab1781343e3d48bc0977f1e9c5df4bbd8f4a2efa61fcc3f17792eee3d08bbc975f2ebc5dd4c3f8f462ebe5d7878496c32ebc3c44b5f96be2d825dacbb516c12ebe5d7876a9a1b1dbc5d7cbaf0ea5333e5d7875696cb2d946674d879b0e333a5edca2517b5341e5138bda97531a4c5d44b558d2a2ea2682cd0516aa341a685cd0b1a1a30fc4ed8d0e9ac335846ae4d639ac6357a688cd11184d35866b08c349ac7358c61b4d119a2230626b0cd611365358e6b189b09a2334444d74d619ac2310a6b1cd63188934466888c409ac326546b04d639326358a688c9911a2135a66b48d589ad735ac6b24d6d9ada359a6bdcd7b1af135f66be8d12947b28f46ad4bd397a635d25e8cbd11aed2f3e5e78d82979b2f346c24d159a2a21245e54bc38f922f0a5ddc79f17752d6e5ad8b7c975f2ebc5d94b5b96b62d625d7cbaf17612d6e5ad8a3e975f2ebc3868bad0da22eaa5d4cba9174a1aa26fdc4f50c2930ee61d860a9b1b363430e4d4f876a353a6a2c30d1a8937e6681860a9a5f05dc6974bb99772187265eccbd0c153246648860a9bef2e0430e4b89897a2e226facc030af937ce5b882e49a4b31fc6924df18252182a5a1cb43044937be0b6860e9bdb059c3074deb88c2183a59bcb3707d92cd659a83829bd3116c3074de7837218526f2c3770c0d378e07986089bc310dc3064ddf88be183a6eec4350c19376e21f860c9bb310f43064dd7887218326eac4290c15374e1b986069ba3179430e4ba199162e826e7cb490b152cf659e83a89b9b2cec17f4b7980b22de26e5cb4109c1372659782b89b8f2cd40554dc582ca183a6e1c4ab0c2937065a2855c9b7f0ac43024dbd86e2181a6ddc2b50c0936e604f86069b6f109c3054db5884a182a6d9c0a10c0d36c60e88616967f2cfc0f74daf83a6185a6d6c09d0c0d36ae007860496672ccc1754da9894e18526d3c4a90c29369625286149a5b2c846964da38c0e14441c783769b430424203860c9b3f32e42fa85409b3b18745b882db0c0e1794022823318d1366e25686169b33006c0384d97897a16a26cac61d0b5e17926c9c05700ba2c9a6c8cb3f09a5363e0b885db0c1d36360b88b810c1d362e2c885930c4134b658d8d2c9b132d1c1234b6596ca1b526c3cb650da5345668a88709b0b34544394d839a2a21d26c0c8c1118535fe46088c49afb238c4724d7b91c6239a689cd1311e535e668988f49a2334444cd4c27984e270a6bbcd1510ed35d668a88789ae723044634d71918223226b7c8c1119535b647188e89ad7238c4754d6991c623b26b3cd1311ed359668988f89ac734444ce4d619a22267a6afcc271389357661389c69a1f343c4f04d0d9a1a27b2685cd0b13e5356e68a887a9ab3344c47d4d099a12286a5b7cb6f0ff1341e6838a0a9a0b34145084d5796de1fea5b4cb69102535561e883c91659354e05e80c51655354653b8a6d00ed353e245855c9a9b0a9415086209a9732a40b44d498c1201e409a80fa9a8f0fc42d04d4596f60c540388d43803218126a0c60b00aa2f8a69fc60b16fe011409880769a7b010c0384d3b87ea168269cc60b08562a942124d3781620ebc3028609003a010c0384d3587b20f7455d8d289a672dec20f80cf02492e4e5c9860c9a6305c40cc4d2f82e205e430685c10bfd34b65608b2c9a57182c1fd8303085934a65908b2c9a4f139c6084cf78c160fec67b4d2599160a643014d23954a30b2555caa7155630b2690c041164d347e1fb842c9a3b0d2c1a78b289a370acc3024d1982fa11dc3064d17849a0a125dcc50f19712d9e0df81c30c3d2e9e305842d0d0e109a5abc2cd07ba0f641da8bfc96eb1814007862b00212dae5fc861496630f141f04b77871e0e440ca4c998c0e32640508b7381122c9a5b0cb610ee12da65b48b6f96de2dcc5af8b7d16b228fc5ad8b7716622d9436986cd16d61f4c3e28bb500de1d3a5b9cb7316c62dac3e98b750ee12dce5b587d517821f4c5b987a896c32d845ae8bb50ee52d865b08b650da62cc45bb8b5b147e2d645be8b5d0ea92d965b28b57174a1a543498ba70d4a18b43534b6b96d62d9c5db87830f022ee43cd86590f39345643783f510d9344e689860f11e205e44774d1391e211c44774d11932e2cfc4cc4c27984e185c30e850f1381309e6138607138208cc4df4c279382309c4df4d0f93ba2d144ef4d0d93d6300c4f44d0b93de2d244f84d09943231fc50b4d07940e187456e8a089a0b28346458a0e9a07041c0944d01845e32e267fc301165133f648d8487123933ee494892b0936125c3104a61803203ca531ca6314c229746634cf99946312a67bc303085133d621d860c99e7183c1ab8401185933b6307846319d9) (q (ReplayFast.packedGroup 6 0x13044c14b17962e17f261bcc370c1d2c5e58b85fe9da314943014ecf8112319a766c26718e93b2e28f853c9d93316c2e186029d8f24ac0d789289d8b183c6798c1118162d042fe8c6718b602241ff8c2c9d873a5c6548db89d832d046544ebf853e188275ecb710a263aaa75dc4211ba13a46748861c9d732e0430e4eb7925e250a5bcc33516f13ad612e8e469d672d541558ba89d6332a47504eaf80560292756ce7b07b23aae1b78c689d5303fc5f58d549d4f31a432c80a49d4b29dc1434ea398f631a45268e969d4331ec3218db29d0b183430e85d90b4e367c2f88adb1d093a7e6018cd705113a7662d85a4966b147c59a4e9b8c3a066c5ff8c970c1d3a6610980709d2f08a41188b269d2b25540e389529d271d3c19a875098430d4c6104e918bb632da614c889113d398e30b84b91cc538765a7894912be2f2c6ae894512b63872678ce7b00562e9e1d7860497eb18743058bf50b5e181c5f38c970bae2fdc30783e11cf631a46478b7b008e02145d38db519e22b1c2228ce7165a183407f80fd168a364c6144e8f897a15e469d4e8d8c1e046c1ed8dc501fe3a246aa4c2198420d34745cb4116513a265a38d529ceb031c0618e7507b13a1e2fd859d0a8138062d7860b0b56181c058804518662e0c6d98c69018e05445b8860f07b20f6c1fa83c5182a065432f8d190bb63802742cddd066a0ce45944d4f968a353a530c0c314c13a0e2448d909837008460d80709d03009c014861e9cff18742ed8bee9cfb272429089ca99bb306c66e4e6d881239b2545ca8b1b5d39ee5b883d89cf318746c78bee9cef181c5bd804b1b7a39d616d86049ce7302c2ff4e71984231ca732c3c31cc9399e70a8bbd178e1fd47334e6f92aa07144a94e6d854e2cf2735c305062e2ca2734c5d7165939867308b28981f2bcc6074e6790122f0c4008bbb08661d446c34e65877e2cb2731c4851b35398660585bf0bfd30a66148b2a9cbf01dc31e80789cbb34743078b29020e0d346394e5b86a60d345944e598346346a72bcbcd110939560cd865f0329394e6828d089c9b185c4b38e4d1ca3246c0d1891c9c9f34ec0ca4e4d92422f2c49a898b128e38244ac8d0b1c9736144eb898916b139263038ca91b65391e0cf8b3e99a7334c30a4e33981638ca722c60705b60c2c6de4e43981614fa5c5c01d171539064178d55105933e631880c919f129065208a77164d38fe36680230d9d38f643e8cf110fd38ee40080db0ffd302e28d8c0a9a6736f469983d89c430f845988e209c730b445fe83de9c6f1e0c04387809c6b24ac0d88928985331d45438c289c6714fc347853a9c630eb41da8c5a9c5f2af455c8dd8981f2a9c6074ac395863782716c6051a3619f46dd4e2b8b8233d2714cdb302c637c267fc31119fd389e6a68c5a9c3f0b741ec4c37965a0ffc1e28dde9c03316c7004baf96f601446da4e018b7a18025d6cac707c130fe4fd859513f12d966af8b65177a2f1c3fa8c3f178620746138bcd175a2f243fb880d10462dbc5e08811104a2eac41f8c431c022ebc41d8c19111e222c61b88a3113e226c6ad8d711ae635fc6c18d131af2359c7018d7716a235d44928923124224dc499892f1296251c4a18b7d12be256c70f4b37958a0a9456482a11a9a362c59b4e2598b6168a710c3cb1659381e49c89351c0e3882711c56f0b7a1752710c94b128e25744ac8e1f979638766c2898b131238245ac89d71a15386e00e86049c3300fc0298b269c2f35445adc2030511357648f892c969f247c4984d7d9afa2d3a5a6cd7d169935fe44c8d7e9b0322646c04d159a2a220261bcc37110d2f1640c8832984f206441c4c358fe220125e1c7f110152eee5dd8bc2975f2ebc61bcc37186a309c6afcd5f178a30fe61f8d5c9a9f15dc6a74c3f96c230fa5d8c5e50c392d965b28bb09b0f361c5ad4bb59b0e2ed25afcd8716bd343e6c38d0e9c2b361c5d84baf9b0e2eba61bcd87186d30d66c38c34984f361c6134d5f9b0e357a5e2cd87178935766c38d5c987f361c61f4ccf9b0e333a686cd871a192d866c38b609c27148c1734e118b2e15fa707c18304e5383611a80669c1709640704b63852a04525afcb5f16c5343e5af8d0e97632d7c3c54bb5976a2ec2667cccf0f0d3436686878696b72d6c3c34bb196b61e325b0cb5b16c134266848a1e9a0b27f46824d0b9a1627da6b0cd6117612ece5d98bb09c1335844e84b3992c62ce25bec96316f9381e4b08b7c9c0b24f44a74e039276253a6b4c93d12a12d2e5a589269b07360c4934d6f9ade35a26adcd6f1ab535966b28d5a9c03224c4534dff9122229a6fec89311512e9644888a8947b210c51e4bab908a28f25b4cb6910552f065b4882896c72d8c5e04bb7976e2f02687cb631a1d2eb65db8d0e999f333c3b64b5b96b61db2686cb5b1a1928fe5108a2297531a945d44b558d4a2d52688c6a716a9358e6b18d109763358c4e94b599ac62732688cd11139d2d6e5ad875496bf2d6c5af4ccf96b6333a684ca151a1134165008d049a1727646854d61931e35825d9c98d1ac12ce64ba8b3896fb25cc59c4bd992e22f625e5c96f17b12f5e4b68bd69b0b25ac5eb4bd592d22f525a5c90d1695360e4858b4a96a724245a94d77920e2d4a5a8c90516a12d3e4818b4e9aeb24045a74b4d91fe2d326b4c8e11ad1356e46f8d689ad7) (ReplayFast.packedGroup 6 0x182c0218605075e183c7628a531b722dc41ed4a518162066c0ca829b1a3218245af861d0a22144c6ab803d008e3b9430a8ed9049a0084633807314a2325c0b98ec3195200a46258a3b1d022d9c0eb8b4314ae379a64bc61d0a22144c022860b008618141d7860f1d8a176c73f8c971b722b742db828916e2335c1ed858f18292d7e6ab80450c16010c30283af0c3a00f40238b7b01623b944238dd10b6e2d7c0828cf107b20b6c655820304263b0c30a84bd0c1e34ec2b88e209957355c02186050c3a02c4022860b075e211c7728b7b008e00f45af810507b20b6c1f08cf11ba216dc2d78add1956320c75c860f1d862efc145828514ee03c40394bbf853a12f462d8d3b1b3e2b2424f84a31a3532ae0588ed91d863ae43074b5f8c1618740588dd10b5e284c2db85b915ba32e430283af1a0e23f450e819b032a33942eb8d8f0536183451f89ff187e3ae42ec8d090c1e233c682817502e62d7c10182130c2a12f46368edd07f60a9c6778c8d19562dc47614b5f8c1618141d787ed16de1f1471f8e371c2a2d7c5e487f710222da471e8e7d1da622ac30689d5112a27d43b489ab1c16185449f8e6d097a31b476e83fb1d260a9c57f8eb319de361c6468e4119562efc5b882dd147a20543ce8bc71d86259c6ff88251abe399c3fa8d65107e2f1440e880f1b06310c68a8837104222346c08bcd1076228c5a688851832356444d88891a26311444f8d771ace31044928d751af238144908b51124624e47168935129601cc5be8a7512523872705c021049a382a771c5710aee2cb26abcd5701623a6430a81051dc6320c30e80b11d7a12f469d85710aee34d26abc61d01623b8c75e85131d321854772819b032a144425e8d1918d200ac3028d570406082c13d8e490c1e176c52783af14a60f6a527ce490c1e182c6f88c991b4230b26abc0b11d321854772861d1dc6144c672851118d200ac3028e6d0f8a38fc3ce8d0f1792355c014819b1d42293c2878967032a0a6c61f8e7d0a1a12f4769850713fe341c51f89d51d7a24fc4fa884711fa1da450e89ab00ee01c400b8e011d360ebc50983db0fda34243fb8d05102a20445e088251756294c30788cf1c6e05cc0b88e3d010a05440ab8e151dae18344558b79105a2ef43a8883f178e361c62187f5177622344078bc31bfa208440e8d65107620dc6c18c19179a222444288a5114235646208d131af235dc5a889251246381470389211aea359c622889b113a225468a8bc5186a357c3ff8b55175203a4154812f165209745a08cc694a7187473f83c5079616dc76e4e01816201c403b89ab1d3218543028e6d0c3a14443ce850f12ce0a6c61f8e7d1da6141c4ff8d07147e144c49f89f51c7e1f1447e8769143a182c44b8e011c6e05740b8808502a2055c467860d16f22f8c5cc882d0ea209f412e80c701d2284c66387ed102a1ffc6848b4114ea3414608892916ca2ad65aa82a91751380630580b100e2005c03b8a47149e346430e860f0bb639fc5f88e01186237c469f80bd01de2e7c6d0860d1c2e04646168e0d01122de40314ee381623a6430a861d1dc62ad414e821100e212f40788d3b0af20a1456e8dd0956b3b8c0588e990c2a041464184bd156a08646cf4ab59dc602c474c86150c3a12f469d85770ae204147478bf919063b94038801901d6181455a8dd119e232841d78add05b6388470b8ea118d2183c03f8e96956b18746188add1ba13b8e0588e990c2a1874772819519ca3ae425e860f1dc6080c10c820b04f614e42a08ca9156a146428e8dd11972367c75085d71906169c1b48367071a0fbc2b88577165a294c2dc8bf718da0f6c59d8ac91d2e3abc6464a538c163b9c6188605018e35346464ee38162066c30e8eb90c1e05c43068e990c2a339425e807700e200643028ee3075e374465c85b90b6e175c2ec8c6d1dba0fec19a8309054e32346e68b7105b6021c63d4ee3816201c400c86050046187475c860f1d32185467284bd03363b943058dd119722b742eb85d9186237c406381511d420b6c1ed8ee3191a336c5648b091db93b8e1828ae318d93b96058861d0c2e3b943078ee3008a010c3058605075e0b7470f83db020a066c0b9817702e22ffc2878aeb1772398c56e85b7164a185412680210426382e6098e0b14a6312a771cee50c1e187405886171d323b8c30a8211040608641058ca90a1e12e429c85411cc6181400c80791dd6041469d8c830ae23bb47738ca116e20da463d4eed8c3a2b742fa8cd49dd7187428784b90a82066c0ca817902e209ec13f860d1dce2bac65c85b90b6e175c2f98c0b07f60cd4774cc4b1cca3772773c60b018630c2731c61705ba398a772c61d0c2e143c75c4ee39d32185430b80710032181416e850f1cc53a7e62d8e9f0b4d3b8660182889dbf163466b4e6d9236123448e4ec58c3a1434022860b0c1e176c5f785b71d8938b63028023003e005c7168d1b1dae259c2468e0712362482655c2a7097a0da416582d306c614f46558dcd0bea147c1988433190639b43104edd965a316c2b885a69db715dc2458dc09db31854126802100e629d460ecde70cc23072736cacb1cd9382e306824d00420a240398c4b150e29dc51d8e651742037c705826e97032e0430e4c6d981631b42a04ed792aa254c0e481c10c3d3b561248b2a9d33008474c4ed3930a)))) (q (q (ReplayFast.packedGroup 6 0x37b425e8d550ae234ea62ec61d1dca374456e8cb90c12382c0828c5d053a08446e9860b0b5e345c1428bf90c29374e1088101020a181c5f98dd30c0a185416d8c831c620f6262ecee50c0e187465c8dd10c12382c0828c5d0c2a320c25e8b1f1a7615dc2b88b2d1a6a0b6c16782d70c0a006453b860b0b722fdc1f08ac9158e12f46418cb90c3a17646cf8e8f1c12362c636821906ca0d7c6e6833300e529de69a82db0c0a2fcc10c8d9e98bb187477286071ba22b7465c86091c160404082824d0042084c74c807316f6374c30585af0b6e345c144818719163ae42eb8e0f0c0a2e247478e090b460e342c985f70b1e164462d8bf717ca0f8462e8ce715822b1c09d8ddd066e1832707c2db075e0f626e9ce9916f600841098073049a181c73a8bf30c0a0b6c6e983d907ba308c1d783b5075a2c9422c8a3b195a2cb4307810702162d1c3068e6501be03947078a770536314253bcb4717ce0a2453b8ba09c173b94303861d0a223b94303861d0c12374465c8add1d72382c30585b90b5e16dc73380b7016a3a7c30280191c222bec65e8af118562ca46178de5155e2ab425e8afb0bae17cc2fc8e091a123b7477483d707aa300c59e80db1895384630380b71d3e181400c80b50c2a093410982850512062464585d9171214e429e8ae51a12302c2fc84fb185613f46f28c4b1c222a9c557834d1bea31cc58a81371bb9399e303861d1ba2182c2db85af0b723ae43078add1972066c0ca8ce51b1a175c0b9817702f218342ec8e670c2a12f46368edd060e0fec1d58ee118d6181400c8ee9071a2e3c6258e651bba0cd45548aa700e62cf46e9821907aa367c6414b8f8c0e12f4747860d19723744601827f17f22e3c63b83ef1d0a0ef462e4ee9897a183457d8d091bca303c6018ee898d712f476e860705b6374c5538ddd15820f6a770cc8b0be617c42a085a704323b82705cee50c123ae465c8e0b016e02d46358afb197a2bcc30284bd14c2300c6844cbd8a362bea635c0b71cee18541268021042601d46358a610c0931ae303861d1ba22b7405b86150426008412680b51cee02bc3078cb905b63a7c6358dbd186237c465e8df915ea0c5c73580c7021a18345a08ae506720f6c25d84c11896185c6f38c5f14762a240cf80631aa63084034806501fe383c5b18ded187a06245d0828e9c173b943048eb90c0e187465c8dd1033606546728d8d0bae17647058615097a371430282db17ea374c7168b43876a0eb476e4e2d897a32347408aad1dba16d46364dc597e609fc5304e8d9c62320a705c5d70c0e084c74c8bf316f6181416d8dd31826084c5f9860505b63a640278021049a183c0cd817702e62b74063811b07b6312c7058c211d1a37142d580ff05122a1c6a94e0b84262b742da85ad1c153b561258ed49ccf084c7054afb8a7a1a2c29f4af38c0e0b6c6358dbd15e639aa74fc60705b60c546de4d0581fe2caa704c5a30bea14f2529c93912962df473e89d5126a294c4a3895512a6257c0e38bcb1656262c71a8e089a1314f42fa85a694a727545294a519256198c4944ed3923606a448e4ebf853605ec0cb4c9782e2065a725c87d1b4221fa704c92f1c12250c685895b1c95395e6b388371cae311254cc8851135395e72b889a94a739f47034ceb8e9e017c3a84ec592aa199c4a94e8f8a3e0e1429e4b21981614f25fac305062e31b2626cb2d18b617143004b6998162c5a772c0b10c123b946ab8045008e010c01e860b0c0a0ebc5b4810519e20f641f082db189a080c1098ec30c2a12f43078d3b07960f147714c4d8c3a18245af85131dca2da40828d57008a182c0588cf1008618141d783d905b6323c16682d507c200f40238b7b189a2fd476180871682320c5908e8f17f212f46088d3b0ae215dc5968ac7159236dc6778dcd15ba178c1448c8b04ce0984306843106620cbc5684bf58c3a011430580430c0a0ebc1f0860f078a0f6416d80b11d1e2fe45fa8ec5050a11646754c4d8c3a18245af85131dca2da40828d57008a182c0588cf1008618141d783d905b6323c01e80470c2a3b641268c671d860224762c61d008a182c0218605075e0f8430783c507b20b6c5bd80b117ea065c762817b0c1a0fdc62685e31b6d3b1668c8ec497eb1874289860b0536061c5fa85db1cfe2b742db828918b6322c76885a296d318245af8d57008a182c0218605075e187401e804716f602c4772819b032a0a6c288850d1a322da410182130c2a12f45298ec316e232341ec83db1d022a641f783f3192e178c2db8c5b0bfa147c28e8ebf18152da63048d57008a182c0218605075e1fb45b780b10f8a38fc5af861d19ca14443ce8d0f17921fdc4088b69032a0a6c61f8e7d0336346476989ff1a0e28fc4ea8513112a00f40238b7b13ea3b9442388fd0ed228744d58a511cda12f45298e3702e638f45ff817502e23854509860d11562ef46848bc71a0a1fd44078827175637fc74f8afb15fe2c041fc8e411b6e33bc41f8add1cce310c705881510462074446893f107620dc4518c19179a356444488851ade227c44d8d83188231146b58d6d1aee2d4449289231c0a3a045b88c8f1d86021c0ae8b41119e30446b382a71aea3734716806100e53a066468ac907b53a7e68c861d192e2b742f185b71d3d325e30e8d4f17de175c76e4a53897a18742888513008a) (ReplayFast.packedGroup 6 0x39ec0cb8c5718f634645f68151025e3c643044bed8a1e16dc3078c1518f62fb430785b9197231fc7728cc11e262c746ed4cdd98a602dc66e81951d7e065c1fa8e7b1a32363c0b88c4f18ae31ec6798b6899bb314c05b838f072a299466e8c77028e0a2a532cb7107e20f6266ec20b18f631a453c8f3b003218226feca791bfa337453280709e8f09346f14a3d8a1e28f41c78607008a3d1c7128a571c3e181465c83e118fe1154659860f025e339c06680c11d513896287818b1702183c5dc84bb18fe168c71285f117ca3c5467381071bb13d1e1f88a3c9e8b302c7764a3d8a1e02dc5c0829d0c1e2ee425d8c7f0bb23b9434285411b3e17cc2fc85a307ea066c0b88a3d0c1932667248c991b4a183a79fcc8b016e065c68c819507ea0cfc67a8609026603b479f812e99bb37f479d4a4b8b5e187272fc0451cbe292c66e4e278b22389a7a1cd8b0c4214742fd4f418af2168279fc04518a6181c79ece0f0c093cee03c8f21148d37f600c86089d5b3cd47564b6f96de2092687cd0f1bf92de63a7875119d62de43064f398222041c6db4f37876e181406783b30c153cd6289861c9d873b0c3034eff96163bfa529ca530c3933c61fa8cf099f333e43044ba7808a2e9a5fdcbfb0c153a3e12f8e8e94c329843044e77808a39da75ac2071d693cce0108608967f013c59f4e7b87ea39ea750cea10c0d3ace75986049b4b176c6164d5d928625146ae894095cf0a747834da79b4e2b9c6d24cfd9da633f430b4f3196f601146354f2f981231fc5f74dbd8c0e0e2c6de4c0984be3022796c5111b653cae63f8cb69e53320c2fa85429e4f111c2404e638c2e143c7314f2594c21822791c87d1b4221fa758ceb10c0d3c860388a6f00f12d66306810716b12cfe105825d167d2e9e3058b7b00862e9c6da4d5d927e29446ae4eff965a3bfc55e8dda9e3f2dc41ec4d2393123582561c60d0b822b0c7154baf8c0e2ebc0158c6895472a8c6914b7381022dca78ecb471aa93c6e5ec8d61131236145eb8ec512ad3c4e3068f1308ae28f278cc0c3018e387c3024f178bbe2cb278acab915820f82789c61d0a122db2788c33b067a36ea5f5c0fd17d52efe1e98bbf195a36840838f0e9c5738ac3064f0f8c1e176c6ef4cbf997e181a786c605018600ac00e81a100a236aa785c61d165a175c5f74b8b9716185270ece1d05093c2630383891c893c1e10882849e0b12f42d04a47948e2c9a781cb1316062cb2780cd4307b53bfe5858ab916593bf630e8511197131ae303838f18d53bee5b8802b07b20ed43024a6d850a29b41464add95ba16bc1464bf58c0e02c45fa4ef78a2214fa757c5110c0d31ae2888dbc97d739047778bea9af7359c6bd88cf1b0230a46354bc7978e3aba5accd9318e930a641783cd1059392e6898d6b119e31047258c289ac3262c6b08b591ded3be6303838b1c89394630580c31dc13b4e7698e510c093bde4eb8d0a9deb200473287fe9de7176c7394d4387660ebc6a18de29a7b006469e4ef18a220e3c29c4e3d90fa21fc71e84030c1d3bbe417882d079a03fc3074aab8c1a376c3448dd695df34646c7817115de183c75c8aab18213bb658b8d290bf9313e68c8d8f02e230dc627860e9d833b045944eeb925612644944acf8c1a0fdc6ed4acd959a2b3c1f04bc982e206725f6c60f07ee2fb25d5c25f1ba12d9677386049c7f176c2ff4a5398b616ac73f4c3d987a27d45294e0793ea30f47034e4d93ea30f47264b6396c630f471f89f516c9358e61e8d6297832f045d54d879c7e361a5dace3f1769333e71f8cce9a1b38fc6864b619c7e2d825e1cb631785343e6878bc89c2b38fc70a4bb3987a2eca6b0cc3d1ac130d65b18c349a1727d46854b59987a2d62757cb630fe937f65b187f696df2dbc4084e9b97fe065a770cee10c1538061178dd0949f04145fc4ccd84be322c2e58ccc9c3b08546fd4c1f8a1e307a6afc4531b42041c659860d0b8228f66608cf4982718242718c130c292efe1db80cb0c0932ae011860894af11a4232860d02e2183a716c3f507c134763038d1d1bc92fd60228db29d9f181c6dc8ecf1d4d37162e085fa9b23120c6c84a5594aa2caa5dbcb7b16e20dac6d64b6d8bc232e26d0c10f1b42183a5e0cb6f102a2f02687ce3f1a1e1e743cd8b6d176d3b164b28ec512cd30f64d58c3d0c2a08544d64c3d935613d44d64b6f96de2d8e5b186050c121fb406587ea96c71fb41db87ea9c7f38fc3044bb79c2a2eda736c801077e1ffa728ce511cda1852755cb711d552a265a08c109cd711942404af38cca0a32742c021041e01ea554c91b034a24726a5cd4b0c1d2e3e109828498d72f1468a4ee180a230c26f3ca751bcd36c630281a11b5531f663e86611b612cce2e28b2c966f18146dd8b37072612fc5994aa78b1e1802774c78306ae1e02684cc15185737a45578dde997b2ab45588c2c9ccf399c3074d519aa2080c1434e1180c638341384e67982a377a747c109082a2f8a53bc275023a2e52610c40519e9317628f86209c1709945ca4ee58c3a3b9430385110c12382c0828ee50c3a374456e8c5d016e02d40c2818d1842182c2d78dd30c2a2fe425e8285043214e26e9c2131a2d3086303861d197237440828e751cee30c475d85b90b6e108c7078e7b18ae0f846f286050c2e116400c860f1b56069c0d08c210c2a)) (q (ReplayFast.packedGroup 6 0x14dc6e884bd0b3a3d2430a4f4f8a660a746668dd09e9b0a7405a8d19033a14cc7a68c091ba13d3614e83f5042214cc7a685f71ba2293c2d24f4d8a6632e271fc46d1c7d3d2e29b85331ced3d2660484810ba2374c3044ea9897a185252bcc8b180617341464c858c0e02b403e8db895172a2c6424e25841208c47234c7797da19ec7104bed87ba0f645858c149e030fd41eb83d31e01315e5258480981f15e430a80210c1137661fa83f1032930165b882db180a31a2658c60b00963b9a799c92f1b0a25244ac4a4f9806173c1424c4789ea311a5afc3f1090129060388a4100e53026604861c9caf183c4668c291cad36c65b882db1c37386c6d84a47897614e2538c171033529f653e8a71148d3cfe0c084770c1936ae3068d9318e93d1e304801d1e8d2ace00c807099c72dc477d8c1507b92d265a48ce29ca73c1430a4c3f8a1e32e251fca3f187e394a63ec60b020e37e4548cd411a412a3630b8a8d152231f272ec609149639741fa8e0f0c0a006421083d905c2185c73a8e7b1566097c6d581a10c2a18745628bf91e0d397630e84231496182472e8adb1e7e097c5598b5f1c3a093430a84f50516322c2108415083616dc5278de51e66183c658860f180e0fd47168ce11a5a376405a81969bb334640b88dd89963300c25e8bf915f634ec6588d19181e34c467a4b5f9e7e2b6c5598e5d0c12292c2118421082a106c12f829d16be187430785b71e26315c65c4b5f96be187279fc5110c393cce2718d1c96bf14445c04c5798fe3b9427c84f309ce1854594824d0512315c30282db1d3e0dec0438aad1b760afc1ec83f51bc6312c08f80c516be31ca62bc609018600746f18b8907ea3822527c609049a185472e80b1149e0652562c51119692d7e6458d19027a2d7c3068dd916932d247324a939cce163c66b4ab38b5e18725afcca319c6376272ecc130b5e1872609c61d1826292c72e82130c29320678686169cbb13d41088e5c953b2a746404e5d8a2232d2609c25f0c12304c14283f1049a2fe430a4c138c12292c211841b04be0a741f88c6f0322062c232861d1dfa39d478985b90a2211a46598c7f0bf204bc3068c730a7e02546098e5d1b452a3e6f78a8f18e5292e525838f16bd3bb66738a811bdd2cce4a08a51127d2d7e525838b1dca31fc77e4b179a4a0a22565cc7f1971314e629860e98cb168454fcb0f0b452996114823114c92dde1f88f1e947b099c0ff82889497292c12f841b0842108c51e8b770c2e181c1f8861d05363c4c1fa80b70336346454f85b70b7210543048c6516e200ac1ed8acb1aae183c0b8860d162e178c2eb8b5f15de2aac67a8ac116652c5e65c85270bfa2c5c77685911a5a2ff45648aab1b762acc54986209aaf18742ed8b81078a149c7764c658c123c4c05b819b1a3218743038c6502423a846348d571e6a2bbc65c8b811b1e175c307860d155633d404385c70b8a2ca45968ac51b99319630380b7008a3a84634812f1e6a05445c0860e95df18746608aef0c19292e12f841b0842108c5258a3d0c3a16dc2dc84150c2e319430380b71e3e31a479a861d197208c41148ea117023c4c3078cc3010e2d045948c571e76385c5fc8f330c29315e2eb8c570c1a33046e68f3f1555315e3078c7f020e363c0978ce707c203fc6aa8b471aa6182279fcac518b62cb458a85a498cb01143034f138c3a141c2ec8cb8985b183c57e85df1ccd3156661860e96ef292c5bb825f18aa0a346458a6d050a30b430380b7032a0fd46fe81971e2628f430b8421082a106c78f8cc30c3a31945348ea11b72010474b4a698c0e02040448e97164e29a46344c6598ca37aa62acc2d16ee02dc5258195147a185c21084150836097c30480ed01e2181c05b819507ea3c7c0228ea1025e293462a8f3f18d20a2c1018e9698ab181c7908e971e3e31a25bbc60916ee3c4c1268c550c292dde12f8a4b16ee18547898c55897a351a5bbc21305093c4e78983f108423c7c5bb80b7147a185c6168c0304be292c5368cc3162a2c0c2108e210c1d330e3038cc31d2e08c40208eb096ef3c4c1f88c0304be292c1468c8b14da2c0c6168607147a185c05b8421082a106c6fe8dd904c6187478f8b7718fe363c2ed860f1986041c114823114ca31ca5bbc6071e3e0f8466b8b0f189e399c7108d55198a3a5c6614f139806097c525828d19162c0c05b8421082a106c0cb8dfd1e2637645bb8c4f0c392dde2c78c630c393c4e0ca83f5162a3c4c7168f151c422cb43078b2518a2335a616ca4b0842105420d825f185a2ddc6fe8c5507ea05c462b828d050a322c1098dd90c2a2fb45818c831e2734b47164bed9496097c62b82850426185425e8b7707ea168262bca4b16ee0fd412f8bf90c2a084c68b8608985b02dc61683f5071e06526fec0b708f6337668c8196985b108420a83d906be0e3c1c58c551a3230b463f8ee498cb16dc3078d19185a363c2d28d2d18c928f605b8421082a106c12f861d0b7216dc51e8cdd0c0a387c1fa83f1032929966548b270c1e0204629c5db08ca30b266ec61d04be106c20a84210b7216dc51e8cdd0c1a314c28780b714ca065c6c78cb894cb02dc1c7839514ca31ec6fe8c6899bb106c20a842118a602dc66e838f072a299463d8dfd18d1337612f841b082a1084525861d0b7216dc51e8cdd18a602dc0ca83f51c5a) (q (ReplayFast.packedGroup 6 0x99c5ad4f9586ce3e52552c3090c092a86306860915422a9469c8aab0b6e2d227cbc5fd0bf617642e38b2899db2acc7c68f8f0112183c2ed8cec9f2b0c1c18d836d15f7302c57d4f9398d23924671860e9a730c2469c8f250c093e46750802b1f1a08a46344f8f8406082c6544f8d956600641058f3a9f1719fc3024b9b973614ea7c4cd851ecd3e1e5dd8c349f0b00745c44f83816e0e540ca4b818af212f46a34cb78c3a141c2ec8cd49b5b36b463d8f35196d2c86058830f0c0a2c8430b802b061a2dec634830f0c0a2c8430b802b061a0c4c1818b7b1e6a08c465c8b8118f53b261e28ec918293e067548da69eff18540d3820718bd39ae1ca8e6a9efb349c29d4f7b9cf631a26ffcf6b1aea24cc7bb8947125e257c6ff4cd38c2a07fc66982869bff250c7ab4d61926a3a2a7bacf79108e2f32745cb4f129235744af8b391e352c7658e8cf49a471e047b18d231d152f565ea8f74959f33d458e8ace978f2d447b54f558c2a24fc67d8f549ec71e0c5b987809eab251c7aa4d7f902a182441b8bcd1ef2226c6b98d7f1af2359c5a88d751ed63ddc7b14e578c3a143c6e84bcf979a3de25f5c82f17d620b2700cbbb17ad340613182869ecb35d47bb4add84c62b726d3cc030b412a9e73385c3154d2c365838b0d1b4d2c8630e8b2101660c345bd8f650c1e176c6808bef18d210746248e7b19c93d96590861d053a02cc7b2830d16f605c47008c6916e212ec6ec8b0e9c03183468c868106260c0c7008d01082617645948cc1179d2c86189830306862c825e7c5c719e933f667e8bce9c7b38f472b4d5d99fa357254cca99178d3cf679e8d609af738f46bd4c3d9e7a30f2726cf3d1c992d8e54c8cfd1e7a2d8a5ddca9917752d2e67e8b4a97673cf45d94b4f99fa2d3a6c1ccfd1b05345671e8d1497832f0471e8dfe974b38f45e08ba49ef338f44424f7799fa24827bacf3d130d2dbe5b7883e9a1f343c4074f7396de21027b8ce3d11113dbe71e888c9ed733f44914af199fa24927b3cf3d13112b9679e898a987f343c4064e3393fe28fa5cec01d18453b0605f80c916552bce579828a9a471e0c71b8d22970318745c085d91d82183a590c4bb16422e742738e32961f168c58785a0994315c430a4a9f87ea2a7c69d4f659eca143c30e4b0f961e32827b2cf65072a12ec186831306062dec61f8dd1181210746248ae5053a02cc0ce8c69046e293c7b34ae58a7a2b945788b2899a729cc6694c3f987e18727b2cf651ed6143c30e4f6d87ea3ab27b5c29d09760c4c1818f6998162c841a085409ecf12ec69d4f658162065a7b1c9391ad2381a7b0c4f309f2345c30a4f5f88da3d762e385fe9e670ed41d68b2c9c0f3cf449c8935129a25745e58b391ac2381c4c48b331e653d6e0838f598c1601145cc4a9195222f8a5bfc10716fd3d5e4ea8e7d1e353d5649789431e373cf478d4f53871e120262ace7f170e315278dc95b1e353d46307810d0c1e01fc6394ccb96e20b7466186169a4338d47638d531a4230c25ebcd0f17822dbc71e8cfd1e7a20fc621888d11462e946ad8d83102a203c410883b1832222444f8d711a2635dc4928e051786207441b8bcd110a226c6b98d7916a2248c49c894b0c1235fc6b38d75124224d44a3895f16723b4c4978ec512862f5a6bfce3d1afd3b4e6878b6f17823cf467e8e3d1bfe20fc621888d1146356c6c18e03102a203c410883b1832222444f8d711a2635dc492893712962df43048bc3103a20dc5e68885113635cc6bc8b51124624cc4a3895f179635844c48d8512b6250c49789211aea359c6bfcc451afe22ac68a8e3b186a2f1260ecc1d0c293c8e2d28abb18b52f065b7884717812dbe687881516dd38f671e8f230c1533f667e86151da6332c30b4dd3876216cc6da4e5d8c0a0af42458cda9e93378c5c88ed49737146c5cd4aa98bee1692687cd0f15331f1c05b87c4979f3cf43058e3d112a20dc5e88889113e31046bc8b511246381c4908d751ace2f146228bcf1531332e6658aa90c0932de05b8e42999b182c1868db49b4b183c2368da49e9f02cc1168c689a470d6c3074a519272252c4a6893f14a224ca60fc4f3183d3b6e2db83b91db5348602a8d2097af25644ab8bd917ae348a742c29102dd29f6307860b195a31f46a08ca91aa60a446394ac995922afc1f04abb87b22aec1ee4e258c3a14542da8dd09e7b2614260898295cf03fc6734f4b9a32363c2ff4f4d8c3a3d343058f4b181216bc57384bd0c2a09343044f4b8a663742754c24d1d513d367a6829d0a6602d47a58c511d72183a7a5c4bb0c2e12f430a84c104220a747a5853317563cf43038e2514f93cf625e86151e7a09343044a7d816a181c1168ea1047a29f474286089e7b14cc5d583f10976185c25e82111e96182473a8b8b1e7a30c27a6c52d1e9a3d3c2ff829d0a66333465b4b6b87ea09345b54f4f9e9e176c30e4f4f8c1e3d3c14e8f4b0a663d246e8860707ea30243048e5d1cea30c275dcf371d7630c27a4cf4f07ea0a747a682111e9614dc29980b51ba230247a481970902174420d8285186203b43044f498a66374430e8f4918120a741088a4f1e9e0fd47a58f050c2a18246e98e7518653d267a78c09053a084452780b507ea3d2c7a48b850c2d3d26750822d02a231a46788be29e9f0a742968f4d1e9e17ec29980b5032a) (ReplayFast.packedGroup 6 0x316c6414d3f96e23cd41b78c6894df183453e826718ea29bc1444dc387ba19ec1f04e838a1a3a0a576c38f0a220b6c1bd4ec98ade15d47998e2096630eb45984d979b2e18525f8cd1903353d7e750815103352ede305819b17c634645cdcda11c553096058819a9d573cd47554f7b8bae32e27b4c5d719a92b8e63f8bee973f2dfc3054d23954237425eccbcb17b23b144ac4a478a1e291a774cee91a452bee2ed85ee954b2a943058afb0c122dec30e829b053a38a45cf8c0915c630c47288f370c0a0c2c1808c0b1ed23cd42f185070a1e349c608861716823dec6fc8c250c1a02dc65d8b9b0b3a12f41ec8615176e3ad46544f7b8c3a2bec7b4850f0c2e2dec552860b0c122e7c6048c311e6e3cd47148e510c0a0c2c7bd83011822349c571829b181637c46d0860f016218742f18f5f0c1a2d0479a860b181230c479b8ebd03362fc41ed8d191e963b242fe8c9915da2c0c584859d1d6a370a7b4cb7b0c122a9457d8e290c162e7c6048e510c0a0c2c1808c31108e37c4571829d143a225c40a8eb91ed2183c46784c11d5212ec25e8df90c2e259c45580b1187b23f45e08d651b0625043ce8e371c2a2ef454c8d0f10423dcc6218f6f114635646898d7715e2381430a80c5017a341c14d89ff053a3a8403e808302c20544416819b1076040c08080eb01ce30643ff8f711012227c40e8c41106e35e45e68b511ef23dac44d8c451ace35d47bb8c3d147e284c1418c1d18be067c6688eb0973f187457d8dd10a1e185c5bd8609154a38a479a8e7f0c1e2e1c65b80b1184b182c5bd8db3197e181467f8b411c9209746188df11e6e05447bd819a9747139c7214e29853618743058ee5016231fc74c8efd0c2a38a46048c311ca237c479b80bd0c0a36847318ea1149a058c540860f17463ae414b8f35184a3dec5cf819b1a7e2e3468c820b193138a67728c7f1cfe33543078f35016238a46d98163010a056c5cc819b01d601c45338f3a9ef706347bd4a779e1a185257dcafb072a2a943048b7b0c3a0fc40c98a771e4e18345f8860f15d237e479b8c091b512fc630e860b0bb63ae45f88ebd1eb230c253bc4650c1e182c64d8469196618345cc8df11e6e031453b8f2f07c22b9c6514f9189e632d2551c61712ce3b5c7034d4990022d243ff4afb8c122dec57d81931d312bee57d861d1a921834552860b0c122dec30a8aa308d202c47c88c091862394479b86051cc62e041f88b771ea63e045864f918c1218540588b7b15d6185c5c38f9107e236a4746860495473524306860f08c6187414d85db15463b8c5718e730b8e3c4c5944ee39cfe183a57dcd490c1a112430e8aa50c1618245bd8193053a064423e847f1d323e0430a8f25190612f4302858d1c62398c57d8ee31b522ddc3078c09161b385c6614cab9d3218526a4c60916f635240c98e989a932dec3048aa50c160fc40588d4915d237e479b8e7515422eaa6a4caa50c16187414d83f1016218545bd84bd0c1e11942ed8e7f1d722a8c7478d4918223af46558aa7161a0f6257dc36d060a0c5c57d4da98c3a0fc45d883d903263af258ccbbd1531365e25e8d971632370c33b8da89eb33cdc1ec4e8981fe3a226a4cf350326064475583d91e6e35247ac4e5f9e32185c79b8b8116ee185473a8c690452397a5e9c615119a30fc4108f730c1e30a441d8bd31ede228c6ac8d131aee2bc45da8bbd1532202440e883717a23dc444f8c411af22d447b58a51178235946c1893f1c0a38f46ba8f77126a3a2c4a38b4d12be360459c8d15178a30d45dd8d870f061e041ac83551ea939ce5518e7294eb29d460e4aa581622a925b6c61d0a0e2db2552cb210c122dec74c8615154a106414e8f950c3a2c845f78dd118fe3cd42878ee51f16185a771c3f11a8e2cc47714f8b96f63e2c6344aa596f62c843048e990c2a1874552860d1d5a0a747ca8dd11e6a143c63486171cf233c40cd8f8b80563e2c5bb4ead954a2c843b4860d19d62ed414e829b16f6182474c86151f2a1e745de8a991cfa275430e85af1426341c50e89ff147e108c44a85b715c6107449f8f131d5a23f46368f350a1e178c30b89671ad6183c46688471ec630a455986050612302c5948eeb1d923b4c1ed8bbb055a2d545b04d6b954205c41fa819a9ec7225440a86090c1a38ec61f88211ee633ac5da879d177a2a64404881d107a2f4c7b788a3178222b46ac8d6f1b0639f410582031ec6361c5dd8c35184e2f447b8889f188235ac6bb8af11c0a392430788cd185233f47378b2716762ca477588471da531b665c8c7f1dc93ab614e86091e262dec5908e990c2a12f47ca8ae3083a0fc46418ead156618141848aa118d93ab66238d9f07e22a8679a8f1f18d12a965908aa515423b9463f8bee95431074552861d16422dec7898aa107ea3ab45658ee495432b8c20e8b7b1642182474c8615053a0a6c5508f5d1a32066a550c60916f60c243028ab3003209fc03c8c4b1bc6050c0648aa09ebb12f46058f5d18d92a9614e8aa517622b846764aa595c633b65bd8b210c123a6430a84bd0c3a0fc47898b0f16f62c8474c86151f2a2dc475e8c7b18da33b45524d7b897a2ec46a38bef0b463cd42b88b1f18d22fdc5bb4f5d9822178c7ae4f9798163e5a6b6cc27179a3de444d8c451ada35ec5a88dfe9f33050403a4d399e6a3a5c59d8e4296b7))))) (q (q (q (ReplayFast.packedGroup 6 0x23c5ef8c8e94eb379c3068e791cfe183c52d827d050609dc1408aa514ea374c0838c7517be2e540688a5f154e2b8c5a283b107c234146734a5f9a8229f452f8d9294eb183430784510ba6182c64e85a1170a041c25e861718ea2f7c5ca8a7d01d229d26f3ca5b053618742d785ad0ba2172c3058de717ce163c1fa83f11b0e02c40cd8d1918c63084606860f008a357a6c3cde70b1e2f9c2e5861d0c1a318c6c34de78c3a172c2e885ad14b60a7427b829b1bce02c47a58a7107ea0fc40cd8d191842183c734832b064630446058e869cd316ac5618c5b1cd1308630e8b6d1de633046104a719e9618742d7827d1ca218142e585cf0ba216ac52d85a50b423a7425f8dd6977f2edc7584f4b81623d2c5df83f507e229c43074bbf8c3a16bc13e860b1bce3d2c2e585ab0b5a0a6c2ed846d182a3bcc0588bbf07b62ba46154f4b8c3a16bc30585ab04fa3b845bf860e9bcf172c2e7861d0b5616b42d7829b04fa0a0c13b82810c1a379c6c38d1902e23d2c6c7860f1a12302a6c3c3f107ea3092749c08f151d379e306860b0b423b8426084bd0c1e05c40838c9d18ea2f7c5ca8a7d01d2379a560ccc115862cb255ccab915820f7a726ce4d0c1e187452d8aa515c637445f78aeb1822185c1918f0d1b8635545928ce71bda2cb46d0808715923732726cc1515d6370c6404d6f80a2030c6644e4b987e208441d8c191ee2227c62088cf1af22d447b5879d0c1e38dc70a8bbd1532202440e8837179a3de444d8c451ace35d47b98c431ede228c6ac8e4b1aee2bc45e08d6f1b0638144ea8e4d0976143c1a285389c9b3ddc49a89471272252c4af8b7d1e36250c4978929125606cc76386171c9a2a8c661895300fa072c0228db29ba7182c6e98aa6991f2a3c5954aa79cfe2b8c78583ab16ed2ede30a820114ea01ea636cbfd18d93b866048c771c42181479b8ee09abf18342d68cc1089616bc3058c091706357c5db4e698b5602c40cd8d1919b22b0c7344dd79e2a18346e18b57158e375c19383291b1533ae30685a3191233ac1de83df05aa2a9a675c5a3191234b45638aaa954f34b46c58c6d859a0f7a766c46909013a261f0860f020e05c47ac8e8919cd3436307860b1ebf02c40228f5f17c5389e6bd8e270b4d2c8e02880c319912d765e088471c822dbc6218f6f1146356c6c18e15177a2a646878809104620ec60c8f71113e35c46898d7715e22504702881d106e2f347bc889b1ae635e45a88f6b1272252c5be8e7d188a359c6ba8f77126a3a2c4a38b4d12be36045ae89410c2a39f43028eb316aa2ea462d8b2d0552329c6058e4d0c062c8c4aa4b5d9a2a2f1461a8bbb199f333c5ae8d0c9eb338843078171020e2e025f8cbf10bf535ee28f83870a753176718859b07b20b545ab85930b2231741c3862097030f847108b80975b166c5d68c5a98bb166c2cc85910b262d5c62e853a9cd70fc47354a5b8c12296c0588d7b008a37445718b871e6a3b9463483f11eb23c7a6bdc60914b602c4552860b15c62e1c73f860f1dca062c6bd8ba70086011c22086050c1a0ebc79c8d4b00ba3b326bdc3f11d3235ec30a4e2998222bea655c6050056386a52dc60914b60fd40588cab008a0a6c30e83f11c5231b46128ee5082a16dc79a85e30a2234646d9815b19e62a9c6084cab8c12205452d83f5181202c43b488471a0e182c44a8bc11956284c14e829b0c3a28744ea8f130b7216dc7198e7d07e20fbc1f988fd18da3cd42f185110a1e1e7430b896719d638dc70a819b1dca2ef40b8817302ea056c0ac815f153218344558ea1191e20b44678d0f1d2635940148b6f1042361c6c18c4310762eec7b78c191786228c7b8881d1ab2227c6898d7715e235fc7378ed718ce005c02d820300e533ae304860f19d6084c010824d051201cc62581410c1a11b41fb8a9299d7183c73e8615097a33ac23683f71bbe2f4e61683c51db933ae40a86090ed2211c30688ad19d638ec5e94cab8c1616bc30e4a5b8c3a3024058860914b601146558c3117c6394479b8e751e3218141ec8617180a3af47508229046232e45268f3b164e31fc0778ee51cbe385a655c0b10c3a182452d8045149610841ec8ebd053a3a6465c8615097a382252dc6090c3a02c430585b714b60ebc1d58605171a010c6554a5b8c3a182c2d7829d05363c4c3048f811cfa341c5098a1d1c6627542db8895181202c43b48847154a0f841ec8b7114b62bfc5638f15078a390467788010c1e233c71b8a81008600f402386051d660b74707861712ce1e747618a5f04062d6c5bc82890c1a29cc52084411252008440a88fd127e2d8a540c61d01623a6475e8615197231b425e847f1c11296e7c0861d18b62e3465386150c2e084c0108a5b1d3234f41448ed9007a18146458a411d2e383c6dc8ec31502183c6308ee49d8b175c65dccbb0a4a32e259cc0bd02162e62741c4e91d052df65be8b391d8a257252ec50d1d713d166158cbd07aa36ea72ecc8d1cba32f47a24b698c3a171c6088eb8986f30dc6158b6894b7296c52e804718353a4e7498b290e9e0ce43a84b778c1e327c1f08b819aaa339a7accf37008a3a6430a8c830b1a163c7188bf70c0a2fcc13d8c309b4f12f42bb85a09a7f011474c86151a7e2eac25e8e511b4e181470b8cca9b532e1430b4ae9808a2dfc69f8baa9e4f143c25d8e08971b) (ReplayFast.packedGroup 6 0x3cd45718e7f0c1e183473c8aa5168a0ec46d383e11df63ce430a8ce7151a03f47054c639bce3e043068a751cfe39e43078b5915c6374479a8aeb0c2e318c5c38aa5189e185451e8c731e6e0ebc65586050c6e00fc0298b171e8d31ce6f3860d053a3e045528a7516b2187473f8e790c1e2b8c6e88f3515d6185c6318c4f0c2a28f42868a5b1b6a3ce478f844d18e62e046a58b470b1e081c72385a3011e1304297819b02062d72627c4bd171a320c2d083ab175a36da631c60f020e339c5f28b110c2a369c5c64b118c1e041c51e8eb51a95382e3068ca31c162caa5accde714ea39fc306860f1cf23e043058a6f020e09d412e825b1726328c547808516b12b9e3078ae315ce370a53ac60d1bce3e0414d861d181229d457f8af7168e163c5c68e9d0b46329c30a8b110982185c51e8c631da2183c5378c4f1e6e0ebc65586050c6e00fc00e81a100a638647a38e97184632a40c68101020636bc06b8ec114f6371c5b34c4f9bce0a6c30e8f811812183453a858f15ee2bfc74e8b1118c6168c7688a6f1e2616e43078b8d0c2a28f4653861709822d1c6278a5b154a327c78f80b11d8231dc27384f90a522ca41448d251676352c74b80471c8d3b0630786150c0a00740d08f7f1952352c5478c7f1d823bf45ba8ec298ef379c30e829d1f023024306829b14ea163c57b8aff1d3a2c4463185a31da229bc0588ca70c2e3c7c6278c77154a33bc5c6894115fa3c0c49588ad119e211c71d8c3f102a20847b98c431ede2e946b28895114635646898b4b1c06296c2dc860f1c6e385430a8a3d1a0e284c50e8e331c1e1e745de8a991012207441e8c191ee2227c6208d7916a62bc449b894b16fa317c5dd8c351ada23f41ca8d3918d236e40428c6698bf38dc2608615199e00841098b8918be2d545d4819f156232a47618a451b5931de6f3829b14ea163c2d18af70c3a2bfc74e8b111da218347c08c0918c629bc3078b8d0c2a28f4653861708423c341ec8e0f0162332a53acc4f181218346f38f810c3a2a9453a85b718ee183c5f68c751b56329c64186170c2a28f45bb8f37075e2fdc65586050bae18dc01f80531e8e3bf458bc18d1d852dde6f38c830c2a28f42d1860f02e22a941f08c9f16ee355463f8def197232a42928207162d36ae2c68bf7175a33ba63acde71f0218346048c4f14ea18742db8c7717da183c0b885b9020e108452584151eb20f641f08c7f1aaa2ee465c8cc51dda37bc30b808718ea12f42cc85250c2a349414482071b5531d679a829d0c3a296c55285a318b62b2463a84f31a4e18546e68f0d063e0c8416a8c6c98eb183429d8c0b1b9a0c941908c7518ba099c3028b27034e2cfa5f6c60f02e2379c55285a1170a3a7425e861707562f9430a83e1193e28f45638def19de01fc6548e971d6b015475a4c778c3a16dc2ed8c7717da30547108efd17722fdc1d5858d1b9e2e3474e85a3152e37d425f8df31c261602627cc090c1a379c14e8f810536187452d8c4f15fe2bdc5a3858f171a3a742d18ca70c2a2c442608a3d18c63b4453785b9089a105c78f80b10336040c1a38b5d8c1a183c30b86151f0218745ae838b1dfa383c2888ef71a7231fc3028e430a4200740d08f7f16762a2c6d78ca9164e352c76081c3037e308c6498dc7826a371a5aec615068a00841098d3918be36e40cf8ca89da318742ed8ed11d71313e604860d1c7622b46f3829d0536341c5098a1d1c66275430e8a5b14ea106c2dc85b7089a105c2068815112a0f841ec8e4111fa38846278d550c1e233c058819b0202040c5ae85a1068e367a5aec60f0c1a3e046838a13143a38cc26084bd0976185430b8a3d16ba1e7477e8e0f18fe18146f6801d1efe32a25aec4bd0c2a183c71b88cf0c1a38ec456802104260a245c48c8b16b9367e5e08d651b06211c5b78c431ede228c6ac8d131aee2bc461f8821107630647b8889f188235e45a88f6b127235a471b8e1516e239f44ea861d0b46367c79a850f0a223af4642879d177a2a64404881d106e2f347bc889b188a359c6ba8f7715462cbc62e80430c0929d66048e510c0a183453a860b031205c43078eb917da3cd46024a759bce30243058e510c0a3e045378eb917da3cd40588c0494df182c306860f020e29bc1328bde9bcf182452d829d09ee0a6c30e827d1bce39fc3078a750896170471185d50aea374c0588ceb07ea0fc41f783f30b36167c0cd8d7b1a322ffc66c8dc51ca2175c28d851d0c0a2cb47998d4d15860c8c1948c110c4214e41668f1099d72a946f38a7514b6112c27b8e230b8217542ba8ceb1cfe183c30e8c3d1c9a2ffc7154c3d88960e547664ceb8c1637541fc8f0a9c9b296c27b8de714ea112c2e085d50af202c40cd86150aea388c7158aeb1c9a185c5a08cf118a938ae140828314b613dc6f38a75089617042ea85790162374c45588150aea39fc30788cf170e287413e8847112e39443028045181e2fec5f1807b1e6e36841968aab1c5611d467584c10976185c4b38c3c98db38c46368d8a9ba7379c73c8dd307ea0fc4058819a9ba7379c73c8a5b09ee29d422585c10baa15d47118e7f0c1e09f45528dd3154e2dfa53acde71cfe296c27b827d04ee183473c8a751c462f9c228845307ea323c0cd4a759bce183473c8a7507ea0fc4058819a991f1834307860b193a37e408380bd018a)) (q (ReplayFast.packedGroup 6 0x2bac30b8c551e6e0ebc1d883ab0c0a2e340158615174e386a62accb714b618746e8850d15d6185c2218aa51b6a3c7c21783fb16522d040588c549c0f182c7038da70c2a2a541da8b071e1a36a254acb59152a182a62ecc5d0b453c2e3058b7f0c1d381e3058a5b053a2d645c38e7f0c1e3e04703825d1e162afc30a8ae30976185c058804500422efa571c61d0b4638c47868ae2957f3c2c52d8de7053a0a6c53a8ecd11fa2d6473f88cf112e211c5c3879d0c1e38dc70a8bbd1532343c3058e0704b6352440488231ee6310c7b788a317d620ec60c8f71113e35c46898d7715e22f046ad8d831cfa341c5098a1d1c6627545c68815075a2afc40e86051a2220dc6b78ccf179a22ac5dd8f79188230d444d8d79178a31145a88d151ace3dac6c08d75127229445a68f771ad23582785c60b16b22a565c380b1008a348a571c6170a1e317666a8e090bea1a142a04e079bce0a7470384bb12ce185c25b84bf14ea2d6414d8e7f0c1e233c7288c5d1282185471b8a5b1a0e284c50e8e3313aa2b8c6e8852f0a4a2a5479b8bfa952b32dc30e8dd10a1a330476688fd1ca218146e18b870f3a39f41ec8a951e162bfc2c785c51d3a17ec58a8b1308e611d46e5862118220aec14f8dc89e17182c4238f0b1c823d644558e6c9c0f2d6472886050c16296c2d185a11c62316c2c78ae317de2eb478a8f590be217dc6574c5d94b60a745528c5c9cdb225c5e08b6f18863dbc4518d5b1b0635646898d7715e2381470a8bbd1532343c3058e511cda3acc4048ccf10462eec41d8c351832207c7b88837113e2f346208f791af2226c5a88c451ed6359c49c8d7512963ddc5be89351c0e251c74a8e6f12be3c6c6908eb696b30a6c7898a5b14ea18745ac85b91982110c2db8f811aaa3cdc20783af075618145c68c5b0c2a168c6538cbb003a3d1c260861718fe175c2ed8be11efe308c0c38b2d1a960f0c09c8aaa9aab379c14d8f1314b618742dc8cc1088616dc6aa8aff15fa163c2e28b8d1d3a3c0c2d18ca719763b4430a8b150c2e31fc5888d2b1652302c2738dca9623183c6048415155605c451e8b111ea23a5a6aac3e1053a3c4c52d861d0b72330422185b718122a946aa8c150c1e2fb42d185a118b634b46d58bad15922aac5258f5902e2041c63f8def1972021c6e68c0b1ef92fb614d861d17da0fe462d8ec497db0f8460a8a5b08860a6c30e8bed16ee32ec55585d71e2a2cb25f6c5991a5a2fb45554b599bce0a6c7898c0914ea3e0430e8a5b154a182c728860516b22bdc5858b031b4e16d45ab83d91c3e16942d0861505b60b5430b84c11c7e183c5ee80b119952f76660860516822f74594829f155a362c1c38475166938fe604861d1d72149471f8c8b04260a225accc0916b23cdc5fd4b5994b6379c14e829b14ea3b3447e8b591156225c5e0861d1812182c7288605189a233c6b28d830c1e38dc70a8aa518ba250473e8d071426287471989d5108e0f6470f82db0c2e259c3ce8bbd1532343c7698aff15fa2d1c74e8f031dea24ac40488151c06208c40e8f73107a310c60c8f6f1ee2228c44f8d591882344c6bc8d7716a22bc47b589371266252c4a38b7d12be2f6479e8f671b0a256474a8d5317f53b4e6f38c090c16394430283d905b6187470f861716e22a9452d829d053629d462e8615189a183c7c08ed30312330c0ff828914e6008460e4ecd872a111c7664ed396b230247288a751f020a6c30e8ed31bae3314762cec5165933166f3829d1f0229d4604860b1ca22d6476984c1053618743028c4d1b8635546628e1f0c2e0f6416d8b71154a296c62e86150c1e2b246868bdd8c2a07fc1448a73183a2f740118e589baf39046f3829b0c3a1814626860f1c6e38541ec82db0f3a2ef454c8e1f12ce0b545528a5b053a31744a08615119e182c44b8e7d1a0e284c50e8e3313aa316c7598ccf1776375c0588cca9da7379c14d861d0c0a31343058dc31aaa3314720860f1c6e38541ec82db0f3a2ef454c8e1f12ce185c16a8b71154a296c14e8c5d128218544678897181239f46838a13143a38cc4ea85a318b63acc6678bbb1bae343674b8eb5195237bc6868dec9baf211c0ff8ec70512322c6eb844711fa3b4a686c60f181231fc0b18cb91e6a36e40c681931a19317630284f3097a2e3464185a115fe0eb462e83291a3531366e185db08da2cc41e58c4c96b3379c604860b1ca2181453a8f8105362d643078171193a37e40838f371e32010402a83d90c2e2dc47448b031b4e16942d086150b2a130451e8c7d14fa352c74b8a7f04ca33a406c8d89036a36ba744cc09154a296c6f3829b053a3e0453a860b1ca218145ac860f193a3cdc08381711b863c4c7448c7f19722b7c6608d1b0c2a28f463e8a7d1e3a3bb268dc60509e612f45c68c83057a168457f8f151592317468d849d1b912d666e18c090c3a176c75c846d16620f2c6268b031b4e168430a85251c7e322c109828894eb3e0430e8aa514ea2d645f785d7168a318c13d8b93189e185479c83af17ee18142c7801d1712168a79ccb4518c609d453a8dd11e6a2b8c73f860f0c1a39e45528f3907c23c7c5c08ce717be03fc07e858f1656168c5428a83190d2e4e5a28c6304ea29d45ac8aeb0c2e2b8c73f860f0c1a39e4083825b19ce2e4c5f28ca3171a2b9c53b4b4594ea2d6457586171ba2) (q (ReplayFast.packedGroup 6 0xcec66082391b22334c66f4d2d8c2e143c25d8e3105ba0f7c6cd848f092230046968de0972b2e640a88ea0979302c40ce4f2d8c3a29d477280b118fe065c0a9815b17c6302466a8f351e593b7e0bb8f3f0bae3b7a548c60b010a0544654825d15213a4e307860b020e29d40b88e9317912a3e0738a8e94cf01c47908db314ce32a2547c60d151e2e52619c61d1e3230cc5754eb1981209745758eb10c2d2e0e0bb8f3f17052a3e3078267151d2e0e30685c10b5a2e0c6008b9a951f09946548a8f14aa37ba6fdc2151bf5342e22a8cb897672ecc6854f739ee6310a687cd0f10452f0e687882097772eec5e14d7d9afa3dda621cc431edd306660c8f7096e7181c5b98db29583112c5604aa18a222a8256ec29b15b92a46548860a95332a643044b399672182a7b4cf690c393326664860a99970b6c6654f4f9e9e181a62bc41b18ad30b657c8c2c949f30245274f5b9eb6182a528c94b14a22502532cea114ca31a2600c3231982302c6004bcb97962b926bbcd7715e12b062ec85d71581379e1f88ecc956b2ad43024f41897a3d0253aca750c11317630e84bb0a1e31725bfcea10c2d29d630e8a7507ea2dfc6f38bef0bae296c79b83af07620eac3028f470c2a12f476e4a5b8c3a2dfc6f38aeb0c2e37442868f35053639fc3078a75170e3c4c1f883f514b62a94058819b1a3239e43068443085e2e9c6da8baf07f20fec6d9860516523e5c0428b410b36316c6638dc1092a2cfa6f3c61d16fe29d41fa85b71bce3cdc1d783ab0c0a316c7a38615097a169c6018f009bcf2dfc6f3861d0b6e16e4604829b1e2629d41f883f514b62a946ab8615049a02c460b821300420a246258c8b155633042218145169233bc69583f91816316c5f84aab849a00846258213051202c4306813d03352d2620a80c516922aaa6abc61d16fe16e414e829b1e2629d41f883f514b62a942798ac50162355c307819b1a322bbc0b8860d08863d746958a4b1f22307c1a48f350c2e0af465f86049aaf02c452d829d05362dfc53a83f107ea2a946ab4b9197223d2476a8cf89aaf3ae479a861d0bb62b1427985b70b723c4c0cd8d1915de355c306844307ee347c5678bf502ba399a6abcd190c3a176c25e85b70b72355c0b8853b181610045e98c2a9a3f110c68f4d579d7218742ed85b70b7202dc293819b1a3205c46ab85fd0b1a30da5bfca7507ea18745bf8f371ebe2e1c6e88bef15d63cd42eb8c051686305c30a4b43897a2d0a602c6170c1618140588cbe9ebf2dfc79b8c0917f52dfe3058de714ea0fc41fa829d053639f46838a13143a38cc4ea861d14b6211c5bf8b871cfe1e743078f5f04f609e412e825b180a18546a78bbd15321814058804500422efc30b84bb0a1e0b742488d9a9533030c7a34bbd9282185447e88cf112e2f0440a860f1c6e38545de8a991a1e20847b98c431ede228c6ad8d830c1635245f588091076207460c88371ee22f3444f8f791ae2226c6898d731aee35e45788b511c0a3dac49c894b16fa02c40228a61184a008459c8e7902ea05cc625807b11562d241968a3b188a359c6ba8f77126a3a2c4a38b4d12be3c6c6c089431a2a24bc5e28e351d8e30d406f8bbb01c6333c7068ba91492018a6a7c60d1cf23092602cf5f04f22dfc3058a7507ea30146a78f250c0930165bf8aeb1bce0a6c5bf8e7f0c1e182c7af825b17d6301452d829d097a13cc6bd825d04f22e1c3ce8e371c2a2ef454c88cf196e225c53a83f111fa0fcc1f783f51cfa341c5098a1d1c66275430e8847154a185c058804514c2309475886051a322d0474182bd1b3a2ca45aa8dbb191a0a8c667893f19f63802602cb7f14ea0fc41fa860d1cf230927afcb7f170e39fc53a83f107ea2bac3078f5f0c2d2dfe53a83f3053a187452d8aa5181239443028b7f0976143c16e8c0516122c0c66d8dbf095e169c15d8a9b1b160e1c7654c0594b6379c14e829b14ea182c60488471a0e284c50e8e3307ea0fc46028615128228f44ea88fd18522b7c1268f0b008a084c0108bfb184a2f8c1448c4b018a34646d08c8b169232ba5bfc8471bce0a6c14e89d51a0e284c50e8e3314ea0fc447e860b180a18544a08a5b07ea28f4614824d1812185c0588045042600846128b7f17c60a2403d8c4b176e05d40868a8717420cb451d8e1095bf302430e85db1dfa2ee47af861696ab18147598b551752316c1548f9698533024728860b1cfa187430788cd1852176c75c846d1dfa2ee479a8adf0f3a185c4b38eb51dd238545de8a9916de2eec6678b55197a2da47794b6f912e2dbc6218f6f114620546878821107630647b8889f1ae2344c6bb8af11782356c6c1860b17862f5c40e8d7f1d2a39bc6904a3d849a3024305861d0c1a28f47478171020e32746fc8c7d033629bc05e80c5010a025c04c85db1c162ee45468e849d1f182c30e860f0bb63ae477e8bb91e6a185c75a80b1008a30947478d191931301652d861d14ea0fd41f88c091ca2181414e8e63154a0a6c15e8c0514ba3d7c562c4f307162b127afcf5f0c15323630282bd097a13cc1f983ef191a336c2508e2694bb187430785db16da11b452e8f451eb930166048e5114ea3014306860b18122dfa602ca5b0c0a182c1f883f505361874552860f0bb63ae452e8f35016230946028d191d0239741ed4a7594b629d45ac8e070886) (ReplayFast.packedGroup 6 0x370c1ec84811d7a342a72fcce307e2182c3048e7f17f601147a080b117c6397c6714b4f969e357273fcd31181239fa6cbc6150ae2365a7a0c60b0c1218746988ce314ea3d0478c804501622f245f18da102aa3db41468a6d050a04cc105860d0bb63ae46d28efd1e6a2dca7b6c3f11f013c666988c091cfd3d063058ce30c12063c5b58f41008a3c627a0cd31181239fa671c0b11a62187453a8195032e0fd46718f411eda112c3068e790b562f9c7704f6d8c3a182c53a81951dca011463f8f2f1eda3cdc5fd4f418c1601143048a75032a0fd47c08d311e32302473f4ce38c1229d430581951a620fd467180451e82185461986171e1a2cc46e183cb1d92294c2d24ce38c1601143048a75032a0fd430e8f811a62065c78c8c091e5e39e47728ce30c193c661fa860b14ea2f8c6188a6d1e6e39d478c8e7b1d46185a671c61d16da34645f78dd11cf22e1c5758f350a1a3af430b8c6919820f746718457163a376a5edcaf3051a2fe430a4f6d9eda32e2698c6090c3a34c45ed8cc907e2183c3068f5b0c16031405e860f0c1a2c8c302810702e2339c7058e931bf133265ed83f10c123e043048bdb1992111c305860f0c3a112469f8bfb008a29d40588bab1aa214447584d3f8c163cdc1f88e7507b202c469f4d318c12183c30e8d310c1a3d6c306860f02e2182c062860f0c1a2c8c302810707ea2a3c6738d409a632f6c66486090c1e18743058447008a11241fa818f1d32185425e8c831b4e2a7c69a8d3f1d7a39d45d58c3097b7182c3048bdb008a34c25edca7517b60fd4058819497b729d45ed80b103292f6e53a8bdb0162065a5edcbdb17f6183c0c2817117b62a443058c09008a2e1c79f861d0c162e645ca8da102a2185c63d84bb0a1e2e146538b7119aa366c58285f118b62ae46574bdb8c16011453a8bdb016206525edca7517b602c40cb4bdb8c12039c3ff81030202182c30e860f1cea211c06186051f023324548844b1426205447e8a1d14ea2f6c44b817102ee06144558e331cfa348c70e8df114da04340a78151105a3a846d98e6319be18544a08e4a9a47061430586091cea3cdc6048d229993332430586090c1e379c3068b230c0a2ce4022860a99cf183c7978dc319ce03f47964b398c16183430781070c3a2ce46fc8c0904b63cbc1f88e7919ce370c796c0ff1c1533266f38a750c1e18340588c969a631834307817114ea182c69881071bf2332412d825d151d379e307860b1bce011479683f10c1e182c3048de7008a3cb45db8a75192a12040588f3f1d32067430a84bd1a753256304860b1bce01145db80b71d32185425e85a09bcf379c53a8c9507ea02c40ca4c958c16183c3048c9509ee29d46fd84f30c2a0934142825d18122edc02280b100423a946548b87170a2dfa64acc9507e232541fa8a750162065264acde70c3a183c64a8dfd1812182c53a804501622e7c5c181969bfb18247c0861d176e37f452386170c1601140588c50992b32541f88ecd192b29d464a83f50162065264acbb7192a17042ea4c958c122edc305861d1f0237f45238617008a02c46284a4794ea12ec5238d3b192937f65db86090c16183c30e8a75016e0e546fe8dd91f06325c0cb8d3b0b4a2e1425e852b0b1e185c30a8f811e1a38c471b8c0f0b5634bc2d68ac0981f30245368ccb07b138de53a8bb71f0634ec2988dd0976f2edc1f88bb707ea29d40588194976f2edc6048c030c12182c3078a751ca2181471b804517f63cdc05883d9199635446078f209c6f379c71b4e1d89ee38725dbc6090c16183c5db80450c3a2ec45f78b871cae02c479a86171a463af46d98cbf14c60f740428605164a306c6508f32976f3b3471b4a918c1601147964e378c1601140588e370c1e18246018a75032a065c62885cf0af22e1c7508b95152203ac5db4c518c16182453a860f18a230247738a6d186218146658f3707b131463048a750c1e06540cb8b871d422e5454880eb1d4b080c752807a9c6f187430b8e370c1e3cb453a8c510166291c6fd8a4f18ba185a628c61d0c2e143c25d8e370c1e18247968a75192e31440cb8f3f0b4634b46698cd49a5b185c28784bb0c1617d42f885431a5a13b43028c01018633d46d08b989c6f183c30586091e5a18746018e3714ea02dc6fe838b07260e1c7c18c9718a2065c080810302ea32246c88bc31d422e5466781511522030c0758eb3156a37c45a08a5918222efc6048f69097a369c76e4c89980615d42b785cd0af2185464486171d422e540418a9101d607fc6688c1c991312ec6538c890b262b0c71783291c723d0a5e1c8fd119e182c307860914ea02dc64b88ab112e211c40a8e371c2a3cb41c5879d16322f0c7b988a31ab2344c6bb8bc11aca360c5dd881d107a306444f8c411af22f1c49c8d6918a23e0c0cb83871bfa300c50e8bdb142638cc6c88ea1172a01fc042815102ae2a4479b80c301d6039c6f8882d168218143ff8c09106e3e1c65b8bcf178a33fc44d8d15188a36046b38d7d169a24d45a78d5d129a25245be895f1eae14d429b8f4f17d23da42d18b71050e16445398c1d1b4e0af459b8edc9b23182453a8dfd0c3a300c30b8ca71b22334e6048ee714ae34b43024d918c12182c3078a750c2e329c30e850f07161a146fe80b7196e317466a85f11a5a18140618b99021a36840a88cf51b66)))) (q (q (ReplayFast.packedGroup 6 0x14446e84bdb87ea2f6a7b0c4f71ec12e465c8860896bf311c5af4cf199e239fa635ce4918d5320653a868d0c2a183473f8c810886084c69b4c818c1a183c6408e7f07ee02c43468615180639fc74a8e9b181237545bd8b210cfe36643024e9b84260a12640c6090d1a185473f83af0976320274ac61d1e6b3cd473f85af1d2a02c474d8afb0c1d3cd628886071cfe16bc6e886071cfe16bc74a8f350162376279ac6070162181c73f8f350a1e185c5d383d9075e1814015804318d12e9e3038e7f0b5e3a5479a85070a1a2dc45d384450c1a181c74d8e491cfe065c6dc8d191b1e05ec6794ba7974e181a74dce491d3639fa5d3ce7f0b5e2e9c7554f3385b63ccc1ec4e9594ea181c2888dd09ddf3bbc74a8bc49b6b36d455e8dd499e733cc7304b21861a2c826dec6070a2236f2666c60b199a36d4590cb210c0d3dee30e8f7b1659338e304861d1d5e37446048e4919c6181474f83f117f1338e30480190c3a3db47578dd1181232e46718615171e084c14e83f11969338e623861d1c92181c1f88c6f097a2ee276cc18b1dca31fc77e86069b471e0c72d87809e4f25244a38b33125d311e3048c470c1639fc303847d1cea11fc623860b0c3a3abc5d58e7718612fe673f86070c1639dc73a8c30988f1824623824d0c2a11f45fc4c47889e311c7938da3050932d65c48e089b4718746048eaf1ba13c9e6238609089a1104306847f08fa06440c9818b053a18747248eaf0c0e3c9c6a286171b4632d430a8ed90042338c6c08073189629ac6048f2b026a3a447384cb58c3a181c75784bd1c123bf2623c47f188e1874757ce491d5d311e10986150422311c65a4d818c3a39243038213049a11f46c0860d08921104142860b0322305a6c0c213049a00846c0844f089a3e241448191032634546254d818c3a39243038213049a11f43058d81050a064460bce75182d360630e8e490c0e17445c34bb39b4232b2795cc091e552a7662c8621153a0f8a5f1c63917c534560a080729ce339c43074bab8c3a392430385111755294649c8a509f13113c5c7c24d171d341e6048d06978b25645e28f891a2a2ecc6c089d7169a2f546b14d439a8618225a7c5ff0bc615025eacbd5169e255a6ccc2131b312e5e645840107ee2e5c7794bb98b4617dc77e4f279e4e2ee2724ca751c913e5e62d8f969c9339fc724844d089e1104304860d1eda3c1c79b83af0c0a00640218c2314ce3e641434a679c923c1c79b8e7f0c123db422683af0c0a0064611840b082e1104306844f1bf6084410582130406185477880b1008601e40a0828d1a0e299c5b98c529e0f02c473f8e490c123db4220860d089a113c1f88f071aa22dec01e8043008e01143028d97050a0a1c6808f2f1a0e322c1338b871d0618540108073027604fc6a58c911a62146c7144e83850e099c73f8e831cc63c7c7678ec31e81365e6a88b7b1cfe3c1c0228db700861814023803d07e237ec10882130406365c30a8c671cc63b6c77882291e3e3b3c761860f08ca30541ff8f171bd1354673f8e490c121104306844d07e23a6430a8d511a7a01dc3028e971cc5354673f8e490c12113474c8615089e3db46a88f0707e237ec108820b1de231243028d971cc639ec7c94f079cfe39243048f6d08821834226844f07e230242068e5f1e0e2d6c6fd820b042618547788c490c0a398c78f8a6518ce00f41148ec31d9e314a724c0b10c12392475e83f11cfe326c69e8ba70c0a0ebc78f8e7b18d23a9c6a28aec9cf73cd45d84c9b9c923af41f88e7f1eda0e545af8c9b033a39ec1d786051a5231c428885ef161e18547c28b1f0b452c3e73f84bd19062c7e54f8b1f17ed31c61f88c71174e31a2638ce7f16e200ac6388b0e9a533cd45d84e7b9cfe0e545af8c9b033a2c8475e83f11b6a10bc73d8da11a522e9c5508c69175639d40974d299e6a2ec2563cac71a5139263048ebd07e239fc7248e6b0422084c6238ba70c2a3db425e8ef11ca63cdc1d786050032378c5878a9f1d5639445fb4e538c2a0fc473f8c490c0a3b6c6cb8e209cd739ac724cebd0c1e37ec108820b0426080c5d386151de2392479a8bb09d7b02c473f85af07e23af472986089d7b182475e8e7f0b5e30241f88f6d14da11947a982130c2a12f41058add075e32943028ca90086370c63d4add9cfe3af47b68c090b5e0a34645846515ba0fc424082130c2a0e5462b8f5314da37ec2db8f8f189218147318d971e3e30546778deb16f629a463d4add8b720fdc200860d15ba3bca624cc49008631ec6348a791f1932962d78c09051a1194645840f0b6e0fc46168bf7194a2b745494ca5994a2c6c6414e539812394a75ecebd1cfe18242d78c0907e2394e68b8a4f1ca53af673f8ebd07560fc468582130c29342e73f85b717193af63078f8f1cfe0fc475e86089f1f0fc41ec8b71016208441098c4704063e3c30a8ef11b7231ec63380430452398c3024ebd9f02397a652cca50c19370e5b88b0e9527176c5494e9787b22dc473f8e0f00ba015c74b8c689cbf30242d7828497f7006c5c44f418c1e119430782871a02322c779840118a53bc625e8ef099c700840384d079e6a374251fca3f1a0d34c62ed84650bfd34d62d18a9f1a69340e681860a9ca3177c2f74e7f9cfe182c3048e510c0a34c46718f41008a02c45fd8f371cbe0e5422983f10c3a) (ReplayFast.packedGroup 6 0x302463f8ee50c123d8400c8ea90a712a66525829d0c3a29d45658e9f0c0a2d7c0c9818d1dca2b1454c86149c8b2fbc3024b5f94ea37647828efd181231fc5af8e451dca393c6378c790b5e338a63cc60b18f2340c75d860f08aa0f82722ca7516be3c146048efd1e6a39143028d8d193a176c3074d8d9e6a29d47228605158a18545af8d8d1dfa31fc7828dd90b7216dc5908de51bee38245d18e5b1bda2f9462d8ce10c123a547c24ba39e6a2b5c5d14b5f9bb218345af8aa91e0a16bc77e8c7f181229d46378ee51e6a39143028cb10c112d7e3068dd916be2aa677e8c7f14ea2aa460184690bf217dc5dc8ee519063cd472286151dee18146fd8bfa96bf3bf463f8f0514ea37646378ee51e6a39143028b5f0b72389456d860b1dee2ecc2fa85f30b4a32bc58a8f1496bf3bf463f8c6f1dca3cd453a8e450c0a2b1430a860d1e0a30246ec8b5f15e639dc64585d70bb233045818eff1766377473286091cea3e045ce4eff9dfa31fc6378ee50c1a1764660860b1dfe110c61c4bb3981210545d94b039e6a29d47228605181216dc5818b0b0c162b4c5d98f3514ea39143028e4919022b1430a860d1bba182473a8f8116f600747b08acd1846379477b83c1156e2a725afcefd18fe31bc7728f3514ea39143028ac50c2a3c147048b5f160616942fa8ef71bf618247c08f8496bf31bc5af4bb3976636845f14c6f988e393c6374b5f9e0a2d7c77e8a7518fe30247728f3517f218225afc29b1dfe3c4c3068efd18fe3c1453a8b5f1f2e106c7728cc119ea376c2e28f159e2a3dea77fcefd0bae3c4c3068c7f1e0a182c5af8ee5164233042218f9719de33d42e28efe9f2f0fe41fd8f9696bf393c5af4dd987ea0fc4304861d1bb23c14604819b1caa346476c8b7b19ca2b1453a8dbd1e6a185472283d70c0a2a646c6860b0c1a16e42db8443187633bc1fc8f9699cb0fd41f88ce49c9339246994dbd9c9236f254ece49153a374277bcef71ba13cce7998dd09a6f34dc6e84ed99c923b6272dce5b1ba1368e6d18dd097732ee46e84d479a8e3e1a5ddcd4717752c666a38b18958b2b146e84e259c4a374277ecefd1ba136c66d88dd0970f2e1c6e84c139826374277cce491df134767248d1c9ceb39d46e84e0f9c1e3742722ce491c893c165c38dd0985f39246174c8185ae37426f2ce491bc939e61708dd09a0f142c6e84a758a2237425f7c2db1ba1325e1b58dd09e6b0e2c6e84e4f871e3742792c3071ba12ece5d9860a9e13064c23c8f811de20a12754cea917113a7e7248e9e97133a545c44eaf8c3a39246e88eaf0c1618247a9851107e23c247c08f250c093abe6e8861d07123abc2d78ce29d5f18747578bb09877374456b8ad91875351e724879a9ba3181c724ce490c393d367a68211053a37445278d471c9d374672486070a223742724ce491e6a325c63f8ee4992f325c5f74f359c923cd453a80b103293cd60588f351a0e39e46408f05192e39fc5c38dd115d6185c6788db918d2290c042812314d62c9c67b8a889e6b29d479a80b11ced3cd673f8f050886325c79a8ccd07622c846da8cf71a3230b47cb850d1ba13cd63048f3514ea39245b5828d191629b473c8c81192e02c40cb8d191dbe2aec665860500a23aac6e84abb9cf20fd473f83d9157610441d88bf7195e2c5474e4e7994ea325c73c80b11ced3c163068c971cf229d40588e7699ef110c67b4c9794ea325a60cc8471831325e73f85af1812325c30a8b8f0c11325e7248c97016606541fa8211149e3c1264bce49192e32043068e7f0b5e16dc2dc8c09097a02c40ca81971c9e0fd45ed8d19185a3b7c6018a4f14ae15c46418d35165a2fdc5368dfb16e216442c98bad1e2a38b45a78ddd17fa302c2fa851f06622cec568820b18b20b647618616992f392464b80b11d7d325e0588e491cfe16dc2dc8c97032e183c68c8d8f195a335c5cb8f0f078a316a656ce491cfe16bc0ca8c0917b532ce75485a6993b182c64e86391a052d965b285af1cfe181c60485111df232c43024b658b5e182c5b283f11cbe32cc2d78e7f0c0e182c6048e751959397e623848096cb3b9463f85af1cfe181c2888cb896f72c8473f860716f60c2c5b24e77833a3d4c0cb4c79808a31e473b4f539ea61822569c4b70b522b4c29e4f539ea606441fa861d1c92181c1ec82db0c0a3abc5d88c091eda32c47788e5e98cb0f842d18c65158d3d4e7a9861c9d2b084c74a4f5387ea3d4c79b4ef19bf63bc27a9ce490c0e311c7a9851108f62ec42d78ce29a8b39243038d451bf63bc279bce490c0e3cdc3058bab18622dec710860505b631aa69ac3f51a6938863058bab196218227a9ce491ea6181a778ce490c0e084c1088ef10c2930b60bd81771903187453a80b11c9232043078c2d0c12388402281951d32185425e8da69c43392473f860d0c1230b4640860f07ee38846db8b7b1d32185425e81951b4f0fd46d38a9e9c4339fc2db860f1c9218246408f3518122e3c30a84bd032a2a7e1fa8a9f1c4130b67248f35190239fc306860f07ee110c6168c090b72065466e8bdb191633d45b68cc0985b110c590842e990329d430e80b1190218347248c2d153e0652616ce7f0c1e0fdc5fb8cdd18593c9e49a8f2699bb118c66e4c81990212f430a8e7f1e6e0eac1d883af0c0a3d1c1fa8e9c9d2b12f430a4d378c3a)) (q (ReplayFast.packedGroup 5 0x376405a8b331e0a30247228b8f0c2a187453a8ac518b52bd657a8f298c3a29d462d4af59e6a2bd430e8efd0c2a29d427984bd1e512cce599860a98b7316c7a94b33966618747a98a7518fe32e2599cb330c3a2dec30a829d15892dee3048b8718122dec30e8dbd1b621822599cb871812187457a8615158a2ccc77c86091e260fd45c68aff1602301a789c61d15ea18547898ac49df33be46048f049df33be45998af715f2182414e8c07980e32c41fa8f329df3182430e8efd1e0a2d7c53a8c7f18123d4c77c8ac50c0a1854061801d188e09340c68de295eb311c6048b869a0f18746838af51971311e62382131a2e18227a9cf531dc9301e7a98c069e273d4c6034c5b98fe32e256ac61d1ea62b542dc8c5b1e260a745948a7515962e8c7724c5b8b722b547228c0918b63a743048dfb050a293c6594dfb94ea37ec11d8e049bf737ec6058e950a813a7662d8e9d0b463a545274ad595aa28fc62d8e9d149e3a542d14a3f95aa28fc05b8e0495ab28fc05b829d16be187251fca3f14ea187251fca3f15aa2b5c6d18e1516323a7c7928de5155a34446678bbb1a1e2b646178e7912ce185c68e88cf155e18147228d43178230247918609102a2074423883d1832316c7b988a5113e356c6b88d831a2635dc6b48b8b13aa3e4430a801d1826110c30688ad15e638ec6208d471af2309c7ba8bc7113629446228b7d1ace3d94793895f17962d941fa8f8096cb28fc5b2884713fe20545c88a1d1ddd3e067c085a298273a7c3028c1319de0f5c7c085a297170a743048e9f0c0a2b6456b8c2f1cf2185c5c58b8d016a3812791cf53197231fc7724e458b5e18725b2cc4714252bce14d826315e528fe7a988fc9ddf3bbc51f4c478c1218745c38c47016e2d92623cc4716be1872623cc470c3a2e1c60485ab0b9e0a7405a8e050c1232c47228f229cbf18742ed8efc9b6339e46d88616988f18742d78b869a87225c60988949667304c5c34e0587ea0fc40ca4b8b8c2a08345c54e659cca036c3064af595ea37926b4cd691c0a2ccc49b4f339e6618125c5c615049a2e2a7a9cf531a86311c1f88e5f1a6e3db47788e0f0c0a325c6778c650c123e0625e861500363e045c44c9787e20f6472f8d370c12325c7278c091b2a18747848d449edb16dc30e4e5f9de2182a727c3f11c9e397a6a1cef10c16350c7b686089de30fc47788eaf0c3a064c5af4ef19c9e397c30e8efd14ea3bc45d88a4f0bee1692757c6090c3a084475783f1016a2fcc3028bef1c1e39d45d58f31186136c65f786050096030c6d84c13982602d47a6861c9827304c53a861c982718742d78c131972292c74f86051532) (q (ReplayFast.packedGroup 1 0x29d42db85b91cbe31fc79a8b21158a06240c68de51d3e341c30a860515aa175c5d1801d049a0eac5948e5b155e2ab46f683c91896399459e4af595ea) (ReplayFast.packedGroup 0 0xc122bd4599829d0c3a2e1c77e8f2916be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x18002100200000000100021000000000012010000000000021100100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x18002100200000000100021000000000012010000000000021100100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x18002100200000000100021000000000012010000000000021100100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 56, 60, 65, 112, 121, 124, 168, 173, 188, 225, 236, 241, 255, 256] 0x18002100200000000100021000000000012010000000000021100100002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 60 ≠ false
    have hv : Q7.OrbitH7.ext p d 60 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j15.mp hpred)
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
