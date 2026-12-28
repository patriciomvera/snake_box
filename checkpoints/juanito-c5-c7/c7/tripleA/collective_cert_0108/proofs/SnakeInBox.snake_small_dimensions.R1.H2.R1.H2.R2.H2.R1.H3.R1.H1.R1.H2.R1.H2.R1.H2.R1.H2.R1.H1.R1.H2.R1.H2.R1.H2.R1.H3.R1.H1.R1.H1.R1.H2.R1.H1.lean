import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x12223c0880f)) (leaf 0x15623c4688b)) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf7de825a)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xced96242)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x128e4a276)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xb65652c8)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0xc214426849) (leaf 0x10c611420)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xe1dbc24e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x153ea028e)) (leaf 0x1fe3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19a31446885)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0xd214424845) (leaf 0x1025fd260)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xd8daa352)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13f8ce)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc157b2f4)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x13783e)) (leaf 0x1151d9))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xee5d5254)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x1538f6)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,(up h 69 [70, 71, 85] (by decide))⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 1 6 (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 26 3 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 14 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 46 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(prev h 11 5 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 30 0 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 17 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 58 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x7e0ec1b833)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x9a12422805) (leaf 0xfbdf03de)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xd45a1246)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x12de544a6)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xbb56f2dc)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1358ba)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe7dc838e)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x14d86a)) (leaf 0x1fe3ec7b8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x119882)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10760740c)) (leaf 0x1151cb))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xdd5b324a)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x105177) (leaf 0x1438d6)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc7d8830e)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11fe3846e)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf35df258)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x2b7)) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 35 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(prev h 3 2 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 24 7 (by decide))⟩,(bitC h 36 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 12 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(pinD h 42 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 6 6 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 31 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 19 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(start h 3 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x13a2540e815)) (leaf 0x13a24446885)) (.fork (.fork (leaf 0x18220420821) (leaf 0x12e82c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xd1d9c336)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13c848)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xb8d6a2d2)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xba15429845) (leaf 0x10e615428)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xe55c3250)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x14a8e4)) (leaf 0x1fa3ec7a87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1722d4548a5)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x105603404)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xdb5af24a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13be704de)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xc3d802fe)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11de34270)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf0dda256)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x15687c)) (leaf 0x78070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,(up h 70 [72, 66, 78] (by decide))⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 2 4 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 15 2 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 24 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 39 7 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 61 0 (by decide))⟩,(filled h 55 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1ca38c32863)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0x18a13422805) (leaf 0xfe5f525e)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xd65a5246)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13165b4b4)) (leaf 0x1e23a464869)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x11d80a)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11562326a)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xeb5cf252)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x1706d929e)) (leaf 0x1fe3bc5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x11a804)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x109e0c416)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xdfdb824c)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x1458da)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xcb58f240)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13a8c4)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xf55e33c4)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x15222442809) (leaf 0x5a09406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 22 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 10 7 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 36 7 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(inc h 54 7 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 25 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 7 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 19 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x3205c0a813)) (leaf 0x15a23445885)) (.fork (.fork (leaf 0x1822042083f) (leaf 0xf8dea25a)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xd0599244)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xd219431825) (leaf 0x129e4c276)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb7567236)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10d613424)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe3dc024e)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1576a7290)) (leaf 0x10f1fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1422744c895)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x131832)) (leaf 0x1d2364648c5))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xd9dac356)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x140850)) (leaf 0x1e23bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xc257d23c)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11b62f26e)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12b8a6)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x14a23442883) (leaf 0x181efc2a8)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,(up h 70 [69, 66, 86] (by decide))⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 9 2 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 2 1 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 47 6 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(prev h 11 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 5 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 66 [65, 70, 82] (by decide)),(inc h 59 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xfa1b42e84d)) (leaf 0x11e22c4380f)) (.fork (.fork (leaf 0xca12422805) (leaf 0xfcdf23e2)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd55a3246)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x1306594b0)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xbc5712e0)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11462126a)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe95cb252)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x14e8ec)) (leaf 0x1fe3ec6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xb1d5c2b6)) (leaf 0x16e25c49887)) (.fork (.fork (leaf 0xda14426845) (leaf 0x108e0a412)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xde5b524c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1448d8)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xc958b240)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12263d272)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf45e13c0)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x2bf)) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,(up h 71 [69, 67, 7] (by decide))⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 21 7 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 10 5 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 36 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(prev h 3 4 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 0 4 (by decide))⟩,(up h 75 [73, 67, 91] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 25 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 13 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 7 2 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 32 5 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 19 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(start h 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1422741081d)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfadee3da)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xd2d9e33a)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12ce524a2)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x11c808)) (leaf 0x13a26c4581b)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x110e1a268)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xe6dc6250)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x1626bd296)) (leaf 0x4007e8fa1e83b05e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1a2334648c5)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x106605408)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xdc5b124a)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1428d4)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xc5d84306)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x11ee3646a)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf1ddc256)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x158900)) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 21 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 35 5 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 77 [78, 69, 13] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(inc h 50 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 24 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 6 2 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 31 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 63 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1fa3ec3e87b)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0xce12423807) (leaf 0x1005f925e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xd7da8248)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13466127c)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xbf57723a)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11762726c)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xecdd2254)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x1776e72a2)) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xb45612c0)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x10ae0e41a)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xe0dba24c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x15069928c)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xccd92242)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x126645274)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x12d8aa)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1922a444809) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 22 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 4 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 56 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 1 2 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 45 6 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 8 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 33 6 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x15e23c1780f)) (leaf 0x1962ac4788b)) (.fork (.fork (leaf 0x1021041f821) (leaf 0xf85e925a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x122814)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x12964b276)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x11b806)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10ce12422)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xe2dbe24e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1546a1540)) (leaf 0x3f43f87d8f21d43685d07a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1722a44c889)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xd212422809) (leaf 0x1035ff260)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xd95ab354)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x137e6827e)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x11e88c)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x11a62d26e)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xeedd63aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x14621441803) (leaf 0x154878)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,(up h 69 [71, 85, 101] (by decide))⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 46 7 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(prev h 11 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 59 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x19231c24847)) (leaf 0x3183305609011a2284200c)) (.fork (.fork (leaf 0xca15424845) (leaf 0xfc5f13e0)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xd4da2246)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13d8ca)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xbbd702de)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x113e2026a)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1298a2)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1696cb29a)) (leaf 0x1fe3ec778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xb0d5a2b2)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x108609264)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x12681c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x108177) (leaf 0x146685286)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x120810)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12163b272)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf3de03be)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x15222443885) (leaf 0x2bb)) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,(low h 70 [69, 72, 66, 86, 102, 6] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 21 6 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 10 4 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(prev h 3 3 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 52 7 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 0 2 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 25 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 42 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 19 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(start h 5 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x14226410819)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xfa5ed25c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xd259d338)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12c651278)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xb9d6c2d6)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10fe18268)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xe5dc4386)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0x14b866)) (leaf 0x4007e8fa1d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1722dc5a8b3)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x105e04406)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xdbdb024a)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x13f6774ec)) (leaf 0x1e23bc748d1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xc4581300)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11e635468)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xf15db256)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x15787e)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 21 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(prev h 2 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 15 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 40 7 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 31 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 62 0 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1d638c35863)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xff5f725e)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x124898)) (leaf 0x15229444829)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13e8cc)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xbe57523a)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xb215424819) (leaf 0x13683c)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x12a8a4)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x173ee02a0)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xb3d60234)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10a60d418)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xe05b924c)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x14d69328a)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x121812)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x125643274)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf5de43c6)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1922a44c889) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 22 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 4 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(inc h 55 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 1 1 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 13 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 44 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 33 4 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 19 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x420740c815)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x18210418821) (leaf 0xf95eb25a)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xd159b244)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12a64d276)) (leaf 0x1ea3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xb8569236)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x10de14426)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x128820)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x15b6af55c)) (leaf 0x1141fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722dc4c897)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x104e02262)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x12589a)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x13ae6e280)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xc357f2fc)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11c63126e)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf05d9256)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x11a22442805) (leaf 0x1558fa)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 48 7 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 24 2 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 39 5 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 30 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 66 [68, 70, 2] (by decide)),(pinD h 60 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1ae34c2b853)) (leaf 0x1422444788d)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x12f8ae)) (leaf 0x1822fc5c841))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd5da4246)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x130e5a4b2)) (leaf 0x1d2394648a9)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xbd5732e4)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x114e2226a)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xea5cd252)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x14f86e)) (leaf 0x1fe3bc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xb2d5e2ba)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10960b414)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xdedb636a)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x149e8c288)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xca58d240)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12363f272)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf4de23c2)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x15226444885) (leaf 0x9211404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(up h 72 [71, 70, 80] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 36 6 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 16 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 0 6 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 25 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 13 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 43 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 7 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 19 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x15229c14827)) (leaf 0x19a2b446885)) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfb5ef3dc)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x123896)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12d6534a4)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xbad6e238)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x111e1c268)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xe75c738c)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x14c8e8)) (leaf 0x1fe3ec7b8ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1e23a4688c9)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x106e0640a)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xdcdb224a)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x142e7e284)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc6d8630a)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11f63746c)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf25dd3b8)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x2b3)) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,(up h 70 [66, 86, 102] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 35 6 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(inc h 3 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 24 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 12 6 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 41 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 6 4 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 31 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 18 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(start h 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x19231444885)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1015fb260)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0xd85a9350)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x134e624c2)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xc057923a)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x11862926c)) (leaf 0x10e1d9))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xed5d3254)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x17aeee2a4)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xb55632c4)) (leaf 0x13225444819)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1338b6)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x12781e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x14785e)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xcdd94242)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0x1c220430859) (leaf 0x13b846)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xf75e725a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x113189) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 23 2 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(prev h 11 4 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 37 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 4 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 29 6 (by decide))⟩,(bitC h 43 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 17 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(inc h 57 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 1 4 (by decide))⟩,(up h 76 [74, 68, 12] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x13e23c0f80f)) (leaf 0x15626c4788b)) (.fork (.fork (leaf 0x1821041f831) (leaf 0xf7de83ce)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xcf597242)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x128e4a492)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xb6d662ca)) (leaf 0x1b22e44c819)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10ce12266)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xe25bd24e)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1546a128e)) (leaf 0x1fe3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x16a2944a885)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xa212422809) (leaf 0x102dfe260)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xd95ab248)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13766727e)) (leaf 0x1e23bc758af)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x11e80c)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1378be)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xee5d53a8)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x17e6f52a6)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,(up h 69 [71, 77, 85] (by decide))⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 20 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 34 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(prev h 1 7 (by decide))⟩,(up h 76 [92, 108, 12] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 46 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(inc h 11 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 38 5 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 17 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 58 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xa213424845)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0x18a13424845) (leaf 0xfc5f125c)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xd45a1340)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13d84a)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xbbd70238)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x11361f26a)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x129822)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x14d8ea)) (leaf 0x1fe3ec778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xb0559232)) (leaf 0x16e2644b887)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x132834)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xdd5b3364)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x106a0b) (leaf 0x145e84286)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xc8589310)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x139842)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf3de0258)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x3185309611021c41006) (leaf 0x2b9)) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 21 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 10 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 3 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 0 1 (by decide))⟩,(up h 75 [76, 67, 91] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 12 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 42 6 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 6 7 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 32 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(start h 4 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x13225c0c817)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12e8ac)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xd259d244)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13c8c8)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xb956b2d4)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xba15429815) (leaf 0x134838)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xe5dc4250)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x15eeb6294)) (leaf 0x4007e8f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1722dc548a7)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x105e04262)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xdb5af35c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x13ee764ea)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc458123c)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x11e635270)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xf0dda3b2)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x188f0a2ac)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 9 6 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 2 5 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 49 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 24 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 12 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 40 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 5 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 18 4 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 61 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1ce38c33863)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0xce13c24847) (leaf 0xfedf625e)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xd65a5348)) (leaf 0x1d22e4548a5)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13e84c)) (leaf 0x1e23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x11d88a)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x115623444)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x12a824)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x150870)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x11a884)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10a60d264)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xdfdb836e)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14ce9228a)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xcbd90240)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x124e42274)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf5de4258)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x15226448889) (leaf 0x9a11406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 22 4 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [82, 92, 116] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 13 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 44 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 7 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 33 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1a624c29813)) (leaf 0x19a23445885)) (.fork (.fork (leaf 0x10210418821) (leaf 0xf8dea3d2)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd0d9a244)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xda19431825) (leaf 0x129e4c496)) (leaf 0x1d638c51863)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xb7d68236)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x10de14266)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xe45c124e)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x157ea8290)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1722d44c895)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1318b2)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12581a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1408d0)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xc2d7e23c)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11be3026e)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xefdd8256)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x18a23444885) (leaf 0x15587a)) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,(up h 70 [69, 66, 102] (by decide))⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 20 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 34 6 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 14 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 47 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 18 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 66 [68, 70, 98] (by decide)),(pinD h 60 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1aa34c2a853)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0x18a19424845) (leaf 0x12f82e)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xd55a3344)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1d21e434849) (leaf 0x130e5a27a)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xbcd722e2)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x114621440)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xe9dcc252)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x16ced229c)) (leaf 0x1fe3dc778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xb255d2b8)) (leaf 0x12e24c43817)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10960b264)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xdedb624c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x14968b288)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xc9d8c240)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x122e3e272)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xf4de2258)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x15224444885) (leaf 0x63e)) (leaf 0x3205404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 34 [36, 50, 98] (by decide)),(pinD h 22 0 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 10 5 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 52 [60, 36, 116] (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 16 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 53 7 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 0 5 (by decide))⟩,(up h 75 [73, 67, 11] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 25 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 43 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 7 3 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 68 [66, 72, 84] (by decide)),(finish h)⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1c628c31823)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xfb5ef25c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x123816)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x12d653278)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x11c888)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x11161b268)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xe75c7250)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x14c868)) (leaf 0x4007e8fa1e83b06e0bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c2364688c9)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x106e06262)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xdc5b1360)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x14267d284)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xc6585308)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11f637270)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf1ddc3b6)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x18ff182b0)) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 41 6 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 6 3 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 18 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 63 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15229444885)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1308b0)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xd85a9248)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x134e6227c)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xbfd7823a)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xc216424819) (leaf 0x117e2826c)) (leaf 0x3b03e06c8d61a83204c058))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xecdd23a2)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x152874)) (leaf 0x4007f8fa1ec3b86f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xb4d622c2)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x133836)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xe0dba372)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x150e9a28c)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xcd593242)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x126e46274)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xf6de625a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(inc h 11 4 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 37 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 4 4 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 29 5 (by decide))⟩,(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 17 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 1 3 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 45 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 8 3 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 33 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 20 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x19e23c2780f)) (leaf 0x13a23445885)) (.fork (.fork (leaf 0x1821041f821) (leaf 0xf85e93d0)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x122894)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xd219431845) (leaf 0x12964b494)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x11b886)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x10d613266)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xe35bf24e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x148860)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1d232454889)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0xd214424809) (leaf 0x103e00260)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0xd9dac248)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x13866927e)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xc1d7c23c)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11ae2e26e)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x12b826)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x11a22442883) (leaf 0x1548f8)) (leaf 0x60040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,(up h 70 [69, 66, 78] (by decide))⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 20 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 34 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 47 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(inc h 11 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 38 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 5 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 66 [65, 68, 70] (by decide)),(pinD h 59 1 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xf21a42c849)) (leaf 0x11318d)) (.fork (.fork (leaf 0xaa12422805) (leaf 0xfcdf225c)) (leaf 0x37c3005f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xd4da2342)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xd219424829) (leaf 0x13065927a)) (leaf 0x1d239c648a9)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xbc571238)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x113e2043e)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xe8dca252)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x14e86c)) (leaf 0x1fe3ec7787f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xb155b2b4)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0xba13425845) (leaf 0x108e0a264)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x12689c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x10c177) (leaf 0x144858)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x120890)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x121e3c272)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf45e1258)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x15226444887) (leaf 0x2bd)) (leaf 0x2a04c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,(bitC h 5 1 3 (by decide))⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 21 7 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 10 4 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 3 4 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 16 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 127 [125, 119, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 0 3 (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 25 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(start h 6 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x13a26c0e81b)) (leaf 0x15a27446885)) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xfadee25c)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xd2d9e244)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x12ce52278)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0xba56d2d8)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x110619268)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe65c5250)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14b8e6)) (leaf 0x4007e8fa1e83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe3dc5f8b7)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x106605262)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xdbdb035e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x142854)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xc4d82302)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11ee36270)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf15db3b4)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x18c7112ae)) (leaf 0x7c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 9 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(prev h 2 7 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 15 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 18 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 62 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1021fc3c877)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0xae12423807) (leaf 0xffdf825e)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xd75a7248)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x133e6027c)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xbed7623a)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x116e2626c)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xec5d1254)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x151872)) (leaf 0x4007f8fa1ec3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xb4561234)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x10ae0e264)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xe05b9370)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1468dc)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x121892)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x125e44274)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x12d82a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x15226444809) (leaf 0xb21240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 22 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 11 2 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 37 5 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 4 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 17 2 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 1 2 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 33 5 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1322540c815)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0x18220420831) (leaf 0xf95eb3d4)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xd1d9c244)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12a64d498)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb85692d0)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0xb215429815) (leaf 0x10e615266)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1288a0)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x14a864)) (leaf 0x1161fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c236450899)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x105603262)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xdadae24a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x13b66f280)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc3d8023c)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1388c0)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf05d93b0)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x14a25446885) (leaf 0x1857032aa)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 20 7 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 34 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 2 3 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 49 0 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 24 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(inc h 12 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 39 6 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 5 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 18 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 66 [70, 74, 82] (by decide)),(inc h 60 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1b634c2d853)) (leaf 0x1a22444788d)) (.fork (.fork (leaf 0xaa13422805) (leaf 0xfddf425e)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd5da4346)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13165b27a)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xbdd742e6)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x114e22442)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xeadce252)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x14f8ee)) (leaf 0x1fe3bc6f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb355f2bc)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x109e0c264)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xdf5b724c)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x14585a)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xcad8e240)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13a844)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf55e3258)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1922a444885) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 72 [71, 70, 104] (by decide))⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 22 2 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 10 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 36 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 3 7 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 16 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 0 7 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 25 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 7 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x15a2ac1682b)) (leaf 0x15a2344280d)) (.fork (.fork (leaf 0xca13424845) (leaf 0xfbdf025c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xd3da0246)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12de54278)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xbb56f238)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x13583a)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe7dc8250)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x165ec4298)) (leaf 0x1fe3ec7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x119802)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x107607262)) (leaf 0x3943a86d0ce1963084504a))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xdcdb2362)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x143856)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc758730c)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11fe38270)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12c828)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x2b5)) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,(up h 70 [66, 86, 6] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 10 2 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 3 2 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(inc h 51 7 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 24 7 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(start h 2 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x13a25446885)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x101dfc260)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xd8daa248)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13f84e)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xc0d7a2f2)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xf216424819) (leaf 0x118e2a26c)) (leaf 0x1101d9))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xeddd4254)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x153876)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xb5d642c6)) (leaf 0x14226444819)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10c611266)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x12789e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x1478de)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xce595242)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x13b8c6)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xf75e73cc)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x13623c4688b) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(inc h 11 5 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 4 6 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 29 7 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 17 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 58 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 1 5 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 20 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23f44884d75931e263440a89349ae7263c4c689651032259a6b8cd5d1ac234d45fa898f131a25744af894b129a24fc4958d6f1196237447688fd121a241448380cf09461efa6b7c94d1296263c4c688c3118a034425287be9ad7359c6b5898a9acf25f469b897e9ad735ac6b28d6912f225ec4b289671ace243c4978bf312ba35b64a5881712992fce5f989429acf259c4b289051022241a6b4cd651ad224526b2cd6517ea23fa6b2cd651a6a23ba6b2cd611aca237a6b5cd5d1ad535866ae8d61119935766ae8d33117135766ae8d631ab2228c45288991136222c43b88710fde21ca6b5cd6b1ac235946b48bf51a6a258c5f9894312c225344a588cd11be23bc47f8915125e243c4888905120e23f447688dd1196230c46280d3094e1efa5f9cd691aba34cc6b08d651a6a2fd46ad8bf31abe244c451892d11722514466892911be243c47788fe9ad335a45fa89009ad335a469a88f09ad335946b488e09acb35846b288d09ac3358469988ba9ac335746b088a89abb358c6ae888c9ac7221469888869abf357c49a4d6b9ad62fd469a8d691aca34cc6b08947129224d46ad892d17e6244c48088f111c2234445d88a71abf22643fc889a97e724d4482880f120d356e49a891b102624726b5cd6b1aca35a45fa8d351a6635744988933123624746ad88bb11a2238447889011226245448288ff11de237c46688b917e62234451809b11312fce4428bf3110d356e6b08d5d114e22a444d888d18f6221a6b5cd6b17ea34d46b48d651a6635846ae8d59122e2464482890111e2238446788d1118622ec45388a91132223c008887110ed35966998d65117934ce4588d33116535ae5fa8d6b12052fd647a8d3d11ed35ae69a8d6b11e534d64728d3511cd35ae6b48d6b11c535a66b48d6511a6235446188bd11622fd44594d6b9ad635a446b4d6b9ad6356c4604d6b9ad6357c4574d6b9ad6358c44b4d6b9ad6359c4414d6b97d22f9c4374d699ab6359445f4d5b9abe356c4564d5f9ac6357c44a4d639ace358c4404d6797ce2f944364d659ab635844554d5b9abe356c4494d5f9ac6357c43f4d6397ca2f8c4354d619ab635744484d5b9abe356c43e4d5f97c62f844344d5d9ab6356443d4d5b97c22f7c4334d5997be2f744324d5797721f4c5db4d4d9a9a2bb26aacd4d15d5354e6a68ae89aa335345734d4f95ca35363e48ae29a97002441a800a9a930024419800a9a8f0024418800a9a8b001441780069a87001441680069a83001441580069a7f002440d800a9a7b001440580069a77000440380029a73000440280029a6f000440180029a6b000440080029a6700043fd80029a6300043fa80029a5f1f543e587e49a5b1f4c3e487e29a571f2c3ea87e09a531f243e987de9a4f1cfc0054d258e7a002a691c73b0015348639c800a9a3f1cdc0054d1d8e6a002a68dc7210015346638f800a9a2f1c740054d158e36002a689c7190015344638b800a9a1f1c540054d0d8e22002a685c70f00153426386800a9a0f002c38580089a0b002c38480089a07002c38380089a03002c382800899ff002c381800899fb002c380800899f71b2c0034cf98d92001a67bc6c7000d33d6362800699e71b0c0034cf18d4a001a677c6a3000d33b6350800699d71a7c0034ce98d3a001a673c69b000d339634c800699c71a540034ce18d26001a66fc691000d3376003868f0009336e003868d00093366003868b0009335e00386890009335600386870009334e0038685000933463388002999f19bc0014ccd8cda000a665c66b000533262ba8002998f15cc0014cc58ae2000a661c56f000533062b68002997f13bc0054cbd89da002a65dc4eb001532e6274800a996f139c0054cb589ca002a659c4e3001532c6270800a995f137c0054cad898a000a655c4c3000532a62608002994f12fc0014ca5897a000a651c4bb0005328621f8006993f10f40034c9d8876001a64dc439000d326621b8006992f10d40034c958866001a649c431000d32462178002991f10b40014c8d8856000a645c00308520002644c4050005321e2018002990b10040014c8387fe000a640c3e1000531fe1ef800298fb0f740014c7b87b6000a63cc3d9000531de19a800898eb0ccc0044c7386620022638c32f001131be196800898db0c6c0044c6b86320022634c3170011319e18a800898cb0c4c0044c6386220022630c30f0011317e185800898bb0c240044c5b860e002262cc009060a002a62bc0090606002a62ac2d50009314e169800498a30b440024c4f859e0012626c2cd0009312e165800498930b240024c47858e0012622c2a30009310e150800498830a7c0024c3f853a001261ec29b000930ee14c800498730a5c0024c378526001261ac291000930ce147800498630a340024c2f800a0a2c0034c2d800a0a240034c2b800a0a1c0034c29800a0a140034c27800a0a0c0034c2584fa0002611c27b0001308613c8000983f09dc0004c1d8326000260dc107001130660828008982f040c0044c1582020022609c0ff0011304607e8008981f03ec0044c0d81d20002605c0e7000130260728000980f017c0024c0580ba0012601c05b0009300602c800497ff015c0024bfd80aa00125fdc05300092fe6028800497ef00fc0004bf5807a00025f9c02500012fc6011800097df00840004bed803e) (q (ReplayFast.packedGroup 6 0x20247834f3386a20dc2798c19d036216b2797c6550cb61f72796c1f50c061f12795c1f103ee1f1c794c60b0f853c9e02680d89e4b021403180b89e471ab43598d2a9e4303247358d289e3f1bdc67286f29e3b1efc06d880d01b93c6e3de83d7107a0f4a781cf030ede1f0a78cc7bf008a036a78bc7c30362073a78ac67d0d0631b613587ce982b1ef400c8e67182a31b46964f138eba21743ad4f118baa3652787c1371a593c363eb808f010a34a415b83749e170d1477387569d433a843e14f0980c63c1e03a8d289e0b1ddc1c687d89bf337e40ef4f0386b61f5a780c0e10f7d3bfe3e18ef90b0606c43e24efd9d7e3a9c6fa4efb81621fac05a4ef9839a1f0a77bc6090c021f0c3e281b103993bd63998ef386e21f5a778c4ff0ac53bbe2bb857d1ddb07743e24d838f82044c6c14eeb9ae23a6a774c2eb05e61bcc773c67d0f9d3b9608e81210f7a3b8e1f6853a9dc31f3c1408edf844209aa76ec7d903da0d446f54edb8d5e1aa46954ed98f7e12d441f84b298e31f040c3818f182631c46964ed781b21efa76ac06f00c234a2769c7c30aee185c2e24ed19af611ec767ce29015d3b360f681e303de1f643e287750f713b2e3ec87750c021ee2764c2490f993b1e25a87be9d8b0ee41094ec383d2086a760c7c10f7e3ad43ee84b1190e159275fc7470e8234ba75ec1cb0f853aee24484950fb93ae60f482169d6f1efc73a8d2b092212d270cc5171c313ad620684130fb93ace3e084210ac53ac631887c69d5f136426a82149d5b35ec03985ac9d570ebc754c1e904293a9e3a587451a5d3a963e187c50aee386c2a885fa9d3f044474f4ea383e207a473b8ea18aee1f1274fc113022e1ef474ec4570b453a6e2b187c09c371f0c70d85c49d33115c28385ac9d2f0b0c3e64e958b0615dc7394e9383921f0a748c51d0a853a3e00b87bc9d173a2c5b14e8d9d162d92744ce8917313a2e5af8d4316c13a265ca8d49172d3a1e73a8d2b1d0b15ec2d64e378aa238da741c1ed0f8607b40f481f10f8a15dc2e14e4f9c9e2dca740ce4f16e939fe2ff86010c061f0c3ec8351039139f66a3830c9cf7180431a4e798fa219ec3ab4e778bf21f1273ac44908ba34aa739c1d10f8539c66a082949cdf1a0c33f8e6d84a21f32735c49d019a1f12734c7c7099e18c2733c24f0f99399633c86f29cc709343e64e61856a0aac6944e5f8bfe18d272ec2b1054e34a272dc6090c6939662b387c09caf148c09a87c29cab133c3184e5382ba0cf40c44e519a8e0d0c1864e4f96de35145b84e4d87da392e27b85449c93136c2ed86309be715646f94e4786460c32722c1ed0435390e3e380f7042539060ce81b89c7f1ef4039811d002538f636d8d2a9c771f643dc87b7198633443ee4e398f6e1f6271bc54b1a5d38d62bb87c503d2366a719c5770b5538c66bd8453089e0364717c0430f7938b62bb85aa9c5710643324e2980620fc43de4e278eb21f42677ccef1c4b324c6954e238f8617142df857b1c4333bc6954e1f8d9e34aa70ecd2b0af6117c2e14e1b9bd238662908d2e9c2f01b43df4e1588da170a709c7730f6d38460f181f51b45383e36786f89c1b1f44398867f0ead382e1fa853a9c130bac17387bf1c0f10843e74e058a2213e46974e03805a01cc0574e018a0613cc6974dff87021e0c3ec4dfd8f8206346fdc1571bf305746964df78f8a1df425085f89beb0eac3ec4df38ab605646978df19a9234b26f7c2af054a34a26f6c7c10a9a13e42b44deb87521f626f4c7c30a2e15e42e24de78f8e03c43184de58c621f1a6f1c2530f9937865ed8bea9b0336045a34ddf9b022d126eecd81168535fe6bf8a389bb735fc51b4dd99afe28d26ebcd7f146537566bf8a309ba735fc5174d6b9ad627126b7cd6f135d37466b789ac9b9f35bc4d54dcd9ade26a26e5cd6f134d359e6b389889b93359c4c34dc79ace26126e2cd671305370e6b389809ad335a44bb4dc19ad225d26b2cd6512b536fe6b289589ac335844934dbd9ac224926becd7d121536ee6be890897eb2fd447d4db997ea23e269acd3511d536de69a88e89abb357446d4d779aee23226dacd77118d34ce69988b69b6734cc45a4d639ac6222a6d8cd63111135666ac88789b5f356443b4dad97ba218a6d5c7d50f0936a63e5865e9b4f1f542c54da58fa60d7a6d1c6350f8d368600e87bc9b3f15dc6cc8d9d86a21f0a6cdc7c506fe055c0d981de9b3315dc2c18d97839e1f0a6cac4ff0b45331e663875d0fa1364e10a87c69b2315046c7c51b0a4e34ba6c6c7cd04420a041244d8b8f9a19f434187cf1b1308841244d878fa219f43ab4d858eea1e526c1c199030d360659f8d3b168135fe5158d3914592fce52481a9149535a66b2895f1ad22fca6bcc09101261f0c69484731a8234aa6b2cd611aca35e26b4cd651ad224ba6b0cd7d1ac224326b2cd611aca24426bec905120e35ee03887bf08b601dc3de4d79925624fc4a08d5b124935866b08bf511f935866b08d3511d935866ae8d6111b935766bb8d5d119535de46188c51ae335c43df841b08461ef402587c09ae3011c02787bd083e1f026b5cd6f1ad626c26b7c9a31a7e26926b5cd6b1ad235944cf898d1aea35bc4a1892d125e246c4878099120935be6b38d6b1aba358469a8d6517ea267c6ba89a1131235cc4ba895d1ade232c46e8d7111da) (ReplayFast.packedGroup 6 0x35c402680430f9e1ef431d8664a0530f041df87dca04f3cfc0ee50258f7e0b8406080dea0471adc80a900ca0431d5c3e8501f8eae1f4280ecd7b08ae02bc01687bca037141c3de4ce58fb2339467487b6a0330dd43eb50178a2a13f469750158e661f42809c3ef07f21ef4808c06b015d403e29e8caf0a7540361b787d6a0171d5c3e850098b56325c2d150078f8235642b38cb11c653ca63df8d71083a3ca2802c5071fc5400e1f983e70fb940066b8804d095d3ffe68c8d2e9ffb35c420b8fd70f793fee03c8d289ff3062c3e04ff78dee12bc2598cf71ce93fd66a48d2e9fe703b405a8c0d04353fc665a8d2e9fdf15ec22285ac9fdb38642a24feb8eca168a7f4c49b1ced3f9e36786f69fcb3afc7e88f8d8af216b2719cd211a5d347e2bc85a699cf1cac75f4f038fb20dfc3e24fcf8fae0b041c7836f1f021f5c160838f06de1f44191831d10723f3c3e2837f070a1f646968d3f1d7e1d943cd4fcf8fae0b041c7836f0fa20c8c18e88391f9e0dfc1c287d91a5a34fc75f87650f35338664c8c9b1ced3f6e3e1858508be174c2e14fcf8fae0b041c7836f0fa23f3c1958323063a0dd47e2839110720e4c7ed8ce10f361d5c66f86e50cfa3c0c67387cf0f7a3a540268f151fbe091410e8c531a3e38cc6398d2c9d2b1f0428084171ab138ce69f8e330f860d443ec87651d7d347e3a08d1f0fb20d3c6948d3d1d2a1aac7e98f8c9d2b03bc03080ae9c671d942838e329fbf3f7c3e74e339c6638647f1854107e234c6077806d015d339e41c86f719ce19dc33e86830d021e6c6988e949fc7174c7714f038cfa1f3c0228fd69a631f3c41c8ce7071e0e441c984ff0eca34c43ec8f030f6e3afc3008d3f1ab6085c696818118e609ba698c4ff06a20d4c3e185cb0aee3a4429d85431d4a31f470c86130fba34842b58c830be93a5633e87cf0d060e4441c83930f82013478a8fd704de08743de8c5318e634b469f8e951a6235ec0778ed69d2b1f04085818902b2304c60b8e9503723f860338d289d2b31141a78e951ce61f6430a85fa9a63141c3b28ebf0fb20d443e185cb1fbb15dc2d64ce18fa21bb43ab4fdb8fae0b041c7837510721efc7ed86e71d5e339e1ce87d91e063f1c3db4fdb8fae0e3c1608fc506de0cac7e787bf0fa20dd47ed8ce71ae212bc6708fd31e3e19f43e78fdd0f82012422b87bc9fbb35c427f8d590092115c3de4ce786563f6c3df87d106460c741c8883907261e6c3ab8cdf0cee19f434186811fae3f4c3e7826f0f7a33ac6738c731a5a1efc22b87651fba12ba6bac0651ae93f7669f8fdd1d7e1d0c3ec8ebb06a234c41f287c30a3e15041e483e29fbf09bc120826c9fbb34fc69787491a323aec1f285070a813f6e3df87d107220e4c76c84b30f7a35c47eb87569fb32ffc6944fd78cfa3c547eac2210f9d3f4e248849b1a553f3e3eb82c1071e0dbc1958fce9dc31f3c0248ee09fa3142427a8ebe9f9f1f4437787569f9b04743de4fcb87aa1ef27e4cd71082e108477087bc9f8f07bc31187c29f8b1f5c194836e9f87095412e87da9c67172c71985430eca38627e0cd7100923cda6e0cc1f0fb535a63de80130fce00626d7ce0d0f9935662b187c09ab71f042a585689aeb042c0d581b89acf135426c82129a6719f43e84d77993234aa6b9c0c51a51357e6af893a9ad735ac6b7cd6f1ae635846be8bf51a6a35746bb8d331ac6227c44c8d67133626346de809f123535ce6b98d651ace266c6ba893a9ae7359c4ce8dc9133635cc4b84d5f9abe356c6de893c9abf357c6b1889f1a6635dc6ae8d3517ea35f46ad89209ac7358c6ac8dad10c2217c6d788710fd221ca6b3cd671ad236fc4a6894b1b82259440b89669f7f3efc3e28fc10f8e2b0c0f58ac09f7f3efc3ec8ac30c3a2b027e0cac31e5a2b027dfcac31e562b027decb571a822d627ddcb8f1a8e2e427dccb9d0fa21ccc5cd4fb79742352c5d14fb397962f347d98fb58efe1f127d9cbcd1e0a2f2a7d0cbbf17823e847d8cf030fb13e867d087d69f5f0bac3ca4fad826604b43ed4fab95de18f45784fa989fe14ea7d3c5c30f853e9677887c09f4715f40d887c29f432efc1a98bc09f3f35ec2d64f9d8fae3e6e1ab83729f33077c3e24f7b80da3dea7cbc7c7077a084a7cac12b024e1f6a7c9c2390fb53e461a08d2c9f1f26cc09089b49f1b1b346954f8b877a1f5a7c4c18f0ffe06327c3c08105293e164e3852313913e0e28f87dc9e9f1f047a7818c9f031f443998f709eff0b6c1728d289efb0aec7bdc039015d3de61e887bc9eef1f647818f6e9bc7092c3f68de29eeb34cc6bb4f738fae0af41ba4f718eba1f427b7c7b90fb13db6577864515e13dae57e8aff046a08f43ed4f139e261f427b0cf611ead3da63df8ed701ba01fc79f4f6788be11946954f659ae201347ab4f638f761f627b0c7cf108219a27afc6350bba16b27aec55b02be1f127adc7d90f6a215c3dd4f598eb61f427abc6670f9d3d563da87d89e533b5c03d87bc9e5b3cb47944f538cfe1bca7a8c7cf04de1fcc13a4f4f8f821fc40c54f4d8c0218243e2819d0f853d2e17a82f71a513d263e185c5109a16f274ec5071d393d1e07b8f459e4a39747a1cf35011e02c27a0c6dd0ded3cfe05e80c11a513cf633e875a9e771f140ed8c0503bd3ce609781291a593cde2b385631a42381279acefb015e))) (q (q (ReplayFast.packedGroup 6 0x35744ab4d5f9aba357a7d9cfb317a53e865d88fa09f6f3edc5d55041a0823ef2898d041170536065988d8097eb2cc45fa512f965e2fd2896cb0f163d44ae5868b1ea08f2c3c5904d4d9a9a2bea6ddcdbb15f541368269046a0c341348304fbf9f7e4182894ca6114ed449e52f8a76a24b298453c512394be29e26bfca0d1afd37165078d7e9d1b283c7464d6b9ad627d26e4cd6b13e536fe6df8dc89acb35946e24dad9b7e37127bacf75127135766ae89389b672f545eb4db190e236c26dac8731b61355e4388d569a6b21cc6ab4fbd9f7a2e126dccfbd170135766ae89209ac335746b04f759aba3dd27d9cbc91f653e865da8fa09f6f2e2c7db504196a241026c0cb3d1b012fd659d8d809bbf2ce46ef4ddd966e37726a6cae11a9936ee56f8d4c9aab2b746aa4d7d95b635526a9cad91aa5374e56b8d529aa32b546a8506395a635426a7cad11a9d411e5599046a0c32ac48235049955e412282acaad2091412e555904aa0a72aa48255059954e416281dcaa520b1416e551905aa09b2a448264fbf951e4132827ca8d209d415e545904ea0a32a248285045950e414282eca8520b9417e541905c9b6f36dc82f504394fe417a6dbca811b6e299281cca691b6f36dc5264e8b9b6e29426bfca271afd3a365148d7e9bb728946ed4e4f9446376a6ecca211bb13a0650f8dd89baf28746eb4dd59436375a81fd03f1ba9419650b8dd49b6f36dc832503f943236de6db89faa07b27fc6dbcdb713c13eee4f28db79b6e272a744c9cf1b6f36dc4db4dcd9b6e26ea6e8c9991ba1373e4cb8dce9f733ee46e64dcb932637326dbcdb71b953ee66db89949b9325cc6e44dc592e237226e3c96f1b8d40de81b8dc49b8725ac6e24db79b6e370a81bc96d1b6f36dc4a74d5f9b6e254a6b0cd611abd36f66de8d5e9b6f24dc6db891e9eeb36dc4914d639ac63dd2833d0671ee937865ec8de09b63217c6d84d5790c236c27d0cfa11aae40da7dbcfb71f723a245c68fbaa083410481e4fbd9f7a40fa820d0411d013ef67de8e4ea08341045b64fbd9f7a2daa820d0411d193ef67de8e8aa0832d548204fbd96a63ef2823d047207141268249042a097412c8225059a0b2415a82dd05b1f7d35fe6bf903a9bb7376c8294dd99bb241526ebcdd720c137566ea9062a0cb419450a8dd29b9726446e54dc392d2370a6aecd5d1af936de6db8dba9abb35745fa4db79b6e36e26aecd5d1a6936de6db88d91b6a22746d94db19b6236b443a4fb59e0a3ed2890c6b70f99447e15b87c320f60ab469481a106da3be288ec3f507f235ec0574ff79fee1efa7afcf5f0f8d392e01c8e4aa2371d5c3e851198eae1f4279bcf370f81445e3ab87d0a11b42343e0507d87ea41f27c3cd411f0d3ca62108f28a03b113c80e501387ea404a772c1111dc93bae0218eea9e7b3cf43e84ef79e5a3bda762cec50f8d3ae675c87c69c8f351c7234e5f9cbe1f1a724ce490f8d394e72987c0a22b35c42124d8b8cfe362a889c36f0fad44463af87d09d573aac3e3510f9a960cda886c1e10f89442e0ed87c4a213075c3e25107874a1f62882c5fd0f89440e31987c6a20315a43e050ff8aca1f0287ec5670f8143ee3af87d09a6f34dc26350f98bee1f1287bc2710f9d43d60c487c0a1e7092c3e650f186de1f5a877c7b30fb143b625a87bea1d700643de50e9802a1ef2873c5bf0f8543962fd87c4a1c716f43e150e18b8e1f0a86fc5c50f8543762e087c2a1b712c43df4da5a05e369286ccd450d99435e69f84f0a1ab34f42204d79810e35e2869cd430d4d434632887cca19f34dc07550cd874e1f62865c1d90f89432632987cca18f351c38950c5831a1f02861c18f0f8143060c387c0a17f08643e350bd842e1f1a85dc3790fad42e61b987d6a16f0ddc3eb50b584261f1a859c2150f8d42c625987bea15f12bc3df50ad896e1efa855c3d70f7942a606e87bea14f037c3df50a584de1f3a851cd410529428613987cea13f006c3de509d80261ef284dc64f0f99426632687cca0d7348483550978f7e425626a84b49be705846f950938346161c3e150918f8a32d465b85faa11f151472683f1015d423608e8186a1171f047fc818702ba055c62ecc5d1a5942263ca87a30df9421e33287cea10b01cc841c02f015d420633f87609bff3c146ff87c4a0ff31e463f8540a0fb38a41f78f250f7941ee042808f1a51339e3e8875719ce1d6a83ccd410d2d41de0f181ed0f8a1dd43ec507583c607b43e28d850fb141ce3a6874f0fb941c63e8867f0e5e1d5a837c7d7076641b61a89018a0d734647f84fb18b9638642a1502fa05e3ec2834c44f0bb2365269ccd390329358e6b188a0a0cf358c44f5065947628f2831ca3b147d418651d8a40a0bf2a4c54a505d95262a5a82dcab5156d416655a8ab89f7f3efc56250579f7e2b1a82aca3b1485414e51d8a44a0a32a4c54c504f95262a6a826ca931539412e55a8abaa0932ad455e5047956a2afa822cfbf1591410e7df8aca9f7b3ef45ad50419f7a2d7281fcb7716f140f65bb8b7a9f773eec5c94fb99f722e7a7dbcfb7174940ee51d8a46a0733efc5664fb39f662f3a6b7cd6f138140de5dd8bbc9f433e845e150359ade270a6b5cd6b13b9382e2ec8e0aa06715542a68d2ea063311461c80b4a05f0d4c3eb4e4b805e00ec72587bca05b0d1c1a48d2ca057) (ReplayFast.packedGroup 6 0x172c7d88e192493211c2a24fed8b963fb2923c4f524561c94697524185de0b7c910907b248240c2922cb1713a22cb44f38ddf14022d3c6ea913114a63edc5358b8920be36e481d8b4d20c6377457a8b2916022c526bcc46d1af136c66ab83c51b61490e79f923aa48340543e1923f8a82214c29d4df182d237c4819523d9dae205c071523b9e021ff48535239a46648de27b850d246b34bc75f87251ee148ce2a2853b0e563862918cf3f219548be75f8f709a6f1b7c69b522d857e1f32915c7d11c52406c29d87cd1fa219fc7135229857e489e83887cca44b0fbc71487cd24470afc057522185be0bbc694521f8ef61dc47ca521da1223ffa90dc50909ea34ba8e5c0372395406e714802f203614ea90cd07b016948463e890710cfa1f343e791d305be4842749cd451a5136467148d911d2547b681d8dc720be373c53589bd14a627448f652178f8641ec77c835d1a51482624f920898c73b246318d2ca42b1dd43cb52138f9e19e48f24e159c2a1f0a908c2ef20f5483e6c78d4b1cad478e8f18898a41b4804022920b8a1e1ef2904cf210926481e6a18d2aa3eb046c08c91f51ab1481601c8e61015d480e3ba8798a1432df43708b7e98df31bc85052019ae206046ac51ff8a8647f68359100a3f738042a151f9a0ee1e628fbc7bf1af601cc85791f5882e1ef28f9ce1f1c7147c67908eeca3df3f1c3ec51ed93ce28046ea51eb964a097c59151e98c8242628f3c44708b234aa64dc7730ee2386486f90e7193633ac6954e2199ee38828f2c63b210d478e714889aa3c31f3c8528c6d043a3f0a8efc3430f9d477628c8540a3b741cc30c8f6e9f87022c0448fc320f547661f583e520e5475e19e8d2ca377115c3de4e158b1238527cac7d9218b07a43e251d58f8204443e291c50f9a1f048ea80410ffe43140ae81551b5a054c8c98f951bfa09fc8dd51d58f8243048618e530686056c0aa8d2d0f9a36b47c990f304d2398a8e9c0b50fee02e28e8c08f055602d28dec7bf1a5646f48e7cfd30f8a34ac0ce84931dd9473624f84931a55472e01587daa393150c41d853ca38f1ef40178221009238fa8e2c7c5034a470e0ab8f98a3831f4433b86f719a243ea8d6c487235946fe8738c9b21bd46f622390aca3773e4c87951b99f423eca8dbc16b1f3146d624584970fb946ce1f287dca3632bbc1118af0a35f27e40af89f6a35b123c3ee51ab8fa21a0480551a98442012484e51a78f8633ec3b88d2b1c32326486e51a5993243b28d1c57909ea16aa649cfd30f8a06a464f8eed093e34aa64bcc971925468603987bca33f33dc6954f838a3a3e0a649cc931f4d467628e851f1d75466e3ec87c30f8a1dd471c8e1f0b0a33847d351999bba2e245a68db89e2f07d478b51978f7e3cfc8534e319c62113c3df51958c023d343e281f51b2d464e10f8e7ca323156c2ac8d2ea31f08748514de39bc61f328b7c53b201e45ba8c6ce1f0df1462e3df8417089a42ba8c4c6770de5461e70f86f8a30b1efc20790ad091e125c69551838f9a105c21087bd0f9e36360198d8ca3031f6479591069def3bfc77b8f2b0fb145fe4fc903313ed45f65fc8c451a5138be22784531c5e1efa8bdca491f46292a8bbcb25164645dc32b87dc9e1f272409889c69f2708cc7c94e1f8dae387a72bce571e1d3b7e3e780491dbd457e8808d5b22bd45e64a680c3129545de592865d164545d657f823b15f93b7e76f87cea2e73afc7bb5171996632c4872516f9a1a3afa710cc991c413ca67948e9aa2db40a48b5c7bd1f96210485551699c3214f28a7cd71229d459e3b48ebea2b33afc87d512b86ae3bca81bc41d0ac53a2e6bd807b0b4544a608881b89b5b0c9c1908d2c9f732ebc3a88bac9ac737346b18dc71b9e26f47dc8dcb13ce3a246ea8dad1ba226fc4ea89ed1ade37244ed89ef1b8a282472791291d1628147408a5d14b240dc5398a6f14d64184827905120ba36ec82a9053207644ac6be8dd320c62be457b8af516122c145808b1b162e2c545fa8b2d165245628b2c2252145458e33d87cea2c33afc7ac4fad9d7e3d527cacf951f5a34b28afc5511a5d45760cc821a9be71f146f990e4a2b72c9432c8b22a25f2c2c583912f16362c5c5958b2722b3377c6ee8b4f169a44c46dc8b891f6d3c0e2ff86091e05455e75f87d8a2ab35c42b090f4a2a70dec1c291518fb218043e2514f8ac243028a6c0330f79452e1ac9018a0631f5c8189149855a42e26aec2c10fad3ef620a87dc9aa32bcc581505ba0b635426a7d05b1a9d4176533905ca087299c821503fa07e293a832d065149d40de81f8a549f773eec4fe4d5f93c627f2744c9e3140540e64dc89cc9b9726e44e94dc39b86372a6dbcdb720723a2e745903fa07e40f681e8fbb9f7637366e68e889fef3c7c7fb4dcd9b9a3ee67dc8d5f206d358e6b18fbca0cf419c6ae4dbda0ce36f26b0d0671ac1451e8338fbc9b6f419c6db5039a0ce40e2745d0671d1540fe833903ea07b419c81e4fbba0ce3eea744d0671d1137368338dcc9f73419c7dc5037a0ce40da7bad0671ee9357e8338d5ea28b1b8c36051438dc619828a0c75307f944fe3a98426a27b1e2c3c4513b8f16163289cc78b0abd44de0fe8366a26b0d2c09d513386c60d826b2c7870c5135866b08d649f7b35844aa4dbd9b7a3ef27bacf7512a135766ae89509f7b)) (q (ReplayFast.packedGroup 6 0x15e465f85ad21ae06dc0af90c2a4e7172c3e8867d083249b43de84f50af23ab26bbc7c31c321f643e890af21b635dc9368d2f1d7e1ba43b590ee9aef1f0c2e585791bd243843b68d769af324d46de8d79123547b68f69062a4e31b7c26486f6997f32fc1e18e1f1a561bf46748ceb21c5492e3e687c70fae42fc83a87c3015e00bc3de879324961e52937c7550a81492e2e585070eca492a936c7d11d7e496c87d526b9a0e339a933ce1f0ded35e649a8dbd228e24744a58e6b1af149963ec8d2f1d7e1dac7b7520382b601047fc52518fae4944901926500da1f0403587bd0a1e01840378d7b0f8e03bc93387930eca49ac9068d590fa2105c93682ad057e474c3e6867f0f8a446c391915ea4db1f04932806b0f7a1f1c077806d0a1e499c6bd806f00c249ac6ac8417220248343c9876524da3c4c93787c523a649c480c90f1188a052c05852718fa20ef41d987d90cfe3afc88d9089197a19243258fcaa4df1f443e0915f0e4619fc80f526d81de1f3489b8fc523a60ecc3e290cf9b0a1f62935c7c701de1e4c3b287670f2a1ef428790bf216a3e5c90f907707661f643e88fc71b0a1dcc3e2926b055a0afc3e6867f1dfe3fd41e18f1b219e35c48e9526b8f7a143c3ec87d10f863cdc3e6867f1dfe15ec2e585ac9e6f1f643e18329217240bc2e58e191fca388c87752658f8e03bc92090710f99499e3e087cf24ce01ac3de850f206d499e93387c50f8e03bc3e787c1248249943e682bd055a0b1415b8f3f0cf21bcc88d8f130fa21c8c79b8d71095a3c02934c7cf083a484a933c7c701de1f3c3e0926700d61ef42879036a4cf1f043e792410f9a19e43ca877b22361f4439187291a5e13e48af5265a4821f343e780af005a1ef420e92129ac71d047bb4f7995de190457850cf8fa219fc25686f70f463c4a7fac7d11a5e3afc39190faa4c71ca431f90c6a26f1f3419480390162310c92bd0f31046398a901c7d724a2480c03687c701de066485a83b30fa242fc3c987670eca495a901c7c701de1f440cc90b507661f647cb90bf24821f3433f902b0f261e5483b921f0ee61dd43e281e70ece480c77f8d3d226e0ab415b922124c544de3e187930fb249043e687d10cfe1e543b987671dfe15ec3b2902b015e00a401687bd0896383405a87c308da34f481890b92442025491e809721aa44dc1e18ff51b493bfe70f8edb0df936465928b2304ca09643ed5203a4821f3433f87cf24060ab416282b70de63cfc78084ad2426421c3de863d005a044c84e52038f9e02bc01687bd2426107420c8f0103aa480c86151f9863e34b2901c147015d490601c9222a4bf2d2c3418b48a45321542d252518fae4944914925f057e41c43e6525f8f8213fc3e380ef1ab235c4880925f21660ecc3e887d920e21f349208d7b00de01ac03087bd1d2a40dc3e792030ece1d948fc85cb0b5a3f942bd85791ee2387c92d87711eb547e63e887c323f23dc43a387411c6e364477f51f9a02a1c9485c8e3706b23bfe8e987c4a40713fc6ca85a52406172c3e287c323a6023c77f52418f8213fc6ac8d71016a02bc714802f0f7a3a5481b8ed71e021f3c5fe9240a4bf1f0427f8d591ae203bc92f8d7b00de01ac03087bd1d2a40dc3e791f90ece433c3e185cb0b5a15dc2bd87c503d2474c3ec8d431a561dcc3ca50cfa0ee1e528fcd1f9236e365292fc0ef0f261e543b2925ea48f3d5468a8e38a4531f5c91487d724a21f1c0778bb30fa2298c5e38de1159e2f443c98765248e35ec03587bd0a0e1e5490890bf2166066c0cb83bd07662e1c3ec8db31f721dc43ba90a11f663e8493087c5235e45e4550907116261f3403587bd0a0e26d40378d7b16ce2ea43e891e313be263449a87c3219e405492d90b91a7e36c41ab83591e7e442c776816f02e205ac0ae8f31038206fc5098d2d0a72246c05889c71c8e464c11f824304561f3c5998afd16922bc47bc8d630832259a867c7c30f8a41c43e6806f0fa2402c6c886830cfa3b5479f87cf05be442c026816f02b6478485280b1189a09548675211a0ee487c3e192618b963ec42d6857924b547462e58fe4a48f1e4c3b287d70f2a1f1c07780af016a1f4483887cd005e1ef4283925f217e42cc1d987d90ee21dd492387c50f86474493092110cfa1f3c026918f24c73cfc07152618f8a41c43e6900b19ce405469f90b906ae07047cc8eed02de05ac0ae8f3f1a5a0894723525fa0ee46dc925525d86b23be292dc7250e5634ba92cc9c91b1e271a867d0cf239536466c887c29dff0d6477f4d9186b2023c6c880b0a3c31a0c33f91e10f99491e71487d10b96491c91952578fb23f1c6bd806b0f7a141c3ca90770ee61f0c2e58fe50b5a15ec6958e1f24ab1db487752538afe39da8dbc5cb0f85474e9108f3f21513b3e6a18f3ea4a31f1c07787d700da49443e084ff22021e4c3ca87650b32492c69290b307661f443ec90710f9a0afc0578e29245615143928ff0a49741dc90f87c3249638643e68545057e3b3a928c06d0f8e03bc3eb9251217e42cc1d987d920e2493c3e682bf23a602bc71487930eca16643ca853b0a8a1dc43ba90151c321f1485c87c31c8207048db5251a452493c03687c701de02bc71480b524a240543c98599217207143e887c32466487c3ca5251a47e14ec3e1859920ee1e62927c59f0f25493670c87c2a497) (ReplayFast.packedGroup 6 0x296c89287cd238e3b6494091b10f2a1dc43c98aa123822ecc6f08db317520afc5b38b13126a2f4492c89d513d628147408a5714ea41846dd8e1920ae41546be8af913a244b44f38a011baa294c538904520a6374c57b8bc71f663e8493b8af520c640ec82f8a6d20ca493c2e585a11abe14fc857903907ca0f341e384071b861f746ab8f75091a252a93bcb0b16362fd48508b8724ed45d63e682bf1bf3471465f8df8a4ef2c1c93b8b17164a2c8c59682631bbe34b45a79175233147ae3798f1f23d5308e37b87a321f53fb63ca921f0f261f3415f867d0de61bdc78f8cdf19ea43ec35d87a30d7e44f475b8daaa3d7337c7e9524ba0e2492a848ce1f0df948460418d28a43b41dc0f1921ca4ef2e1c93b524b8fae1f1c92587c10f9a0afc90887d90766354485987c303d21f143c987950ef64242908c7d70f9a0afc3e3924b0f8248441de90b30f261e5483a87710f8642463b284ff21223ec2908c7d70f9a0afc5b38b130f8e492c3e092510f7e28444ef896523c635844c68dd1206a37246f08acf126a2f445c390a117523a546c287930f2a1ef43e28aa10ee242140178efb14c602bc3b284ff22f635ec5e39259136a3acc4ec89bf0f9e2cd44f789d5236237144f591271416393c52d8a7320c236ec3e88bb31f72497c908926121661f0c53e83b31e86024482b8db323d6247482a8fb31b7a35f47d08dc715f2373c89689bd13a2279c5038e8114ae29bc82290531ba62bdc8978af520c640ec82f8a6b14a63754500917f0e4a1d1c7b8524ba0e21f1c3eb87d10f9a0afc92583bd216641d43e185cb0f261e543b2921f1d9a406470c8fb11ee240bc7698fd11f29492e3eb87cd057e1f1c3c987950eca492c3ec83b31aa242cc76690190f863cac90f902f250f172c7d885911c35492e92887bf0f261d943eb8bc70f2a1f3415f87c72496065c0cd8bb30fa225946f08acf17a23ee46c287710f8a4a1c7ac8f711f0219f4341925b1d9a42e43e78b351a7e0ecc1008db31f663e847f68e29015e02c476490f317f2311410e821f17e231a46948d2d04b60cf40ae910f2216308c60580cb0fb53fb627a89b51a7e1f148bd91af24b22a843e682bf16262ea47f687c314fa0d5c6fc8a631f7e284c0b88f99038202d477d8d7b250a1ef26fcc7c5250206746fc527b82ba3e62943d2510f7e36143e2917b235e1e4c3b287950ee2496455087d70f8e1f447dc8bc70f9a0afc5898ba92496065c0cd8bb312ca37845678bd11fa21d3c3a687a30f3a1e943d38ebf136a36cc7d98fa1250e40543aa8ecd217249c484486f70402134c93d8a631cd61f3c59a90290a723b446f492611e6229f47cc92831f7d40a64da87c522f646bc92c8aa11fda1f0c53e8fbf142605c47cc81c1016a3bec6bd87bd2052105c8554e6ba02a34fc3e282bf0f7e39ac29c8ed11bd23cc41ab8f9902de05ac0ae8d2d1c8e464c114822b1c561ef2735cd3f0f8a0afc7f687c306b20d5c73587bd1df607047cc816f02d60574696926f8452391a735c7bf08ae40a420c916b21b600bc77d8f35038239ac776527b9a7e1f1415f90850b2a16642d087bd1bd23cc481483571f3205bc0af815d21ae34b4297927b22d61f3a943c7d70f8e1f447dc8bb324a22f1c5e88de10f2a1e9c6d98fb31f423f444da87930eca3afc3a6874f1b0a1f148bd91af0ee2496455087cd057e2c4c5d4924b032e066c4b28acf22363ec433e87c314fa1f3c59a9075250e298c7df8a1302e206040c1910b24de38a405780b123c2312c61b907aa4df1efc29d926f0b2e41ac28c856b1d6a132424690eca50f3ec43e187c50b32067494085431f32363c0b6816f02e205ac6cb83571ca54a1620b856b197a42aa941c17114254a061a1927aa18b3b4c862527f95fe209457e4d4f95de08c457851a19c520fbc8d080ae9aa31f1c1d9913183da42ca6c8c1e3216549e627a85ac9f7f46c44ef91e31ac226346e890351b9227644f78dc5224e3efc6dd8a091c9e296c539905720aa35f457c912d137e27544f58a051d02295c537904520a6374c57b8b0b16362fd4850925f170e2d9c49a91ed123602c46de802b1b8e373c4de89d113ce28046ea8a5314d6417c81d906315ea2c1c93c8b171b222cb46ef8b4f22623edc5c48db9169a37745948b151aa2353c82190651abe40e46e19067129a031c4a55199960244c458a8fb7165246628f6c9df23c635846e889bf13aa27ac5028e8114ae29bc82290531ba62bdc81a8dc913b227bc6e291271f7e36ec5048e4f14b629cc82b90551afa2be489689350122022c044891d1b2236f48f692789af3451c4a6894b093e35e265fc357197d49f64a6849d129547b68f68af49d9b40548065091a02a43c2729d0f51ca6055c696521da43a42447668d1b1a5d49ee191811f232549e65c3925f24ef428489752759236024448e524b8fae492c15f90710f99492e838924aa4e711a48714d778c72421a925c7d70f8e42d41d987d924a21efc6c287c5217e41d43e18fc70fa21f349258d7b0f261e5490f87730b961d943b38d7724e61f3c93a87bd238e1fac7f28f591f02362a92ad08b067a34b40ab810d218549d66b887c30b9635ec3ec8507082e49d47f28e870dae495293ac7c30b9606dc2ca90c11ca6430c70d834302ae40bc6968cbf863a42e2936c5070f8638642e58d7b24da)))) (q (q (q (ReplayFast.packedGroup 6 0x33b475b503599ea1e7c3d48e22a1d71bcc78f86af1d6d3e3e37b885b0df149269248542992b42bc64a90b09ed71efc20b8ed9215e33dc8f34df98b4a21442d4508d8f820124846524ba4a21efc3e3924b01ea03b407c87d70f9a0afc6fc87930f2a3dac7c790bd0fa23b3488d8d871ee21a0c3e78d1d09fe1d948f1920120323ec43de87c3005e08841a883591cde1f646c28ebf0f8a43ac8808ded20d6442c7cc85430382165c81a80b2a1d7065c0b8817d0306442c87590f717ee2fb46e04fb3a0d6150a7c7c7c70fae49449258df91ed61efc07b87950f262ea43e682bf16ce2c4c07c898f01ea03b44b28de1159e2f441d9820b0fb236cc3e88bb31f7236143b887c51542386c341867d0f9e2cd48d88f8f14c613fc3b2876722f626d45e392591f663e848f187bd005e362c1108e6d202a3e0418e83231f621d443a38ebf1f821f0c53e917f1a7e34b460f8a11220237b4835910b1f32150c2cb90ed241201d405981bd1a7247b260fc7cf0f8a1efc19e815d21ee442c7cc8261183e2fc40598d7b00ea48248764bf197e206f469c87daa3c71efc20b8457215d3e3e3e687d10f2a1f6470d867d0f9e36143e282bf23ee13fc7c787bd238e00bc6c582211ab2440418e83231ae242740878d2d02d206d47cc4f8f8f7e105c22b90ae9ed71e4c3ca87cd057e081483a921f0f863b3427f87651f6137e63eb87cd057e49443df87c7249603dc07a80f9159e1f046fc8a630f261e543b28f6b0fa23e3c85e901921e23b340cb902f1f0247048d58d1d23c61ef493b87d920de1f0c2e58e191f6214f427a85910b3634bc8db90dd215e43b43a48ca718f6320c3ee52778fa2402c33e87cf0f261d943ca87cd057e43c47c08d1d24b20c8c18e87c11bc236143d38ebf1fa236cc69f8fb11a5a0cf493b51e38fae1f1c3e092510f7e492c07c80f70f9a0afc6fc8f6b0fa21e4c7c78ecd201619f459a87cf0f2a43c47c08d1d20321d945d48a1301ea37842838fb10f860d443ec8db31b0a478a7c7c7d70f8e1f0492887bf249603e407b87cd057e37e47b58bb30fa21e4c3b2879501ea03b44b28de1159e0ecc10587d91b6636143b88e1b0f8a19f43e78b351f1e2a843e287c10f9a0afc5b38b130a0e115c901900124c20d0c19e87c3238634b48eb8f9a9ed71e4c3b287950f8207fc1029075243e406487887c31c3240bc80a831d0646172c8058fb10fa24724769867d0b361ef43e287cf200249526fcc7c10fae1f3415f87d11bf23dac8e387cf0cfa3b3488d4f6b8f8e1f5c928924b01f203dc07680f50f821f447b58df9217a497c8ba81970f9a0afc7f392811d9a402c7b891c1235641bc6bc9019069e435c3e291c5205a34b4866833d02ba442c79d910f18a230841308d29239642b43ed50d78f86435c2e591c89927337c6758fd2a1af1efc8ce8ed89fcf1f3415f87cf0cfa3b3488d51758f9a0afc7668f710f4e1e52856c079043a02cc5f88e6ea4bf37e43eb87c71ed6492c07b87d124be494407c87cd057e2b3c3ec8fb91d9a42b47b891ab0cfa1d3c3e78b3522e937e63eb87c70f823dac3e887cd249603dc07c92510766082c3ec90ad0cfa37e48e387ce9bf31efc3e682bf0fb242b434187c11b0a1f148e28df90f863f9c3ca8771246e172c22b87931db248cc85790010b2a1d9c3b28e29078e475c70c8fb11d92496c10e90d72412057c88550ad9c361e527f3c7c30f7e1f3c33e84190dee3c7c7f38f5919ce421c3d587ad23ce145c32190ad1c42324c8714df98fb21f3415f8df90f7e1f3c33e84191e3e3f9c843864323793dae3e3924b01ee1f4492880f90f821f5c3e682bf0f7e07fc10290750f863dac75c87c50f263b347f687cf238e3b648f586770d0246742e591c89ed749443e3924b01f21f0407b82050fa21f5c3e682bf1d9a3dac8e38fed0f9d3dae3e387cd057e3b343ec90750f863dc43a092371f621d943c94e1b9eb21e8c37b51b7a36e386a93bc7cd005e1f043e780490f8a45ec8d78aa117663ee48d88ba7166a284c15f8b6716261efc4c7896517a21f0c53e8bc7222640647d9831d06b23e84729850b02d626d488591ed016635ec81ac0751e4243b28f1c7c7217a065c56787cd23622a844ef896523c635844c78dd1206a372492c89d913de371453187c522f6449c8d78a091c9e296c53990611b762ecc7dc925f057e2d9c58987bf126a2f442838457178e26d49308fb3137e1f0c53e8fa113aa470c8f6905713d6246c82a8a051b7a35f47408dc715f2295c6e7912d14de26f482289d120a6279c6e98a0115ee37545298a6b20be40ec8318af524ee0c8c8065203a362284c4ef91e31ac2263c6e890351b9249644ec89ef1b8a298c8bd91270f8246bc5048e4f14b629cc8308dbb136a26fc4ea89eb140a3a0452b8a6f209e41546be8af9225a480c7dc90a1174e497c5c3893517a2115c5e3900124c23ecc7fc87c314fa3e840aa91ed208a3dac48d9053161236f46e98b1b1b8e2bdc5fa8dcf160a26f49224d7f8b9615dc70d512b863a44aa6bcc31d069a3bca7c7c7bd009200bc6c5831d064649528e1c7c5035a470a8ebc7c1063a0c8c8eb908aa2eb1e4c3e087d91b0a47148ba87650f823e3c4c789650f7e478c3e18d791b8e373c4de8a7b14261f646c287c5235e277c6b08dd1206a26fc4ed89ef1412393c6e48d7f17e6) (ReplayFast.packedGroup 6 0x330666091009c8f1e543c9921f0eca49128b1c34522c61f42855c7c50aee37da941c7d7054a0d3c7794f238922126c791502985d23b5a735c5ff0c024662942d06f0fb13efe3e185ff0f89302e34187d0a3331f6483787c29ba31f146e2c5ff0c0236de3e183510fb13e4619d8f909ef300bc83d80baa25f00bc7a14dc1975237048974f1b9e363de46db503d9ef23c6c81e4dcd9e363de46e64dc99b923712746cdc91d19419e7bc90669b7b3de46de4dcb9e36372a6b0cd611ba1451e7bc9146a083370482050399e3640e27dbcba91f6d36e66e08db89f773de478d8fbaa07f3de478d903e9eeb3c6c4de4d579e3626fa6b7cd6f13b544962d585ed220147f677291fc97e7304484f5245a3de386490e87c297eb0bac3c951eba05e3dca7f6c5cb0aee3a628dec2c1224142b63df8f3f247649a2610cf2b0fb2182430087c31c221f12917d22f0fa1435e1a291009fcf387c69587811c7132f63e6863b197945d63df8fd321d9360e3e080491b05497e33e87d09f37153c2a487dca40701141798ed698d735c420e8c6b1dad49de83d80b2a3d31f341f791e897e3461c3ec51ed88ae141c2d74c1f9ae21084860517fa4d21ef27e0c22d0c7a1f32883c7d9220e4334630837b1a593e8608481151a5936fe3be87949adb43b46b5ce210df1424e0d490930f8937266b78dc913be35ac4e3881d139135867bc8d6112ce25946b68dbe9b832d9c6e087cd1aba2da26e0cb670d6e2da26b7cd6f1e3726cc28589b49ef3226c7bc87cd07f222627bcc89b007622626b5c9d91ad536fe8a38dbea36346c47bc87cca4db180431b508d904e42da875cd0f1a5d469620b90a89c9b386472651d595de08b45784e159c323852813d0270f8938569078d96a3a30afc8784c718bfe18da7e6c04d07da3f341fa87cd07da1ef403d83f707da2fde3de91df8442427281acd8f0a85328626d86f2993b32746508e76a26b1f1471b90e49f2f1cbc9168ecc98d70bcc3e751ef9e5647ba65ec3ef2131401e11187cca03f0b84178907a9e4f0bcc7934bef86ae365a928c7c1220243f42828d712139380e33a86dd0df9492e92587c71c061f443eb925101f203dc1058bed0f9a383433f90f1058a1bca5f6c2bf1f8949463eb924b0f8e49441de82bd1f8a43c470687cca4a349443df8bed0f2a1e4c92587c71c061f440cc87d717de1f34789867f1a3a407c39487231a5e401c20b840d08261ef401687671c0a44048af8cbd19761f146358f970fb131ae3e8867f1e261e543b9908924e2386c8398eff058a12a425290d508d602c25f7c7d724a21efc5f687930f2a492c3e38e030fa206641948039057e49040588d7b0eca3f1485c83b3040240bc3ec8d850ee23cdc3de8d8b24e2386c7ac84d30e9e1e943a3874d1d7e38146f691011d823e6465a8cbb0382438c23887c29e6f105c2878d589f2f0ecc7544e03a4a22fb492587c70fae1e547018f9720e203e48f187bd005a03dc3e68329057e43c41d987d90fa2362c70d4f978f7e1e4c3b287671f2e1f143ca87c7217e41d490f81e903d61f643e887731e6e41c43e64e038fae49449258bed1f2e1f1c701907101f247dc3e287930f2a1f341948039057e02cc5f787bd02321d9c3b285990b2a16840dc81531f8a42e4876819d103a0ecc81787c321ba1f6423991a697df03e48f14e038fae49449258bed1f2e1f1c85f90751c0641c43e64e038f8e42fc3df8039057e490470180b11af601e43de841721b63a5415f803906521f140f481e50222054c27f881d17de42e42b58c6b188a207c6d28f2121960d940d2913502713e5e3e38d850fb20ecc85a8e43217a03e47cb87cd206a3e3a6a4cced1d053e5e3e38d850fb20ecc15f8fc497db492c92887bf0f8e1f5c3e0819917da3e5c07c80f70f261e543b38d490f9a3e3c67a91df0fb20ecc75c87c51d6e2fdc78f51df8f8e03dc3ca80f91f1e1e8c3e8867f1eb147e619291f89a931e4c3b287950f8206641948039057e3f1485c83b30fb21f446c287710f8a35240a98c6b23be1ef46c58ff4a3bf1f043df8457215e35c420c90c123be31c26a4c7c10f7e042408981150f7a115c8578d7108321f3c7e38d2d1a923e7469787c30af2172c74c4fc78f820cf40ae8ff89f2f1f1c3e08199217e42d47cb83b30fa21f647e387930f2a41d43b38765243e1dcc3e18f370f9a19fc77f844923a23d6279bc2bf203a3cda5f6d24b0f8e1f040cc92510fae2fb407c80f701da03d43ca8e15217a0ecc3e887d91b0a47547c7867f0f463d628eac7d10f9a00e415f91d50f9e19f47facff50ded38563e380f70f2a03e41028e150f9a3e3c67a91a50fb207a43e290eb17ef19fc3e851a58f2a33d43e390750f263f1c36b879f0ece16642ca85a11a5646947d34e1586520afc8064ff58f463d625f6c7c102221f1c0cc87bf217e42d47cb83b30fa21f646c28fc720ea1f143c987950ee6487c5f6867f249e1d9c2cc87650b423bfc7fa87bd005a380c03982c5037202e437e879f1c293fd63e8867f1fea3bfc3e38fc70f8204440cc8bf7078642343ff90c303a649b40dc508da18242346b88f1a97db1e4c3e68329057e16543b290b9205e46da5fbc7cf0832484a74fc11724523a7a925d0712495388e1d987d8a06b1e5467a87930ece1d9483a921f0f8638642e590350fb207a479587c51c46)) (q (ReplayFast.packedGroup 6 0x45ac95792a124763b5c16f82ef241e1f641d988370f8e368c26d8c21187632e481890b91ed2488405187c5180a17fc77c520f8f7e4abc9618ed70f2a0bbc16f923b1b0a45b43e28f690186350c695920f187640c465cd0151c1a406c3e6520f8ee24abc26d920f0f863d9c86a8cb92519483e3e387c50ee23ed43e8819d20ee06e47cc90bf02d637b492d922e99731f4465c8ebf1a5e344c7b852a180da1efa8b6c7730f2945ae3df87cf255e0bcc03692c31dad30ce3df80bf018a48846948c331dad44a63e8912922d645b42cf8599254214ec3df92af0fae01b4714847f015e209c90787cca5431f44894916b0fae0ca490787cca25344a43e687d122d61f4433f900aa41f1f4433f9020a2d73e5c3eb51298fae0afc8784f698f7e3da491082ef00ce490a8b6c7d70fa23e5c3eb916d21e20afc3e687d10cfe402a8b6d2af22da1f5c26a8ea90fb21f4480a87c71d5e078c3e1859f1c1a3dc43e68741057e3f143b28fb0a2db45b426a87c69be33e5c7d84c7fa55e18bc981d1ef216545b63eb859f0b2a16643b2916d09aa3abc98191ef0fa23e5c2a18f71248a41ac90f90e4a2db167c2ca8d59094a13542688eaf23de39dc7da879124953fa63e2877d1fd142262cc859f0b421d9484487d70fa219f47cb911a98634b743ec530798964bd49838c31015d3ca63eb82a52295422695787d72112135479487bf072a01b48b68c2118fe37c43e04c7f8f7e01b43eb8c7f0fb218247a687c3037244a4085811f023a1ef491285450a7645ac689920f197246546978357254131fe3eb88370fa219f4805901521720afc39787cc9be31e547da8df118fe4c343ec4c7f8c02182463f87c29be33ed481b91010f7a17943e2930d0fb23d340dc8f99024a043c6f8530d8fae20dc6c39071202a4c2e3e682bf217145b626a84db09ba13346d183b30fa21f6433e8f5922c21d343a7916c98ff1f14720819d02ea3e628b6c7bf00da4abc83887cd057e42143de922522d942263e383b9077a0ecc3e887d90f2a19f47da924b109e42247ac4f29a55e136c26684d509ba3ca27b2c6450f793ca63df806d1dae35c43eb8f291b464b843e892c30f8a19f4775900b210e1ef480a864520624b1c8cb4f298f7e01b476b87d70fa201b433e8f291dd640ac7b287bd0f9a490415f80af244a406c2a2916b198a32e463f8f2f24b54c2671492a326122fe4057529781024a5a984ce29254602bc6228ffaa60f4bd461d5305869e4062981c7c701f24ab2980ce211c7145461be838722a14bfe05780b9010a397297ecfb10f85314e62990a4a5f70ad403c82ed231d4be68da91ad1a5531ae20b8c6aa2630ebc89852f7895a3b5a8b1d163201539861a287ce987702e461d92b29e4b3c9473052f5805a38a429d4d6f9ade27c26abcd6f13dd35866b08d56a5e71b5436c87dca5e306c40ce85a4a55f03c43df84d701f21f1a92ac04924a93ca679487c0a537117494d4fe79fce1f628e9d1d30f7d48768f7921c9ca7394c3e05237a46e1f42971d2e30fa14b861dc92e09a1b34349574c6b98d61efa74fc1111d3d47d608891f4a32b18248ca515fa2be1f028b0d1610fa132ce65987d8a5ab4b543df52cfa59e1efa905c06d24153aa675487c69c8b0ecc7225203a4061efa8d0c3f5234147de03691f6a5df0acc8c7501b8072406a912c3ed24493cde79b87c09af335e43eb4bed97da1f5a78bc5b31e2d40de81b87c09c57142471552c780f24b1a91dd23b0f7d45562859154a29f142c8a74db19b621ef2976c383072d4bae7d18f98a5d31d047d852e78f8a07a41bf8f98a5cb0d5c69652e38cfa339a970c3b31b0a1f6296fc2bd0fad41b63eb82bd20d94b761a89018a5b71f5c1de92b69aff35fc3e14cb383e632ca96cc329057243c296bd2d70f8d38ae31c8e2a9c7b1b4c71e52d78baa379296ac45725a7106485752d182261ef27d5cd4f1f561f3a967c4cf089e42ba966c7bf09a242ba965cf130f461bfa964c2b90f99490e92187be987702bc61d80b8a58f0adc8514e2599e23894870520b9af601ac90585a299670d446fa52af9a5e4abc65990e0a58b1f0c7b390dca1a3434442c909aa58735c40268d58a1ff35c402190fea583345c84d4d73817e35ca657ccaf196a440295fcf6721c14af66ac881f0ad54aee65b8d2ea5731f143ba90e49b1b36343e651bd8fae46f487852b78fae0af487852b58fa219fc80552b397fa34a2688cd111a1234ba958c9e713d2277c7879038a55f34346578d2e99e3437c67890e0a55b066485a52ab8f7e135485752a9a0f6398405852a78f7e3b5c78082f11e7d4a963e686831cda19f47ea52a39c5202c2950cd4b1a5930e68788c39216d4a7e1fa8ff19fe2492294ed02f0386437294dc44909aa461a7bac2af05c63e1e1178f869b9f373c7ba529981de03e485851e99c5202ba84cd09923d23ede11887bc9b7327e42a989f6a0832d3c8208db91f6d46c62288d2aa527143c22b929310aa168a6a7cd4f23621ef294bc0691a513ede5c48fb6a52b1f643ba91f2a02300b480852938a1e115c2d2529189aa1bca8bdca49149645ec2c187c4a51f154c0b487c4a51b1f0c870885721b94a2e1ab90b6a513491c7198f54986f1dcc3ec51e18a3a147c7978e189d9f3b3c6954e2b8e5a1d94863519385723f127f8c53b22021cb43938d251fe1) (ReplayFast.packedGroup 6 0x4b7e3e8867b20153ede3208fb6a63b4c743df4f079ea61f32658cd59196243f2911c7630f2545be5a58c0b169130fe02687c0a6274c4c61f86eb01ee1f5c1de82bd0baa172c3e19019205e42cc7a5d1ef20ee38e2989cc3f262603dc7a587650fae4b6c1de82bd26761f643e8867f0f9a0ca47b88ebf22de48ac9118fd11c6b150c65b85ac9e5342d4794821a9e974b6c7a58c3f2626405471a87cd203603dc78392df0b453c1e3e887d91fa23dc2794d1ef0c6d38d633f87d09e973d2c71a8f289e973d2c78387cc9e974c4c07b8f4b0de20aec01c93410f8236547be87bd1b161f429a0c19901ee4d0410d91ef0c6d3d2e1dd87929c6b0ca43eb4f7d9af6114c7be5349a05e3bca96fcd7b0a764b7c23e80ae9e0f19fc3e8506d86523ca261fc7d1076a30fc33f8bed0f9930fe3e883b50fae0af461f92dd0f8530fe1da87d7057a406407b83b50fae0af4341867d0f9e30fc33f87cd1af241b4989834f25b64054191901b1e0e14ec2a1934924461d949308f810b5a352c68e906b1a5a1e5471a91009e0f142c28384ff0f7a1f04110804917ee35a47835349a03614ec91185a2a0db0ed42e5906d0f854c4e98987d69cbb19e43e65313a62639749a480f7057a1f4433f867d0f9a1f3c7a58f751d521f147b982f905d20b9c3df87951b0a47ac7da8edd0f863a543de932b044200bc2e992509ee703dc9898e5d1eea0af43e886831ee60c02928c0bb24a2119c2f685e51f4d3dce07b90b307423dca7bac7d11e9619f43e78f750f7a385c7a58f751d2a1ef270bc7c101ee1efc1748e1709fe35627bac7d11e9603dc72e9313057a1a0c33e87cf187e19fc3e6867726921bc49958221005e3dd473680bb1b163de4621901506521f0c9a685cf18e218143e2934b248530fe16b82f506014d2e3e085db0c6e181c27f8d590a760f9c75a4f4b8fa219f43e7867f0f9a4c4c72e934901ee471c96d9015065248947a5906d0f853d2e283923ea627397437593131e9638e48178f729b5f0ca46d74f4b8fb21dd43e28f051e964d2a635c3391a593d2e3eb8f4b1cba0af49a480f71a661f3c17383970fa241c41a28339067e1f343e084ff1ab248046358ed70f7a00bc6c58c3f063a043c696534b8f8a3d2c72e87d726261bc43c98f05057a03dc99d934b21664ce4925924f1972053c8784cb98f86174c7238542a697166431b4f4b9cba4c4c7a587c501ee42d410d81e30f861bc49a54f4b9cba1bac98987d90eea47ac71c53139cba03dc8f7821b0fb247bc72e80f7216618b49a493130fae1bac7a5850b057a1e6c99d91eb0eca3d8c87881431972150c8fe80ae9e971e943e88f971ee14c4e07b93491cba1f648f7931321653ca69a387d09cbb0ef43eb5349a6920ef43eb534980ca01e49a48d291cba3ca43e14e5d8de201b43df91f71af642bc03987bd08321f3c3e88677080e32443e080652692397403c8d291e964a0c61e82e71d9a3f8c3eb834f20313f8e3ec86f123ee1f0407b80730f7a1e547da87711fc54a0e2e7934d0c0e18247c187d9239240549414f4b81ee4d040cc821b23de4d362e78636987b01e403293491cba03dc34183011a5230f480c534980da1efc03987bd00ca01e46bd86f101ee30b49a4934d0f8647dc3e090af1ae210643e787d105ae19fc3418f4b0f9a4d3c15d8c4f06013d2e3e7867f0d061f3415d83011e9631343ec90a5068a36129a7c7bf0f8a078c0ce8eed1e423b629a6d34d05b24d2437880f723ee1f043e8867f0d0619f43e687cf05760d141808c4f072d4d363e886f123ee1f049a4806500f21bac07b867f0d0619f43e687cf05760b5c1808f4b189e1f643ca8771269a1f6403987bd01ee4d3c98d924b07da174c91c534f8fb218248f590eea69b1dc48fb87c100e61ef43aa87a51fc64d2e2e786369fc74c6c92592371fc54d261de87d69cc3106473087c0a68f19fc3e65345a05e405485b4c6f98de31b29a1c2b505de463a9a0c7c70332390a99fd1f91cf94cf684486369c2f35c420b8e171dad37765808ddd16322c9a99dd01521e14ce66c887c69d2f1adc74b50c583da4312911cd7b08fa488a8bec0af22fa02c27dcc7d7057e3ee299bd31d0f7d4cd680d80aea29b45345fb53338cfa1bca998c7c303c642fa997cd211a3a4392865c7c52412432a5fecbfd1dd94cb66929104a6570aec84252b38f86365c79c8e570a8543a66d087ed21d130fe6b88c6b08421ef47ea909c98a3314461f92b2a65307d479587c30c461f62993c02d015d4c960778de6a647115c01687bca6434ad43e651bb9ae2013402487bf23764aaa868d0d10f994c7e3e08501206d45fe016803922fd4c7621090aea2ff45fc3e651b9899e18da7dcc7d706523bca6d9c7d91b663ee48dc5133a26607ea7dec40f1f794c6e95687c6a63306940dc5135a26a1f6298bc46308c23ad289ad1350e8e3dda98ac3b91d613a6e3e084211d353efe0d2819f1f7d4c4e7a681b8a62306646f2530f86a23e9a986cdfb218544a670482eb215d31d68868c751dd9422684484d5225146566fd8c559f3231548864c658c121f0c3eb8357217231948ca4c059f3a34b293fcb1324fe2c42894d08922521f5c3e383b909a2492c7da879498433ed43ca520fa0164a866878f58a2d70d6415490b8a11316642cf85a1211244a43b287670b2a1f3c3df92c30fae))) (q (q (ReplayFast.packedGroup 6 0x113c6bd936905e603bc76b535f8a76151465b925aa6d34d8422987bd1cb21f3c022844f08aa11146bd9369077a0ecc3ec916d1a561aac9af80ef1dad4d7e1779187255e4d7a9b4d36101de4da285dcd43217630dc69553698fa24da422987bd1cb21f3c022884b089e11542228d7b26de4d043e68ed70f7a088427f804505de1e543c9935f0eca1f6491d90bb24423cfc60187c5213e47f47bcc035246542ee6a1834f055234ac85d8779202a3ec29b7c4530f7a39643e78045089e35ec76b93691cb21f3c425844f1af636bc9b790b2a6bf1e547678f00a6df0bbc26d923b18e21f1461c8f3ea6d34d8472c87cf08aa11143e1936926de0ecc3ec8e1f22da34ac6a186ab26be3de495786f8a6e30acc8514f7988a61ef472c87cf008a113c6bd8ed6a6df4dbc9b087c308a61ef472c87cf008a113c22a84451af61f449a087cd231a03bc8b68d2b1a864d7c76b518d8f861f641a8908ca6df4da43e1936108a61ef472c87cf008a113c22a84451af64dbc1d987d922da34ac6a186ab26be3b5c957918ca6bf0b7c17787951b0a3ed49af536fa6d211542228daf26de4abc7bc916d1a561aac8c34f199fae1f327bcc7c31ef21f629b7d0b326d24d8422987bd1cb21f3c022884b089e11542228d7b26de08441d98f18a6df136c3e187bd0fa218dc9b6936f1b8a42da78cc7d91dae48ec1778ecf0f294dbe9b684db0f8a4dbc78c93711c3e45b46958d430d563cfc37a8c0b0cfe1f34019936aa6e31f641a890b6a6df0b7c17787951f6a30e49af536da0da3c6a9b5c7cd045e0acc7645369a6c2114c3de8e590f9e01142278d7b01e60ba476b5365a6ca1f1a658ccb10fa14d9e26d926ca6cb136c7584e319c621f1a9b1ce7b0f8d4d863e3884b09b6379272cce590fa14d7e3e29027035e34a29aec6b91de5449e8858c171dd936d63de8d351b6a003400787da9a9b37ec0c8519f9a8e34b265ac7730f29374e6e993529c63136c6f24f798fae0d4485b4dd59baa4d6a831cdd320c64d4c7d75359a0c64d6268dcdfb25d53ebe9ac916e9d4341dc0f48ea0a6974d2c4a54cb9a076416454f9043235e357c8324ddd86a242da874d0e90f79373e3e187731b9d3c6e80a900aa327464c3eb4e59889e35ec72c8f1b01e637741758cb91dae35c47784ddd9e3637747d787d903d21f140f687c30aee39648f780f31096113c22a84451af636fc6958e251ece350c7418d1b1ef23b5c7188d711de13de63e2844f1af60b945fa91fd0b361d946978f79196a3c046b991049f5f3ebc6c287c49f5f3c6c72c80f31bba113c6bd81e31f5e3b5c7188d711de13ebe3e191ef109611542228bf51f5e164c7ca8dcf9a563d9c6e74f1b9bba1f1c796884b1b453a8e0f687c319ee3a8a795d02f1de938be0f687c31a563d9c6a44e599cb235c47178ef099e71bf46798f569de33bc43e04e598cfa3774425844f08aa11146bd8e590fb23cac78d81e903da1f143e18577233e4abc23c84751e023e9c37e8ced1a561284751ccf51d45467e33e8455088a07b43e192390dee3c7c8cf8ea29e371f1c26d91029b9f1db47d351d5a3aa373a8bdd17b23aa3c6a81ed1d5207937368ea8dcc9b8747546e14fab9f5635327ddd1d51f7536ee7d58dbaa07f47548bd903ea0cb45ec8324e8d9d1a45ec8935123a2f63a34891535ba2f6294a9accfab15e935866b089d69adf35bc5055357a2f6295a9aad17b14b54d4e7d58af6a6a33eac57c4d279ac22752658cbb31b65396633e8c4e989b0acc6264e178552385a9a7cfb50f2942368469018a69725348bc934a9fc70c8c1148341024639f2767cd850ee63b3c3e24c4d844e39c2950d2a1223137766ee867d08a61ef42278d7b189a3f8c9a780f305d632e49018ed70f8235c47758f571cb232c42888d271b0e43ac79e534f9bba31347f184db0cfa212c22a8445269e328491c86b50d7211ec3e6879b0b364cec7e2853a9fc7136c33e84530f7a113c22a84451af61e543c9859b0fae3bac91c83bd01e63b5c17d933b1fc548e637b8f1f19ea34aa626cc4d1bb942966e28dfb0f89313626d92d69bbb37743e38c4d077a1f5a626c67d08aa111462787d907661f5a627ce1f24ce11e437e534f87721f5a7f1c67d223537763e380ef2165370635a86b91f8a1f32820c2f31e3136063ec86150eda38e27fdc0651ff5377e28984fb1a5d45be8b78b0b160e2c745958ddf1b0241046e08b4d24fe377261ec3511b2d4a0e63492569edb135431b4d578f8a069c6e4c7c5017a3bb27b4cd71083a3da43e75257a4ae1f326a7cf7119623afa746cd6f1d1a353c3e28dc91b72284a6a7cd6f1d1a37248d78a109adf35846b789d51a9e1f0c6ab8f0f13bd353e6b08d6f1f0a27527d5cfab0f9a353c7b687ce9d1b28247464e6387663dc43d287d89ac335848eac98f255e26327b6cf6d23aa1ef28d4d1a90f79378e95791869f271f34110831d1f26378c731827f004e1f6a87fc44f0b453de622987bd1c5e3de487f51fd8ef61e5295fc7c323de391c7ca92be9f1b13d47c64cb981e60bac718524f81e60ba4718524396fa38f45bf534b89421f127bcc54b0f81385e1a790baa4a33a046ec8a11235e2802995c5b50b6238e27b9cd1d0f293dd668e8d2e9e5f3cbc7ab4f958efa1dcc7ca4f7d868637ea9a0c72f09fe382a931c7650a2a498a7f0c07f1fc1) (ReplayFast.packedGroup 6 0x3ac29c4cc2d21d5396e3e385c91cb54a6e1aa90b8a6f31f4433f9378a1d73cb46949151204d4e1e3ec87d7075a1e4c9c38599211237929c3c7c10f8e4e0c78887d90fae0eb43e087c7106e4e0c3b293870a1e175495fc7d12202368c2d68f5f19761f1495f936d21720afc3e68f130cfe34848759020a57f16b43e890710f9a0afc78b87c324c234943ca4f179e2e42e480a8f811a4240d29c3c7c70f7a17549b28de700d641c43e682bf005e02ba7afcf5f22014d3e26a84170971432686487cca7074d849c14e018fa2140c70084f30e4a48ba9c9c67d24714e0e9c187d727260ee42ea8c02a7074e4c3eb83b927064d3c92553838fae4e4c1de80ef27064e1c2558d7b08ae4afc94d93890f794e1e3eb93930fa20ee40779383270e35ec8bc87c323aa1f0495880af26ee00e483887cca6ef35ec07787d70fa24ac49bb80aea5630afc927918d0f994dde3e8922b0e5e1f346e39376a3ab45e43e187d727261f441dc80ef270635ec83887cd24820afc0578e29005e1ef428092331b8f1dc43ca5179a7064e1c8bc914712ce371c8ea8d610fae4e4c3e883b901de24d46bd927520ce41c46e187cd1b964ac492082bf13da281c92889df015e35bc6ed9357005e4d5453a87bd224643f48d790bb14021f3c599867d25c649ac68084f71b62423c92c903f1f7614646eb935b14e229b428b87d727261f449c183bd0cfa3d643a7907116260ecc1dc8bd1178e37845d98db314fa415c826904520be41248258fab1aaa4d4489687d10cfa42845c387951b0a1e4c70d8aa10b421374266903b14c645dc6a9904326a6416c7d750fd8fa235ec3eb90710f9a0afc057802f0f7a38a492087c10a0214ec2a2879321fa3424835938aa04b409476b8f01254e0bc461d90311c524e3a9c9d393255e4b5a7f8c5d526494e4e3e385d527064e4c3e186091b454e063e385d51b454e4e3e385d527064e4c3048da2a72735ec3eb93932702010c3de85071ae21f1c7f89383270e42ec2ea938d0fa24d8c6d18e111cb2378c04793951dda409c92780d70f9e19f47388645210d4e567da838f0f314e066bd8ff1271a3b5c1ca8792984f309c9c053938fae3fc43e385d5271a4e0c9c38d7b0f8213fc6d18e110c1239646f1808f1f4a35c49538792a71b4e3495785971bc94e369c68ff189564b5a9c6d38d0fa14c7e7d28d711dae48843e7931f1cba1ef405790111c5200bc7f887cca72302140d78de2a71f40540a8853aa71b35ec9c193870b2e368c9c687950f4a4e2e8388f591f021f3433e90310f9e4e2c91d50bb809a42ea92bd0711e7a495c3e7538d8b361f1c2cb87d727064e1c6bd8395204a1f4476b90a71ae24b0c775924f1b461f3c3de86090cfa1f0c84392190c8a39c29c5d3431e7d4e2674b87cd005e02ba72ece97057e397437e53878f8a4e0c3ba879527061f5c1dc87c70baa4d8a884d2e30f9d4dde395925b1c32392a92bc7cd248213fc15f934305be495c79f92190f863ec491990151c524ddc05b52578f9a490427f82bf26860b7c90c87c31f6248cc80a87251c5240cc05b92572212310c6009220a70b37ec69683891f3147868f08f60a7074e0c3e851df805e477a9c1c7d927061f1c1d987d6a7071f5c3ec88370baa4c2c6bd9325270602bc15f90710f994e0e80d90710f993ffe7ff8e26a6174054397930aa7030ab490c537f8d56461a650c67d19414df635a8f52a6f70e1c69453798e46389a84dcdc723a9432633f90811a2e432441e909aa1fb43f41e791009e2b087478a53779886495a9baca011baa29aa93dc38524f53de63e6909b1ef243229b9c7c1063e0c947d0930ca6d71ea47c7536f9af6142c42191a89ef320f47db909c98071e547da924aa1773b5c17782df1e02493c90c513d8c4a36ac89e862aa31b19fc8158f00989f1f64767ce1f2155378e05a836b1df1481e0b28d2ca42b387c7c74e2f9a7a461a8a4c359229142ae3ec8f5521de1dcc820c76d1a554afe224845d1ae7387c7c74e599e9a3e8c2d5524f855a0adc79f5327a64e00b415b8c3aa4fb49f483350399b8640e29b0c7d726c2493c229844f1cb21f3c6bd87bd01de480a9b0d24f01de114c2278e5926c21f646bd87cf0f7a011476b8d73247540a60198d8aa6c3493c9b081ed0f8607a46bd844f1cb21f3c22987bd008a40a48f7884b08aa111495f920320824abc8558d2b1c5e1aac37c52bf88aa212c9b0924f03d21f140f687c30aee4afa6b9ce590f9e0bbc9b0924f23de11542228d730f8a1dd490a85931cee37dc9034d739cb21f3c177844508aa3cfc6a1916d1a554afe95f8794a40f481c6b9524fa6c21f1c796884b1b4530de9a087cca6d308bc73852eba5d61f12814c0f320514d869b09369186e39643e787c11af6113c0778f26986f4d849b487c1186e111472c87cf249e11541d987d908a61ef4022844f1af645b469586ab20e21f341108de30f2a3b3c17793709bc7378c7804c37a6c203bc9b093690f82212c22987bd1cb21f3c92787d1186e35ec22780451dae0bbc16f923b189e1f341108455088a1e543c98ecf0b361d948c690bb1e7e34a43e28c0323fa3de484f4c4f8d6a03bc85984db1ea530de72c87cf0f82493c22987bd0fa2011422a84451af6044c8a687cd0cfe30dc1d98c4f0fb130de3e0819901de086a9b4d36108a61ef472c87cf008a)) (q (ReplayFast.packedGroup 6 0x403480c917d063a0c8c6b19194a2af1d9415f911325ba455c7c0503f8fae4ad481f8f2e9f7700bc6c5503f857e3b32797c7d7256a175415f901b015d47862838fb1211e478479793431e7d423e28f83e50a893cbe91d8f011ae23cba807d0152019434615f832921e138ae3ec92951d7e160427e85ac9877175428383ef26ed4ad695a87cc997b1f34397804d00861f3c65e87bca56b1cbc95a4bf58f9a1cbc33f87610baa2fd43c9879b1b620b8417882f31a3a463461d87cf1c5238ac868900f1a2e34ba6d8c67f2521464691d91910cfe4a42983cf01260e3b5a935cfa30f8943f63c990fd0f3542ee0f987d8a1fb37fc1cb51238aee16a2928ce5b0fb139362e98e4d22d147963e7841d23c93b8e2ed8ee2a6ef1cbc29d51d5a1e2318480c529fa53e1f3265ec67b19794b6696c87d6a5931cbc9648feea4631f141ab83591bf648c26f0c1a70f8932c66588de0a3230ba402680e2a33f467c8c85305855a4c129c7c2bf2109301e60390e8a13342643e75227a02a43ac18e9226a1d734b419c92349e173c2c3e8531f9f9e1f327bfc2ff26654bb619c92eca26344c43e34f17a3be1f3a81bc77b0f3540967c18542991f1f4433e900a980743bc3748f58a1931f3439190c89aaf423485b8e0d0f9947ee75f87711edd328615c8ca09ee73dcc8fd50d3a50234b270bce170fad3cbe3e7867d1e5d47863e7867d23c13fbe80a90f097df4abc26a92b1015d45a692d91689ac707a4994921f1ac61f628fdce1923f53c16310861f20054486817908c9ccb39943e64d5d9aba44829abd1fd1a5d4d5698986fea3bf477c3de4ddba02a42da6cbc1371b2d35be6b78dda9c9f35bc7274d619ac227b26e5cd6113d5349e69389ea9b87370c6e54ddb9bb64d52727ce4f26a937666ec93569d033a049ab518da31a1efa6a7cd4f0fa14cfe7a987d0a70b4e143e25255a4aa1f026eec3b31bb9316662c933e9f4b3e943e34e5d857a39728b5d16b0fad3da620b8f689e9707b47a5533d8b324cf2788d1310f8d4bbe17792eea11b42343eb534380de4d0a793cf270f7d3e962ff8da2a71329ac4f3938898571aac3588d2aa5d31cac286853aa6b71f4439792de9baf375c9ad539189aa37926add01526da14ea7d6ce1f1f5947863e791e123914d463b987949c271f6422f8f671c3e384a6becd7d26a14a6e3eb831f2535495e19490b8a7034e043eb83b90f261f0427f93810fae1f4492b83b30fb21d946ad87c3272240549748f809ab74e043eb83b30fb20ee46ad87c5185617649c181e31f4a34147888f050f293e969c087d707661f643e88d5b1856176491787251f49407e2e68fdc9a231ad42688f52a4af4e043eb83b924ae1e4a95fc7a3109e1bf292bc7d70f82495c9b684ff27234e043eb83b907661f648b68c2b0ece3d9c2e687650fa24e446828d030e8e1dac95f922f1a223cf43ca901f0f9a344c3e78fb517de3fbc6958e1f0d56434a5f7c7c50fae165494681e322d62fbc6ab9220a7234e043eb83b907661f648b68c2b0ece3d9c3b293810fae0ecc3ec83b9272215e460153918f824e043eb91011c6e30ac2e683b30fb20ee47d28795251a1dc46578d2ea06317448184c03980634ba92bd3810fae495c1dc879297df1f140ce87d722d64bbc8134f398f863ce45f78d2ca4af4e043eb87d107661f6492b8d051a0633f492d922ea4af495c3e187c10eca4e4427f8fa58fae4e043e281e307724e0c7888f050f294bbe03f92eea7231d943e084ff22bd407e6c287d8a4af1764615522d806a362a63acc751a5940c63048636a40b40e46af50338f8244048af9032a4bb023c92e4c2b98564e043eb83b90f2530ae61587c1240a13fc8808795270230ac7da924b0412349407787c100da42242cc8765267a1f5c2f28e63077a0ecc83887c5202a1f643e887cd206248b47a687a524ae1f3c9779026a40b30ac3b2920498071dc43ca5205a7021f5c1d987d9270648142ea8c02a40b1f0427f91010fa216b465d922f24b61dc43ca4c2ba7020ee43eb4c29985230ac0379204a70f3d9c3ca8cf50df14e068bc93809e231f143e08f31220240ce8198f98a7034e043eb8f11270e1f043e8850309e6140475f92bf0f7a3dc43e68533057e379c8424de38fa219fc394900aa46b361c3e74d5ba2021f443e08d5b0aa248d27f8d25b1ee14e066ac93811fe21f1a9c0d3871cb61f0c6b887d71e2201b43e3938125ae3cb43008f4d095a3b5c6f187c5203e4e42788c7c71fe23c429c4ca011ba948b63e887951ebf19f470d52bf8fa23afc7894f11a70e1f5c7889383257d3c4678887d7270e1f043e88f5f09f2143c28887bd22c2404433f922c9ebf3c443eb93871cb61f0c9c187c70baa4e048388f5f0b5a1f343e28fa3248200e4030806f27124aa2788c7d7270e1f043e38e5b0f864e0c7888fa509fe17549c08d7122023d7c2d68de5190a1f147d18cbb095a323c8128765272201ac030806f0f7a40dc3e791d3055a0d6478b53919e5a1f047d28d710baa13fc3e193911bc63dfc76b52bf8f821f1c788876509fe44042ea85ad197637943e8922f22c24afc75f925b0dd240bc41b87711ec53dfe0478f7f0f2a1ea498f50258f8a17549c184ff0b5a3e8c306860f0fa240948388ce700d6018403787cd0cee1ef487587dd185a45241f2938f255145e63e384db0bae) (ReplayFast.packedGroup 6 0x379c6d18e5b09aa3cb43ec8c21075a1e543c987650ece42242d6926125d615e40bb8ed705de1f3c6c38f3d1a1e3dd28bcd2fd22f239ec1d983b9219d39ee8bc85d525fa4e0c6f28e7b1b461f641d687950f26178484485aca2f3175485592fd27064e043e28f311c2245e410883b307720ef43ec879518423e6495e817902ee2fbc76b84d51eda105c9b58e1b1e321ef25f7c7c525fa175470893831e6245e49b280bd07721e541d987d9077a2fbc31b8f5f0c121f3c92e922097df175497e938322f21f1479890ab04224e041dc8e1118423e640ba81b90b5a1e541d987d90ee24d9406080bd09b62fbc6138e29244245fc9af51798baa1f1470892fd27063cc4855938122f237946f384d5195e4d9461080af0182470c7cc8e29243205d40bc815d02ee356c76b8c35217239f4972536598423bb2855d0ab25fa4d941d983b91b0a1f629b2d0ab00da4bf49c193650c021f641d685d50b5a17843ca53658baa368a855d0ab26ca1f0a8f2c821221530861c78c20a15701b4037880d25fa4e0c2e4920b0b5a1d943b385790af649841d990ab0fb13b3e75f8ecea4c31f1497e9381270617242d6857b0afa396c6d18caf0fb23cb441b83ad0f2a3ed48138d431a561de4930936d21714d963e2806d25fa4e0c9b287d903e60eb41d991e5234a03543ca8fb51dda175479851e58b92368c2d985aca6cb4d9497e820923ca46943048c02a3cb4bf41dc82090f8a4e0c06a87951f6a3bb42ea8f3098074bf41d9806d2706172490585ad0c6e1d942dc85791d7e300a9b2c7c525fa4e0c72d93651e5a46941ca80d50f2a3ed477685d51e6146963e2880d25fa4e0c9c091a50baa3cc29b2c5d51b4546968d2925da4ba1f0a8d2c06b0f7a01bc3e28ed51e7e315495e817723494bf62ea932525fa4d9490591e51e5e02bc7148fef1f514d968f284ff1e5e4bf49b0934126ca136c2d185af0f9a3ca484992011c0a48d476b923d0f2612e487e84171fde06e462f87bd1f52043c8059227245948d674587bd1fde3b8a702ce051fde48d28f2cf2f25fa4794808920b0f7a490428787cd24d24b0c7028ed7247a40749a74e0585e61e4a8f2cf2f25fa4db48f2850f0f7a1e6c70287cd20524a847ac4e058cfe3c4c950d2a11a3a38128f2d36509b618dc796821b26da4d8497e85a30b5e480484991e524163b5c8fa81b8a3cb136c3c991bd1dd138ce65d8e329e5f4bf479784ff057a35748f282bf24161f3461d8db10e5e1ef47759306a3cb3cbc9a082bf0f993cbe97e8f2f23ca0af415f8e9724161f346d884ff0f9a312c3de926324d243248af8f270f254796797936d09b618dc6e290b69e5f4bf43e28f2f1aba479415e82b7057e0ab4905924f0f9a19fc6d891971e0248ec8568d710f9e45fc3c98d59210e02e4170850b0c7a34a45ff8e8ea3cb136c15e82bf26fa1f3289dd13b0c554bf699292fd0eca4794993932109fe35548068ecd1cd6356c2a1933d202638a43e680af1af601ac0378f810f7a34648ca915e9aab4794993932109fe1d9487890151f0235548ff5327a3ca4bf499384ff057a357463882bf1f2e1f3461d8db10f7a3bac035930698e3136c9a0936718e21f343ec87c3104e3772993c4ff25fa47949b690b7205e37149938637057e1f3426d933d1eda30e46ae87652152312c3de926921924b0c71b85ad220a35ec6198f00a64f1d9c2bb85810f86377494a4c4b9dd601ac7808ed718964c9a854d2fd23ca4db485b8dc5056e0afc3e6933d1eda40bc61c87670eca3cfc854918d22ba35ec03581e90f7a38ac76551e5a5fa368c6e29019057e41c43e652fda64a4bf48f28ca3264213fc690900d1d9a356c71490131a6202bc3e68d7b00d601bc8ca87bc9a434bf4651932123ca1d948788d5589b618dc9b084ff202a3e046ad85431b0e1f3c7e685ad1c6a16c475f92850f85328e97e87651bca368c65193651aaa135426e84ff1a4230b488990151ab6150c7c090211b0e331463e8d1920d619dc3e7856b0fba10243de806b2406309c7b987c29a434bf49b28d5509fe37948448da30f8a34843e691e10f7a403c3e1911322ae40546ad8e351af64892807c4ff19463cb484486090c0a1f648078d7b1daa16b4060838b1ddd403e26e84d50eca403a8f0c7cd00d600bc057500fa01e4782690c4ff20264dda97ed1e5264a3cbe3e282bd056e0afc74b82ad249e3cbc3e64caf857e1f3435b82bd056e0ab49278f2f9b62463433f806100d640ac8e98f2ea3cb13fc8f253219f8a4cec99051e58f8a479485491010eca403499d8d550a8641ac7c050a99ab235c407782bd057e3a5c156924f0f9a36c48548f011daa01ac16f8f2fa4d21ef28f2cd591ae244046f38de51b46422425691e51aaa3cbc6578543202a444a797c7651e5e1f3479687c525fa455c6928d210aaa1f0c30487d9214235ec03785ad1f4616c488685431e7e405470b50a19dae1e541798f3d0f9d3cbe924872f1e5d35569b690f0a5fb1d948ab925b25f936ce78d92b6a3cb379c3e282bf0f9a0adc156924f1e0219fc030806b23a647943de4f2fa0d6420270ece1d0f8543463e6867f0e5e402a81fc72f201542ae70f86091d7e42aa95ac7d70f824ad415f903f1af601b4035806f0f7a43442ea933b232b141c2d187650b5a0afc80d91c91c6a455c3e192610b6215f42bb8da30f8a))))) (q (q (q (ReplayFast.packedGroup 6 0x4dcc8e98f9d21721f0c41b87d90c124d328e9d1790f8201346ae82fd057e0adc15687cd1b62474a90bd24f0fae43443e792170fb240fc6f25217a1a2308492792170cfa45e43e08e4926221f5c8ae938326ce1f1499a8837220642e47968329063e0c9468d87cd20564c32927ce490fae457486891790f824d9c3e284d5249e4ac4026925723a644dc94d867f1efa083c78d90b9229220dc92887c2a4af01bc1778ed6a563493c8448e4922ba43449b38c212562495c614803922fa30b461490110f7a4e0c3e285070b5a3e8c85590269dab15e427e85aca5631f3c9ad87cca49f13548bc87c126ce1f143eb82b7055a493c02691d2a49f45e43e093670f8a1f5c92790d105fa357415f87cd0cfe1bf415684d525623b546a2806b0f7a02741b5908927061d9c3e78c212056484c7b08f1d0816333c1ca8c490f2a348c6d491430f1e36ac77f85070b5a3e8c2bd90ab1df145768688e4922f21f049b387c50fae1d9c3b284db262245740268fc726e6464485c902f106e1f647be8f9d0f8618247098de71f4d3df63e0804d1f8e3df28c8d1790f82357415f924f015246443e6515d9c9243443eb87cf09b6457471887d8a42f357417e93329a371f1408a8d1b267938c6718903f877a0ee47af4f7d9f423df2868ce490fae434419482bf21e132866ae8ca09c9345e43e093670f8a1f5c72492b5215640fc96b8637266a083c1de83b90fb23d7c30487cf0f8601347e392170f9a3e949a187d7057e1f149c190b922d60d5c79f8cbd1e624d9290bc67f0e5e402a81fd1790f824d9c72492b521564e0c3b3876509aa422481f87cd242e1f648b28da3041e392c7f28f8d189e4b8c2bd87cf0b5a013428585070f7a01ac8ef4e4b8f821f143eb87c31c961f3c026934323a649748b581ad23ad392e3eb82bf27061f1433e92e31842402c27a90150b5a3cc48b58cb7204e392c7ba5165a42e1f6481f87cd211213548bc87c126ce1f1472492b521561f5c30487c322ca1f3c026934323a630b4617835925524c2c80d51658fae0afc9c187c50cfa4b8c7ac8c21201613d43d29015261616b4798879522d60d5c9759027072a37ec0379164a42f1f5c724903f0f9a0afc84491790f824d9c3e292b521564e0c99a88371b464c2c85c901b063a0c8c0578dfb00c201bc03587bd2392141c2d68fa30b62315490b51d3a3a63cfc0308f00a07f19fc397900a9c9345e43e093670f8a1f5c26d8e490c6e3cb481f87cd200a0ecc10783bd07721f647af86090f9e1f0c0268fc721a63e9680a8369063a0c8c8eb8cbd035a4aca869d03f0f9a136c72487d7200a0ef41d987d907723d7c3e786370c121f0c10782bf22f24d9c3e290b906ae371c86950058fae40fc3e682bf09b618dc796936122f21f049b387c5211a3e5c878902f18c20c8c6fd900506a20d643ec8fa51e6214ec771910d1f32315424087bd1e7e3ed476a822726e23ba43ca5005a0361f5c15f87650f86401493687bd008601ac05d84672236437433e8e190f9e352c923cf7b23bd434e3e0804d1f8e4d8465e8f7d1ef61ef477183ed24b64d7c69f90d30b5949063b887949ef704340918d2c9ebf3d7c3ca4cbd8a1613d47be9108a4db16442d885429f4b3f447c0503f8cfe40fa9b3d3250fae1d9c3b293671f4a49b43ec86010eea3eb465e82bf06523dec9209011217235ec3de8f770b5a13f475f4cbd8eca1d9c93687d90c021dd47d693670fae3e948bc8cbd1aba40443de924722064ad41dc8d84a48f35743ec90890dce38e49238f55205e1d0480c9017270616b265ec7cd24da1f643008fa50fae45e465e9103256a0ef47a94cbd8f9a19fc3b2876724da1f6430087751f5a4d9c7d29089197a4e0c2d68d9920221ef427e8ebf1eee42e480a90fa9b331d943b3926d0fb218043ba8fad211219fc65e93830b5a1f5c1b5930b1fa2389a65ecfa522f24ad2936c7d71f4a4cd496b93670fae3e949368d5d197a20dc85c938320221ef48448507028242ac6cc85ac997b3e948bc92b4a4db1f5c7d2933525ae1f5c93688371f4a4cd49b39257197a368a986d30d0f81495e3eb82bf24ad32f63e6867f0bfe3cb484487d724da20dc1d6938326ce1d948bc87c1261632f473c91fd1c4e1f3c96085ad0afe3bdc6cf8d2f028204fc68b90b9013a04f47bc52c189ea14d49608d2ea4db3e948bc92b49f4b136c7d2926d0fb14cf628581110b593e963eb936722bb136c8bc87c11c6218dc1d98f2d22b94d9e3b3876522f24d9c7d287d90c021dd499e92b527063eb473d85ac9f5b1f642bf85811f5939ee3ec87d71fa239ec7bb930a9f4b4d9c3eb9179266a3e943e1903527064ad299ad17907664ad281ad36722f24ad43eb835126ce4c2c3b283ad076642ac96b908923fa39ec2d690351b3d39ee3eb85070f7a01ac73d82bf266939ee83887cca4c313d471a53678fae38c49b38e230fae136c31b8dc5211a1f3433f92609eeb01bc0574d0fa02a302c80552618e5e402a7becf7d0f81396e29b8fd11ee142ae79682091b453df602690c31efa430272fc5a30b5e01b40889093037145e68bc87d6a5fb35c40c28d58a72b4e0c9ca92eb0b5d45e627f91790f86172497e8e5f21554bf68bc87c30b924bf49c183b307721f643c986090eca1d9c99e85ad1bcf15e42bd8ecea15745e43e185c921564bf49c193811bca) (q (ReplayFast.packedGroup 6 0x425e6479096a557323c9554d1b991e1f1a9a5ccd926953b4e29690b3268a3b4a6bfc7d7057e403268ac509243634546bf5103a1e24054989911aa66b03dc80e4c3f8f8e175426a8eb0a33f05848cf520da41a30fa6efc7c1082e377c6ac51fb8a2e47ec70c50419c423d6a93ecfcf072d4d2e9a5927d0f7d439e3e191ef1c8e07a47ca90e720821f628aec4ff1f6149be6fd816f24dd4d862279360a07f0c741918dfaa1ff43fc2d19361a6c21efa7cecf9d0de54afe7ac92bf1fe9474e3eb834523a54d3603590829f3b1ac493351d39f221f3c18e8f7f21e1481684690190f9a1adc7a951e58dba47929c4cdc3271248127a0c6771e8139363de92e987da174c9748e4c9efb338c3e752238f5e389a831c7cf068a3b7a65cc541108a150a895d12b0fad365e3e183571b2d2ff62ea8e68a33f05648cf532da65a39da600cc0117f9371e6e38d2ea0af0bcc8f14c97992e1f0a6b7c7bf1d6a42ba730ce611add3dae36b86e91ed5398620b8e609adf35c420b90c0a6eb08249258fb50f2940f649a9275207949f64a691cd129536f66de909b13a2279c5008e89235e40e493e87c4a0bf414c8258a9f20be46bc9ba4d279a4e36f484d89d113ce281c6b78a7320ae37645379045209235f46ea8a6b20be412c65c9062a4ab08bc851c07521453b4615e83b125b94bce16e8d28a22b3c7c8ba5145a29e169289fc7811ced45063d68f12980b1f5c8fc8c04a5171f5c8fc928b1a5936ae3e8867d2015338e16e8396a523323c94887bea1ab1e947b8514b8fae0ab48a54c6b867e31aa670cf530fa132763e28c9d19c23f4c86a4c1fa5a2307a645c02d0226054a97fcd7b089e4bfa968c42108324b443e04d478842421a739c2ed1a51326e64d87c2a6231f3c14093109f7b1efc8da8fbca363110c8d850d1a1a21efa93dd27b0f894c463e782e71dbd43467e990b0999b40547c08ccd201532e681d8cb9154249f481c52179bf63e22969d2d30f7d3d4612d8f50a3e347c43e2524f877a03dc10d4f899f121f027decfbd21614ad63df8cd719b6110c8ba4df59e5a37d284cc7c51fa634ac3be90f8987b30f43e153258fb24c9484c85cf256a1efc92784d51eda3cb430285ff0c0e1f1490b90710f9a0afc86893111ce613fc2a18c7d1c32351c6bc8dfb2356470488587dd1d6a126485850d1857e3fba988d099256a1efc92793111c52173c26a8f6d0bfe41c486890af1916325485887930f2a39cc6718cfb247236ac340878d2282115c1fd4c8b8b9e147c2a1859b0f25434695a87bf249e173c84c932509aa3db430286070bfe4c4490b90710f9a38a464690d119160f9428f85430a161e4c3ca8e73227e36ac66e8cd519f648e4876867d1af646a43e7513f8f9a0afc3c6878f227e451488a867d26663c7c66f86baa1a3426464687d9256a493c98887bf21a2173c99284d51eda181430385ff0f8a41c43e682bf1ce64bcc37c86f70cfa19dc6bc90f10f9e1f741918407212e1ef4768820d24a94bce3ca8c8d1c5233d46d5878d0f1e45048a283fb2392101c70c8f8325e6488c35d9188a42f1f047cb84ff0f82150c6ac8c7d23823ad2988c7bf0b9e3db4303860509aa42641f983e726221ae48c487dd089e425e9558c83212d4c4684c83e707e61efc2e78f6d0c0e1814992933b0f7e13548e087dd0f7e113c9bc8c832555493e95a87bf21a24c947cb9313223543462e784d51bc94e462848feaa64b173c9928e230fb20ecc9c84e238b9e18247b65325a64a1efa84cc5cf206e426272ac4cf1caa40c47115169a5d213dc8b4503789ea14248b450998b9e48ca8e8c7d7065247429bcc4cf089e43b27dcc7d90e8e3ddc7dc93790f9943562c090d4a5bf19fc3e84ed79c5211fc0575395a05e38e297bcd7125ed3e8e7d687c49cbf1eb47134e4985d63922884c345221142ae70c928c9a3f13d468f52318f8a0d6479f92309c930bcc77386f69b5b42242d751799f0245e46d650a586ae4292626c07d189937263e281af1b91458e3979162991f4c943e85207a51e481a95ad3250fa13286285850723bd43f66bd806d0b45420e15f90829d0b3ed478187969ccb357415f8e649ce73ed47818794a633043c98c4d9da05e16042bb8d9d252939fe73f8e731e621f128f2c6730ded37d66e28df4a4631f141ab92311bf64792902d05f20ba29f48328f852409325e64b8e84a4f315fc93c53258baa4c928bccd3f1d7d2fd67ac87a50f294c969928bf50fad4d9e33e86f697eb2fd49b3917925ae43f465092b4a1fb0ee43c94ca1a2f21f043c98ca10f9e0bcc1a290fc994341c43e68ca11fde323a5fad1790f822fd43e28e49270613549b390ab1cbe1ef428385a30b5e01b47d18793272a3b5c0b981b89cbf45e43e08e4909aa4d9c021806b1dae1e4a5facbf50fad404610f8e509daf0e5476b4bf597ea39249b391790f8240443de93830a0e397a808cbf51c924e0c9b384db22f21f040219011022600b40358d5d057e0dac3e6867f1cbe1f3498585070a6a427496f909897eb1f5c724938326ce2fd43de85070b4616bc0369225206e4d7a5fac4db00d62fd4057802f0f9a19fc397900a97eb136c03591790f82010c26a93671aba0afc5fa8ed69c93136c8bc92b4a6cf4c949b34f7fa55e35747bf5367a2f21f049b387c50fae3924868924f2622485c0268fc71efa) (ReplayFast.packedGroup 6 0x346c72a8ec30f2639843de8fe3211a474c1a68d4ca397098412b91caa6ef1f5c18e8d7ea2f71f142bb86151ced399e2c08df89fab1f346058d331faa399a821c0ef22c137366e68d5f20ca410c8bd8f8514f92fc63eb900d216e35741a88bf0a6534ca48b0d16104353f66737909f18863f62994d0770f354de63e38199217938760f18e1c9f3f381c8594f43a5921f5a771cdad21d93f867699181a5361bca769c3bd249e03dc8b0cd1b21654be63558cdf1aba4cec6e0853b0a860fcc1f38cc718624be28fdd0b323de07a499c87d923f61f0a68dc7d1041e346c3eb8dc51fdd346e3e88d1b1aba45843eb4d1b9a361ef410685d5041e3b4c8c087c103323f8477187cd1e86421429d8f9f0c5e323c3df8543198e4d849bc90af194e320c8018ccd21e13d0e2ea820d041e46043e08d1b0f7a0664769853b1fc23b8c3e680351f3e18bc647926f0a86331c10190a720321d9487887d71cd6386419187c3214a3d0c9b08e35265216b27a1d2a31e86070462a4ee38a861f4429d8ee324de4ddc88e867f272238d47ff4ee39aba45843eb4d1b9a361f5a618c7d10cee30c47134d1ba3021f040cc87d10baa3b4c29d83eb0a8631f46638c8f0f7e083468d8d7b1eda425c84a8ca70fba19dc88d4fe18fa2083c7f08fef18c31f5c6ae91609fc31f5c10691810f821f441078fe10f7a17540cc8ed31a3635ec29d83ef0f9a3714101908d21e231841918ee30b5a38d49c8926b1ee23afc7cf87d91cd6366c9c24ee3841a46043e081990fa21754769853b1fc21ef47718dc52546083c1f787cd211a31148788d1b1af6080c98480791f3e323c3df862f1cd6454487687c51e4244ee81f910a9fc346043e081990fa23b4c10785d50fae37147f785430fae46043e087d1041a080c1078ed3033237142ea853b198e3f8463e90f1203244ec95180af17f231146bd807300ea34a471a93911ee23a9c75f8f9f219a454479a513b8fae323c3df847d08fe46e41f98db721da42bc6418ccd0fb937de6bd8df6a4d7160c93553298fa23dc47638ebf194e327c2ef93292276369a8c0d1810fa1320680187dd0a8a320424252c7845e0bb496352bb8a76151468992ba9b6f181c3078db6a22f19dc3b08c3199a21bda853ce330b4635ec7f080aea303083c8c090a72626446a853d2c90fad362692485430f9a405401a8d88a303323c3df91811da6083c10685d509aa3db43eb8c471f2e150c63e8cc5250a35748f490f1215e425484b8ccd0826329c3ee5285991e1efc26a92910df246243408cad1d6a1f742b58c872161311e7cb853a9ba3168c87f8d7b21054dde8d09376a303083c3e887d726da37148784e33a6c2168a907d1011eb2483c719529b857e4a6a866c7d9219a46041bf8dd09da73b4c27f87c09b8b35748b0501d991e1efc80e8d5d22c13b4e1078ed30fae1f146e287cd188e402c33f87d09b8b0afc2ea8f9f1b8a40627cfcc8f1eda1efa623c7d1267635748b04ed38332083c2ea8ed30fae311c7cf8d5d267635743e187d11ee23f449424f9f8fae3b4c1078f9f0fa2429c9374f9f89ea1f4492d8f9f18621f327cfc7d10cfe402a618c7d70baa083c0cc8ed3188e1f0c3e884f524b60afc7b88fd1186144f676887d899931f4427a925b212a17a47b887951fa233247da8cfb2279429e8b0933a988f1f44623933b1aba4582623cc8f0f7e1f4493793250c123db2937cf711a3a1e5277ecd1d0f29458664787bf057e0af46d887cc9da71f5c106820f0fa2080c76987cd22c217547cb85070f7a13d428487d906fe1f447b88ea71dfa43341a7834d24de141c3de8c8f057e406c79a92cf1e16455279acf35188e3c2c1cb4ed38fa21cbc33f900aa2c345843e88ed30a0e1ef433f87cd1816429c7cf8ede9da7301c3e84f9f8fa23b9c3df850b0baa429c3e78f6d0c121f0c28384ff1fa21ef47c08fe3009242dc85290f4a14f19f43e8516189ea14248b04c079f2e3c2a5fdcbfb180d392689787cc9fc338a40a6853a9c0f07b40f48d9299632f146584f019ae2038c78082f31c0d37de84187bc989b0bc46264d319aba1bea68dd2250a7536b66d685ac9b271f1464787c70fae364c1dc83b31b0a1f626c9cc8f0f8e03bc3e185cb1b261f5c68d87c30f8a15dc69890710f9934c615f8d311d9a406a8cdd3470df9364e3e88c8f0f8e1f5c68d87c30f8a15dc2e6901f1e3642246c987672606355c8178fa723363d9c1a78ea31a8a37dc7f48dbf1fc239248534d31991e1f1c6988f9f015d3c6e2e69251a6c216ba80fd361203d346e3eb84f51a3649441d98f1b19ce1f62928d2511da534563e187c50aee4cbc68a4ed3991e3c6c42887c51da6445a928c0ef1a35496667e8d0324b14c0e2ff9302a29306647624f1b8fa219fc33e87cd09fe1f3c3e085070f7a00bc28387bd009a142c0358bf69dcf0bcc773529b8cfe1f3264ec4491939396e72d87d09ccb0af4732534b99aa4d2a89bcfb50f2d47a623d8d5d1af647a284acc8f212a1efa994c7c52652189292bc7c723de189a958c7d90f861f1430a81f89b4f1f0c3e281b11b4d349e6de8d26a4df05ac9374c9d99ae327262cc5d51ed940de81b9232a2d345a49195217a42e1f026fac6011be93cce79987d6a5db0b7497651b98baa46e262bcc5718b14c362ea8636a057357435d4ed7a55e3b5a97bd2af25ed))) (q (q (ReplayFast.packedGroup 6 0x1f5a99ad20b057a4cd279fcd5d205e4062881ccdb193931369058c4d0baa135431b4f03877603dc8b04e73872e338c7394c4d8fae47bc7698c4d0c5e1f4478191030f860ee479f8f0123de3da49a690150baa346c618906f20321f646db860d1a721f3433f8e5f1f1d34e690587c5077245843e79015065240fc2a1853b18fa34e422b8edf238e37fc3c892eb0b5534e69058c2f200235bc7fc4edfa41640bc3ec87cf1af64d84224845d08ae387c93387bd01ea406c7b18c0b0092088405987511dbe43dc0e38d3905da3f0a626c62f0fa2440c7354f038c121f642ff87c51e060ee479f87cf23de3da49a6839719c60bb483887cd207e209c79d8d29069e406279fd34d202a361a745cc2f1d153c06617862f23de3da49a690151a36142c28384ff09ea14248a787bd218201243e787d11ee23afc3ec83af1c663a2e33e8ff69ed34d3480a8f0aa69b4d343eb51fb9f761bda9a6c3b9269a43c29c1c78121f138ce07b9160a69b4d343e887d72207175431b8d5d23de3f829a6c4d5241537be9058cdb19ba3a1a72ecf090f7945268a487c69e7b30bc4b2520b985e1efa884c4f522114bde01780b29c0f3cc4886512b8fae0afc8954c858eae1f429c0c1e322c1442665b8542a5b34b648844fa38f8634046838de9268a3ec2647cd7b26c202d296ccd3f1f213cae6838d010f863ec47958de8a1bf05747a75121a242437a988c7cf068a4c42821c3bd057a4c4c7f7900a985f30bc82192d9191e492c7da8798985f4b643cd8c2f191e1f1c7d1938101de4b6485987c120ee32143e18d591c0e1f3c17992f71af6482c03692289c0f323c3e38fa327021f5c07790b31c0e1f646d58f3d202a1e8c72e90f0985f30bc64790430f8e1f5c7d1938101de4b646428d59216641dc3e1921f0fa237bc94d867f21e21f3480a8daf269a48fc7d890c707961ef26f7cc8f1f464e043e380ef2166381c3ec8e1b2236405496d4c859f4613fc3e04c2fa5b21e6a821d04325b21e6a821cfa3191e1f1c3eb9381208630b46178c851bde440a821cfa30f8213fc8218d5925b2176471993610b5e4e0c8fd8c8f0f8e07fc3e287d724d63da43de8e8b0f263c040dc8f3f028a313494f4c85991e1f1c7d187c109fe44046ac8c8525b217649b085af27061f148fd87d71c0e1f640f187c30af63e546a191691a5640546d78f81199a1ac47d48e910f46400c26586f8a087323c3e38fa3270203bc85a51699f464e0461c53839f4617b488051fb9f46323c9c090b3191e03bc3e34fa39f4647ec9c18c8f0f8e06643e890710f9a1f5c96c80ef22d21e4c1dc90431f3e41dc90f87d90f864ba495f87bd181619f47739062a2d3323c3e380ef1f463ed49c181990fa241c43e687d725b2492c9a683b920861ef483b921f0a0e1f0c2e5916921fa48927d1d2d90f3547ee64787c723f64c4c88d51fb991e1f1c3e887d7077a3d0a9c1cc8f0f8e03bc64792d90fae3b143c952d98fae323c3e392d9077a1f441d987d927020ee49c1876523f6080483881990f9a3e8c7da87710eea492c3e285d9257e19f43e78fe50f8637242cf8fcd25de4a040ce8545246238526e4c7d11b923afc7e887551c6937266e487d10cfa1f3c90687c51f023dc48b587252442486c2d68f3125d6409c0b78f149fcb17643e890371f9a3f947c68ff09f47323c3e392d90fae0ee43ca51fb8fae323c3e392d9077247ec85f8fa320ee1e527d1cc8f0f8e1f5c96c91fb217e0ee43ca87c30b963e8c96c8c8f0f8e1f5c1d987d9077245b43b38fb52496391c7b3928c9f471f447d187c30af215ec6c94fa3991e1f1c8f787d725b21f441d987650ece078c83b8fa2a3f7323c07787c69b271d943b38c8f0f8e47bc7038ecea3e747cc3ec52d9991e1f1c07792d89b3b3ed41bf87949d9f3b3c3ec52d98fa24b6464787c720e21f34846902f1b3a364c3e187650ece42cc8f78e071ac61f648fd8ebf1a5e31846278f5921de3dc47da87910af61b943748d1324964e1c87151fb8f8e42cc8f7908d205e1f0c2bc91b6a5b3323c3e387d120e21f34846902f1b3a364c3e187d70eca03cc96c82b921664cec8f785cb23f6437c2c885429b3b1f5c64787c71b3a03bc6a84d9d991e1f1c07787d9191e1f1c3eb87650ece4ce485987c523de41dc6ab81c51eee367499792b9243a3e642a591710f824ab43e88f970fa2150465c911b25364a8a7cccebf0fa145668ac87d0997f32fc3eb4c61a3de381c9324d4d87da176429d4bfd97fa1f1a772c5d50c6d3a163e381e9075e42f26ecce811bb2284c6dc8a00a0631e6c83b9160a3731f5c8dc84cf191e4d8487690310f8a179c3cd5031a372133c64785d51cd240c43e1936121da17a47968e850a16168c978811f1dca353480a8c61077242e489b90a51f313a168dc84cf191e175473490310f864d8487685e91d0a34443e690af1ae2346c79687930f360ee47308fb522c21ef48e18fe323a606427f1c7cd1fc63ed41dc84cf207e37ec852935d25221be405587a91faa319c6594e858baa39a468d91b91e5a493a818c5d51cd2346c2678c8f20621f6474290ff259e1e4c8a783af180e1f5a742c4cf191e3a146b89361215d3a163eb85d51cd246e42ff8f2d1d0a471472a8d4d1da63b0a6a6c5d51dca31847f74ec39a221f342678c8f0baa39a48dc85ff0f8a4d8485790310fb2) (ReplayFast.packedGroup 6 0x482c73087c503d21f648d3925f033242d49ba84d121da1e4c3ca916d0b9a1d9c7b381e323de391c8738c9f21c13a7e8d38e610f8a1f4492f81990a16044c08887bd1d3e1d9c3b28f39266247bc0f48ed50baa17349ba90b49dab37bc76a8ecea66342fc8b085d5076637bc76a87d90c123b3a79cd20b0212045428591a71cc21f140cc87c303c642fc2ea84d525563cc460f8f389d3f482c088850b0332168c74f85d52661469e617925f20864abc87691a7193e066473087c5215e307c3e887930f2a3ed467d8dc10ece4bac6958157205247e49258dc5042243c2814ce9b217a0ecc9bf87d89b8330bc92f9043255e39843e287951f6a1e4c87691a7193e081410381e924961f646e08767230d469e617925f208639843e292af215e469c8768c830fa240a499e820503d2078c3ec87c31e821e547da924b1b821be437986df0f3e32447c18f48983f482c6b8815d183e044c96887bd0f9e39447e34c1f9ae2064460b8c1ea67b40a499e8199217a497c61085d924954cf690581991cc21f1485e83b30fb2469c92f90430fa24cf43c9879518421dc49258d110f9a0ca43b280ab014a02b40a990b91cb6363c81785ad1c823d22814d20b234e17547b651a7a41630bc8d391ef24be410c95790ed0fa206643c987950ece3ed467d914d217a492c1d98d110fb21f343d483290df21bdc6ae86ab205234ac3de8c9f0906141c2d651a7a4be410c95787d103321e4c3ca87670eca16642ca91a7229b08449b68dc52019469e617920b21da33ec7da91ef217a492c1d987d90f421ea437c86ab239e469a730d25f1cc236143ec4e61a41639843e8904303320ecc6b38c2f07661d9c88a867f20da35fc3e64e61a4be1e4a60fc33d0f9d45263ec8765203215fc8b95103a4161f143ec92950eea440a634c6b51c42121292fcc2f2416497c1a283b9189a0664634937923de45249578c1f0f7a115c72890af200239847fc914d022a3e846fd8d4b02c21f143e890e50afe15dc3e181ed1f7234bc3b2879a983f0ee462681991c86307c1dc8c4d22924abc3798d5d26da43c260fc02d20da4dcc3e8525f985e0ee462681991c86452495787cf24be4b547fb8c2f0f7a00b40898c4d07720664721925f18d245249578d71183e305c7c887d102ae304c60c87c5191636849998f1f065235ec3e686af22e94cfe6ae901898d30ee418f90b7189a0ee40cc8e43063e45249578c690fa24cfc6ae90f0a67f1bcc99f8c0b25361f3401c90f29ca330bc8f14f239e46482a9b9d29b1b15305e9058d710842430a8a6cc4d22924abc0cc914d182e0d1419d87cf185e0ee498e93731cca43c260bcc2f229a305c62681991d0a1f647288dff22924abc1dc90c103220e5c0ae8157263a44a48fc87cf187243c47398d5d1c5d305e9058c4d07724de40f187c30f223a7a8a6cc2f189a452495781990f8a42bc87685f1229a305c3c89144982f30bc6269149255e1f14728917519b60d143e78c4d22924abc1dc81991c86497c91c514d985e482c3e28c4d22924abc87685f11ca245d485783b926f247bc0cc81111cc21ef48a687cf183e10841a0833b182e01cc0dc4c178222430c60b8cf125161f0a678cc1723f206ec2e58cf10a46322a8a6d20b185e42bc0888e610f7a45d46a18dff068a338c1cb929705ce453488a92df0f9941de61790ae9ca330bc9058dff189a0ee49bc9149255e39443c89077215e41e43e18e9f1b06482c0cc8e610f7a35c46269149255e0ee421087cf068a08c40c8839718ae0b9c3798ce126da302c3e690f7006631dc60a81529b07482c0cc8e610f7a4abc6c187cf0fa203dc9994d83868a360a728cd5d19aa335c1dc8edb1f8a1f326a3d20b1a8e1f3a6afcc4d217936e690587c10842356278bd20b1ae2108478b4dd79baa375c5098db91abd4d569aa86f89d37482c61784cf0fa24b5c74d87d70ece394479691b90baa39a49b08dc5249e1be49488d6d212e32b466584852006183430291989d373a6c3c94e51a41617542678636a373482c2ea84cf0c6e46e4728928507da141c6ae85d51fde14ea728c7d71aba46e488983290d6a1f328dcd20b1e5a46e43eb8cdf26c2133c94285d50d5642547e991cd18423bb49358e510fb20ecc96b4e51a4163d3474c51b9a50a1f4490591b91e6d4a1690585d5099e18dc942920b0f823cb474d93610baa133c7288cdf0fae2ff435590950f2a3ed467d8d2b193e13fc2d692f9239e39543e14bfda4162ff482187d69ca33a6c3c95285a50a1ad43e65285a416357426792850f8a39ac96b5285a4161f4474d91b919be1f5c79693610d5642547e991cd250a40fc8858fb50f294a166ae90f124163a6c3e887bd0fae133c9428123045239443e792d719930ef41d98f5f0fb14a1690586ab1d361f448dc8cdf26c242548e68fd3194e1f5c7968d5d0baa4a141d990b91caa1f6492087c3214a33247035285a416133c96b4e9ba4163a6c2ea84cf262a1f5a74dce9b0fad363680a8e7fa3fe3e0274dd20b099e17543e8863725ae31343e08f9709fe3a6c3e78e7f07ea120471483ed0f7a1f3415f8d8d197233141f391ef1da64a126c6c7cd04420ca46c68ec918161bca73fd20b26c231343e084ff23de17542678fa90a8e39fc6e084849cff4d842ea88130b761f0c0988e7e9cd3482c68d8e68983f307c9054f018772)) (q (ReplayFast.packedGroup 6 0x49ce3e08d2d0216485a752c5e322014ca61d781ed22c14b363eb91b107724584966879126523a946ab4eb58f86304c7dc8eb51f0649ca752d02f23de1f0c3b285cb1d4a37a40f48d6324c94b3699487c3259a45843eb8dcd1f2948a691485a29f2b4a4c3de879b1f2a13fc2e585ab1ba2168c8048ea10f9a370476d87d90cfe42426e6c7d7259a45848f78dcd216a4ca43e18d57205e3eb428591f502fa35648808c131f7240a43de921f271e3e5c3e69081247e19fc8d08cc307d2357437986fd1daa4dac6688ec0a43f1e6c90f91ef0f864cc42e992331cc632ec92d8ea1222e32e424087d91f061b7c37c4e638f86174c7d384771cc53eb6966916123de37343eb879b243e3ed499487c31f5a06e46bd807300f21ef48148f370a1e15ac95e90db263617cc8658df10c8e3e5c8634fada59a45848f78dcd0f363eb43ec8ea90f8a462c87990710f9943ce3eb938f0f7a40a48798501226a15aa8c5d2cd22c247bc6e68fad0fb23aa43e287d71aae0d3c849879b1f6a4ca48d88d112662462c8948c2f0f9a4c7472d8d7117f634343e785f31ce6140c86b4fada1264b348b091ef0fae355c817879b243e4ca43e191b10eea1f140d28fad1aba43c48ea901526da3e046668e0d1b0e402c3a787cd0f9e1bb47008323247e34b48f492ed24be4c2498b930c9f5b4b348b091ef1b9a42d43eb8d57205e1e6c90f8fb526521f0c8d88fad20e24c6c0c187cd1c023d247cb82bf1b0e48fc7be93089e931f0c9988c8b0ba630bc7a486f923123e9c6098fb919553eb63cd92cd22c21f5c90f93290f863a543de8fad1ab237b40398f171be2378c3e64e638f864cc42e98f490df246247d38cab99563e0a6f6d07123a21f327d6d2cd22c21e6c90f8e00a26b17cc86d5329a3624ca43c891351e723c443b387650fae0ee49c08c7f1aae3eb43e25135a26a4ca69669328a26b46c43c887670eca1f5c1dc9205270245841a887c523de3eb67d69134a3631e547da91b120ea37b49258f391b9a458472887d70f7a0ecc6e28e6320e21f6480a87cd1f76386a6f6d3311d3646c483a87951f6a1e4c3b3876526c21f5c72d8d51217e1f646c2877126fe473488581711bda496c917537fa662336c9bf51b18f861f5c8d891ef22c21e547da8e63076640543ec86090f521e945fa924b1e264cc48c587cd0df21ef46ae8fbaa3631e4c3b391b09a1b1f0c8469161205e487c70c8f48a3631e547da8dcd249634443e687c30f2646c48469161205e487c7ca8f670eca34342ca8e1921c534363ca8fb51b9a492c3e18f951ece34342e68e82a61b1f0c87188531f4d46c63ca8fb51b9a492c99887d70f861e4c1d987d922da3d0470d8f6723621a0472d930d1a123dc43a7879d0f461be43558d2b193e46b428f90e2a61b4c343eb4dcd8baa3ce431b530d876634343ec916d0f861e547da8793261a373484485990b42492c6e7925f1cb63d047b3932318263ee47c190e09a1b1e543ec877122da1f0c7da8793261a492c9b08f670b9a37342d68fa70ed634326e6c5790af63b3a986cf3926194b363eb83b90f2530be61792cc9e7b3cf46e652f9a5f2482a771cc2f1dc54e2679e93889bbf377c9054ffd9ffa482a61fcc3f24153dae6178f6a9adf30bc6b7503d9e7a40f28e6d1cd24154ad661792b4a5a730bc9694fbd985e3ef2876cc2f21d9327664e920aa1a330bc8684d27a4163cf46935115985e445297fd2ff241547c68f8920a9b7b482c79e8dbca13342649055175985e45d261cc4d5241536c66d8920aa0733cf481c4dc39e7a370a84dcf3d21353446688920a98b33164905531d985e4c727b6cf6d241544a6227920aa66f30bc99b50cba196482a6ffcc2f25994c5e98b920aa5ab30bc96a4fe99fd2482a6b3cd6724154a4e949920aa1e7115c9054fed9fda482a6d0cc2f22e935b66178d6ca15f30bc85751eda3da482a938d2712415324e649920aa3eb47d49054c95985e3252904d20924153cde79b920aa3c730bc8f151b5a36a482a8e7d1cf241546166179184a3cf479c905518b985e462a8ced19d241546b68d6920aa307460c9055069a0d2482a74ace9524153fde6178ff69f933f249054c8b889e482a7e9cfd324154006800920a9e433c849054ed9985e3b6274ece9d24153a6674c920a9d5f3abc9054ec7985e3b1a75bcc2f1d6d3aee75d920a9d8330bc7604eb59d6a482a759ceb324153a1e743920a9ceb39d49054c19880e482a609c413241534be208920a9f7310349054fa1882a482a6c7c40f2415396e61790eca173122c90550db985e436a968c4d324153246210920aa67b10649055029882e482a6e0c45d24153b56264920aa66313449054f3989aa482a9b5c4a92415388e267920a980b212490551f98892482a8e1c4572415307e24a920a9c8b122490550e78932482a74fc4a32415469e24d920a9b17124490550b1985e42c292fcc2f215d4c8e243920aa363482c228844326fe46c299ad20b1cc24d8499a84570f7a4c8c22e844924be1f4490587951f6a492c26a8dc5247241b46c54e61a416497c0cc87d1208639843e291a71d3e439c3e181e31c8a4e0485f87d909aa4aac60f8dc50f2a30848e191f9180a388c664936b0f9e40443e64e2398b2482a873d20b234e066487390bf22c20ecc71187d8a1cf482c8f790e70baa135431b50e7985e) (ReplayFast.packedGroup 6 0x19fc3e691c7250242248f6913725d631946fd4bf59e722fd4772502d8fa240b496a8f391c1a175475882112361383679c85d5262940b68168e0d0fb21f4479c92d7202a402c2ea867f0f9a0c8c18e8d870f9e4bec8a08ee50c121f0c74d91f71f7e406c69680b325da41ea816d0f122834b543e88f391c1a1f647728d5d057e4a6c3e691410de9383670687d11b8a43c2706c7d1202a361c3e792d71e723b947968e9b1b8a38348fb8f810f9a1ec497d831d064617547588c4d1d2a3efc27f87bd205a34b488092f5219a454c94780b318a237d488552d7a5aa4b5c3c94c39a3da1ef296ad0890f264b547968f030baa30e46f252d58baa3db27b3cd1b1bc93efe72887bd021e3efc0dc4cb38fb20dfc65951ff8eaa4dcc9b684ff23fd460e84487d6a2f342243eb4d4f8f9a060c8ff8d4f0fa245e48c1513f8f8a469c89f4ee3a0e61f42844d2d7211216648218de4a5af42242d092d71cb5331663e8cc4a6330e1498c8d2ca5af422496b8e510f7a168477185991bca16543b38f670f224b543e28fe11df247bc0f49301205e48143e84ef98b42422496b8ee31ca21ef43b38f6725aa497c6b893370f9e47dc77c8d5d23aa4b1c0da91df20e21f3277cd0890b324b5c6f28f671dc6168472887bd0ece4b5477c925f18263ee437c86f31952332c8de8f8321c13f863e28de5266e1f3c0f1819d258e47546ae8fe10fa13be63e28de5266e1f3c3e181e3033a4e0477c87d924ba35748ea92c78f8a47dc96381b9241204940878c74a4bb1f143e1819d230e4b1c92e8d3d26f647c277cc7c320de0d440508ef8a5ab3d9c84485991bca1e443b38ee325aa16842cf8da1233a1f0c75287d91dba07b48378ddd06fa447a752cd8b1d4a461c6ae906f19c9467684487670b4236846c58f670f2246743ec86150eda47ca8ced2d7211216646f287651dc64b542cf919d03da0d4488091bd1bb615447d8519da5ae42243b385a11b42166492f8c131dc64b542ca859f233a3cfc6758fa70bc644028cecd6d0df21b54676919d21b93b763ec8edd20de1b6c6ae86f89ecf42242d0925f1dc616646f2859f1ece346c7728f290fa23e5c8a693449ecf1d9c8448ee30b3237942cf8f6720ea1e547da8cfb24964be48e751bd9b5e1f4487891bd1fc1438677185990b3e150c92490151afe1f327b3c7950f861d943b392d50b3e3ed467d924b1ece438470c8d252201438677190890b3237942ca90e121ba47bc8179161015a4062771d0890b324b5c6f285a10b2a167c98a83bd07661f443ec87670eca30843ca916d1dc61dc49668211040a492c9bf91cf1a561f0c64c90aaa5f3336c9bf92f91dba38f437c52d58b42422496b8e5124be32443e791c720e21f326e6c3b90fad33163ec874d20e633146548e389e0f40648468d5d1e0d4b5e3e092d70b4242246e687cf1d8e1f442cc85950b3e4b543b3876525a61f5c92f87950f7a39947308d8f1f42047475692c9037219f488a8f591fea1bdc3e28cd10fb232a47108e4107661f0c80c8f8325394b5696a8dcd26b61f3a96ac7cd211237343e792d50f7a168492f8d710f8200bc71f8227023a4b5c2cc85950b3e3ab40dc8bfb0fa2311c84a902501ee0aec7a182d9017634a462192a52015409684487d11b9a1f3c96b92d50f7a311c3e0811d0b3216542cf8ead0372168492f8fa11b1e35c4763867d0de63c7c37b8d5d19be36846548ecd0f8a30c47859024988f0ee43eb50958fa2425433e86f31aba49f47668f0aa12b1f447a1867d20154b5e84485991bc937366e687c10b421f5c3e892d71cc21d943b38599211216542cf90951dc64b2468887cd2502471c15f87d107da151468887cd0fae311c1d987d926fe36848e692410a761f1492292e924b61f0c69f8cbea5931f441de8ed3259249bc9228542a12b42549258fb50f2932fe65f819d18e942563e085a10fae1f4496b8e610b3242242cf8d1b1dca37147968e6b1da61f148dd909525563f1c9a2933b0e5e0ecc3e687d92502319493952d7a1124b5a6e6c7c10b3242246e68c4d1bc937363e387c10fa2166484485a10b2a167c6e68fa326f23b8c92f87d71e0632947cb9345990630c429d8543191a31f46624ca58fae497c64187910fa232949a28f970a7632348725345a492150c3e6933b1bb64d148908d5d06a21bcc3aa8f6ea1cb14bc63e8c3121c932963eb8ca9194a1be46ae8f3f20324c3c71c50e5998e1f72662cca7198a1f727d1c7c707721f5a812c7c1036a067486087c3033240926e6cdcd07721f5a6e6cdcd23de1f041a287d1211216842ca859f0f22400486090f503fe06647d181e903da1f1487287c30ab6156492d87651f613e8e2d085950b32167c771908924be320c3e887d91f464e043e290e50ab639142ac855724b614ec2a18c8d18fa41cc75d8f551996389a7d1c5a10b2a16642cf8ee321121f5c7d19167205e3cfc80c908d1e0f0af478351678fb216642ca8f6f22ce4c026e6d1ef0f821f442cc90890b4216542cf8111023a1ef46e681e903c61f643e1908f1be61e44771925f183234bc8f58fa71ede329483951eb8fae42248178f3f20324a6c8f586f2a6034c047d34df387721f5a6e6c7910f8204743de8111036e47bc3e885990b3e37346f981ff0fae48946234dcd87721f5a6f9c7c1023e0d1484485a10b2a40047fc87651be5)))) (q (q (q (ReplayFast.packedGroup 6 0x1f5c6898f4503da3acc3e34f459e8a344c8988a631e024d2c8a3909b126a49d48338dc31ac2393c5398e8d1e1e281c7408a6f209e41348d78a9f20aa3eac3e2906b234e33e43ec87d706a20eb46a28f0d0f822ccc8ad8cdd19aa490c6ea9373033606640cb8c4d1bae458494c87d113be2b3c5c392af01da3e8433e8d7d21da372c8238d7b14fa172c7c290391b7a3a248298a6b1ba645bc9ac903b20ba4e2483289f913ee40f47ae85571a6a36d481b8c791a7638a47de80b30da234c26eaccf91a263d143eb87c10fb20eb46af8eb30f8d46be67c87d90fae344c1d681f3235e3acc85e51af9e8a344c8988a631e024d2c8a3909b126a49d48338dc31ac2393c5398e8d1e1e281c7408a6f209e41343e091af14023754535905120923eac67c87d90fae0eb465981f306a20dfc6f58c251666456c66e8cd524864dcc0cd8199032e31346eb916113be4e245678b871812412c6be8dd3208e45bc9ac903b20b22a8479e906b1b69372e746934b228e426c4ef8dcb1c9e29cc8308dbb20ce370c7878a071bb229bc82790551afa411c66e8cd52486411482f8dd31a4e45bc4e489c724b24d6409b903b271227e48cf89f69eff335466c8da099f3344c67c87c70fa21f5c1dc8f7f27024abc07b8d509eff33e43e387d71a261f443e28f7f0fae0ee466c8d4519aa35446d08e1101ee3c0c64781c51e1941ae8d3906a99f3344c75987d6a0d74cf48e190daa26344c43e8906b0f8e371c6a887d71eff1f1c1dc8c7f213a44fc3e2857f25c544c683587c70fb244c43e88f7f20dd354666e8cd50cfa499a689cd131e273c4c3eb87d126a21f646a883b306a24abc7834f138fae3c4c83793510fb1344e3e385d51e723792711ce231a253d167a28cf91eae1f429c4c9df27113c3e4f389e913be3c3c81c4f459e8a324485890db180a470c3de92af0fa219f46a38d45201633cc3248d5d1c913d166488d452162436c9578d7b26c2470c3de8f451c2202bc7149023196a43443e2502389fe17549074f019426324478090231e7242c2811c5d519f61e546778dda9e03284c86887c5196b32d467c87d11eaf324433e8f56996b1f1c6489299267232d496687d0a5c30ee43eb50d18f8e43440f187c721a247bc0f687d9227e15fc97150d18f8e336466a90d1255e458497087d6996b0ed41dd8cb50fb147fe33f86f2987f4abc71190b49f5333ac6748e82a03b15dc80e8fdc9a9333546698e750b5133be6268db29d4737047518cef1a9239d2907c545241e3ea278dc57909f23c6a6e3d0430fad35362838d4c9c230af43eb4cb7857a1f5a689d3611d8d40768c185ae9ecb35ec9b080aea00f4da415e80f71df536f6822905114f629ac93a8dbd1ba949fe67d8e5aa25b1f1c99a87d6a08f411c896927f16113ede7db9006a1a332448684fc19f823d929b9c7c70baa3d9a9afcd5d21e142de85b87d726be0ee47cb87d0a6bf460c3c950b78f8e3ce46f24df79d3237dc2d6520f8fae483c85b8db10fb214b429785311bb60ef43e887950f2630843b8935f23620844925918326e542de80a90b70fae40743e183510fb2483c6ed8d13196e40743e1852d202a1e4c6c2933b0f8a38448b08eaf23061d9c17f8bf123f216b26edc7c71e723792689c7d7241e40743e18d130f2634246ed83511b8e1f6280ec7d7203a3e5c3e8501d8a2e483c3eb8d131b6240743ec4db187661f1c79c8de4a03b1f443958dc6a6e74d842d650839e7639ca907c7d71d661f1c3eb83b91f2e1f428b9c77122e542769579380a2f315dc8bc8f1a98b7316c84e514d8ee21e52908c08d24213326664815721853a3e1138e8e98b30ecc3ec860918b141ae81687d69baf0ed47194e899d12375a7a2c02d1e8936ce3e084ff0fa217546d9876520d63cdc3de914d0b5a483c84187d70cfe1f34017936d26e5420e79b87bd0fa236cc3b285d520d645342d6920f0cfe1f3401791011f661f5c80a9372a29b44043e88e9b0baa3ce46f28db30eca3cdc3de8d7b229a3ecc83887d71f2e1f341089082a29b1f4479c8de50fae453480e5139a27215726d9c7d71d661e4a835d02d0fad432e3e2815d070a432a9b4c08f20f63c2415b82ed26d139fe15f92f6a62b470c3de4f139e723992759cf390baa3acc6268de499933dec7c890c09f673ecc7b84eb38fa237147598cc90eca3c4c3e685d51e724c545f68d7f267639fa789ceb319921d943e085d51e6e1f4488087bd1e2641ac924802d1b6636c461f91ff1e02408c8104db3876e36cc83692b69d6713fc3e04cc9a05a17543e08f370fa23a6c6e287bd199216ac75985a32012356488087cf1af637049b5879b262a37947728fb5224a3cb43e291611e063fcc97580f52472058c0b3867f0f9a3e4c7dd8323240d33262ea8f679e723d9a816cf39205a1f046648c4d0baa3792664c5d50fa237146648fef20164b5481687c11e72379499a87d11b8a33247f78dab0f9e30c47b38ee50cfe1a043e691c725023b648e48cc71e9a1f646538d970f8a06743e193250f2a34747b84d978bce1e52653cca71e5a365c2ff8ebb0a4a30f26cbc7c51b2e3e0c8738d9d1dd9365e3e287c11b2e30f490b8c0f27093d366538f2d0f8218043048f4d0f8a365c90b8dfb0a16443429d90e7236533263e88dc5205a1f0479c8de51dca3cb41d98cc90fb21f3c30087c517ea) (ReplayFast.packedGroup 6 0x33d477d87c11b7e38cc3e7834519aa336498a8bf10a16141c65090f50fa21ef46bd931122ea396c3e28cf7207e47ea5f8cbf1005e1ef48e190b897e333d43eb8dbf1d661f1c6a28cd519b22fc476980f703c64bfc8ba87c497e31f5c15f8bf121721f5c6df8e330f9e35146bd91c301664da43de50b9a17233d43eb8dbf1d661f1c1dc8efb0f82335466c91751cb61f148e68d7f03c63cc481f910c97e342e467a87d71b7e3acc3e383b91df61f0466a8cd919ba4d848b68e5b0f8a47340f18f31221a40fc5f850b99c661f3c3eb8dbf1d661f1c1dc82bf0bb235143e890b90f7a00bc9b480b322963c2285cc7d71b7e3acc3e385cb0bb233d466a8cd923863b648ba8cfb239a42e467b87c503c63c0c37c8f8f20561af46b28f331fce495a799cdbf0fae3acc3e387c503c60afc1dc8efb0f823ccc1bf913aa4af1f6471c8f630e9e495a7f3cdbf0fae3acc3e383b91e7d33d63eb8efb0f8236fc75987c7266a0ee46a28cd519ba4abc63f8cf526721f647f393311daa4b443e887c51c3e40bc79291a70f023d5415f87bd1cee45ec86c90f90e9a1d3c7e88ef524d632243ee91d90a8214947868ebca2db4d849988da0a62b35c4024931524bd36fe6df87c70baa376a6dfc7d71b7e0ecc8b687d89b7f1f5c6df87c503c64e0495787d11da61f5c902835122da1f6267ac7c7076607b48894efb9df64abc67a87c70baa379267ac7d119ea3bec9578cd519b2436c9b09174a1b73bec07b8cd5255e336467a91751af61f5c86d87bd1a1632dc1a88d451e1a39fc3e692af267e3d4a65bc7d719ea3bec9578e330f9e351466a8cd90fb21e0465b80f722ea1e5486d8d7b1ae61ef46c887cc996f33d477d92af19aa33649b09174a04717642d64d7399aa33746b9507d85da41ea77dccf5234e35147a190db0f7a3c943e68cf51df61df43ca4efb99ea469c7a187d721b61ef46a28e330f9e4da477d82ad056e34a483e8f09017200b481187c707724ce465b872d0e4e38dc67a91a7265245843ec91ef270532de67a91a71e861f5c86d87bd1a8a38cc3e793691df60ab415b8d2920fa3c2405c802d09fe48fc2a087d719ea469c7a190db0f7a351471987cf26d23bec15682b71a5241f478480b9005a408c3e383b9196e357466a8cdd26524e048b087d923de1e0470f91871c0644fc71c90f91daa4b44935902f1f36149475e50dba386436a92ac2ed24a933d667a87d698df39b46378c629e874d849988e5a99eb1f1467a8f431ece342c65887949ecf1f1c75987949e873d0c68587c70baa3d9a685c3b91a15427690391009e871f149b98cf51e86078c78187949e871f1467a8f4326e61e541bf909d0fb2335466e9187242a4c7a7a1c7d126e63d0c99a8f370f7a33d468d87c503c638cc3e78d4519aa33643ca9339255e36bc1739007072e4d8419c833f1cb64a2c8e691269b5f48146d7835126be383c3ec4f4399ea1f449b98d1b0f8a078c71987cf19aa337427f92010f361d943ca9339255e39443de8f43240a41c4817835106b20d5c3e687d90442387c93391871ec6302c9af8ebf0eaa0c8c69f90eb1a5a39cc87b8c771e753d0e27f87d126e638cc3e78d45057a0b9c7a1900720de0e5c7058f710bb21f6419c8d4e99eb1f1471987cf1a8a33ec67a8fcb1da20ee49c092af1ca2396c3de8d7b26c2401c9b48e7f1f1e1f32768ceb30f8d3f2e7e587c70baa376a7e5cfcb0ee63b443ec4fcb8ee61f64685835119ea40648468d5d0f9a1bf433f87d09a170ecc8b687d8a0ff41fc6858fcaa6eb1f1c957933126ea42fa8eecebf23b247748394fe799aa336466e8c7f1d5e42740f68fe70f89436e81490da9c671f4471993511e2635443ec93331aba41ba789ce331e2633bc9578f110fb244f49c08c7f0f8a4b8c8d3878124a53c4e7898e33a6a21f1c71987d11e72337466a93930f2938ce3e38eb30fad36469b48e7e996333bc0f190bca27b0ee43eb50dba34e436a9a8d3510f2a1dcc89e87d6a6a34d443e38eb30fad4d467899351196236443e281e31c65437e3e0833b21bd36466779351196203dc6c8906b0f7a4d446588d450fa238447a38e2303da47bc3ec913f0f0245243cd4f479e8e00bc9ad87cc99630eec1de83b517a232c29a8d3511e8a42640f187c71d661f5a84cd35121321f1c75987d69e4b00bc792912ea1331f147a281ed0fb21e048f7879b19ba336466a90991fd232ec3e287d90f021d943679288a6a33d146df935121761f127a2cf451a2633e43e38f390fae399496e93510fb133e675787d71cca4cec6d54d139a261f1c75987d69a273d147198f451a8a344c67c914b1e11344e7a28eaf0f7a470c9694cf999f23d1475787d71a26337466a8d4526d239fc3e686790fa2499c3ec87d706a23abc9024f459e8a4d9c1dc87d6a6cf1f1c75987d69e8b3d143e387d70fa21e543b98cf50fb23b4479c93669e8b1f5c1d98f450fb133e69b08cf926623dfa889d1610f8d33e66898cf90fb23a6c3e391131b9a3d163b98794a2271f1467c87d90fa2444c9988d50a2273a6c9b0911324be4abc99c51139c22198c8059015222533e674d87c70fae0d441d9908d26b61f32689cd1319f23d143ec8e9b0fae0eb48988e230f8a0d443e39381255e3c1c3e84e23a6c2469c7bf8e23255e45843e3513183da07cc3e387c5234e388a7a2ccf90fb2)) (q (ReplayFast.packedGroup 6 0x358e6b190e8a6274c4c8744f4b9e9643a2862d0c521d14a1e6ed9338a5cf4b9c8744c7f98fe43a28f7d1ef21d1492e6ed924aa0df41bc8744fcf9f9e43a2757ceaf21d13aae6ed8eaa9d073a0c8744e439bb6390a94ac1e921d13ad60cb90e8a22303d4874515981da43a26bbc0f721d1430e07b90e89bfb078c8744ceb83ce43a27c1c1ed21d143766ed90bca2330ebc87450b59bb642d2790c19921d142ce6ed90b29a8335047904f818fa23e0480f87cd0e5e3e0480f87cd0cfe44627c0cf81029e4b848064f81a5c240346ed87d125c23e043e6867f21ba3e0c80a8e850fb24064817814919d61f046fe8dfb1f220d148618d3f0f9e35c46bb915899d743a46ed8e850fb24b8467590b5255e3e043e68d73196219fc80a90bd23de44443a6874f0f8615ec9388eb51929387687491ef1c393e9e9988f9ca6db4b8433f91d10f9933ae6ed8e42a36f46dc80c4ebb86ae1f5a63dc3590fad32361a687d6a36f0d3c3eb4d6b855a1f5a649d0e907661f5a86ec31f0fad3e0e19287d6a3830d443eb521b86461f5a681c31d0fad3e0619487d69f173e2c87452e1a5c243a269bc2b70fad407e15f87d69b1336242a24f8785da3e1a928c5d924a145e68bc901e9e2f40a478b4ed59daa34da8ffc7c119223bc26b9cd7323fd34566bd93610165488e91186f6a353423483887cc9d73376c3de802f1d7236ac3e791a9044201247bd817b213e0e245ff8e732495445e6ed90e91afe1f0c2e59117255e444c8f781e90f8a407468a8f80a22f35fc80a87c30b96396c92f8c83222e15dc80e8e450a12340c90d91ab23821dec7c1879b21ba1d9c6498d6a9a071f0c2bb87d10b96340c29091b721ba18446189037191a31ec75d51758f86172c80e84f50a12396c2bb879326ae1d9c290917521ba33ac6b54e5d9f6a1e5288bd0e924be35c472d8d7f202a4c143e281e91bf636ac3e791171cba3c1c9b6837f25f63c848855117a1d21f140f4838b019a442a9b6d0e90f8a07a42d68f0706fe4baa8c0cdc721d13a4e6e08473010e3a4c75b52f5a1d2470c3de936125ea1f5c6bd857723023d94059901921e241bc07b902f26da445c2a18f830c2611bc7d34e2d89fe172c7164fefa1d21f440cc8fef23de1d9480c8767205e0e8c94a81e31ac64a1c3e14d0b9c2243c480a90e92626402a811d36120454dae6ed90e926d61f5c3b3922f0772342c1de8d2b18424dfc925520f89fe483a917c7d70fa23afc9178f5925364cea9b5c7d726d61f4475f922f26764a6c7ac536ba1d24dac95787d7077a4b343e8536ba3f2396c64f918326d6408e27f9022a6d74dac6ed87951f6a492a8c0cd5d057a46029b5c7d121d23afc9b592db262640543b0536b8fae4dac75f8e510f7a1bcc94d8f811f754dae87483b91aba4cec9174dad9b5a4dac6ac4c7d821e067c0dc5305a60a1f5a7f5d0e923061f5c7f58c7d266a3e5c71a922e98fb2fb46c68d7ea327396c8c9925ea68b42343eb85cb0f860d5c6968d3f057e4cec7b887651d7d464e3eb82bf0f82320c6099193211a40bc99d8fc52202150c29d934518fa321a8c9d08d205e1f5c8c982b921e24cec7c08543198a14ea7e4d0e924fa3f226b3d0e90fae0ee41918d7ea72b423477e9394a2c345848744d5fa4721e6a821c7d7208643a2762c5430a76323463e91da9cbb141c72e8ca0a4c3376c87487d724c20ee476283451c86357c8f7914f0f22359c8c18e8519621f0c3b38def1c3e461c79f8e38a4c3376c87487670eca49848a68d851d7242f48f781e326ea47e470f8c9b26a94dd66ed90e9217a47bc3b38e5b26ea387c7108c9f1c8e4a329bad0e90eca1d9c9aa8c9b9e7e326c71c4d859b0a1f128a6cddb21d24abc1095261a1d2376c3eb876523064cd49178c2124c24d849254ec5a1d2376c6b887d70f9e324499e87bd1d8a45341de87d10f2a19f49ba8c22a29b35c43e78c91267a1ef476287650ece376c874914d0fae359c85e92451cca43a48f79019205e0e8c88181e30f8637a48df8ecf0fa13b166ed90e90fae0ee47628d331ace33248ea90df0f8a03dc66fcf1f0de61bdc66f86cf1d6d33266ae82bd0de5437e86f8f7b19913bf687487d707660d448464f078fa243a43eb93350f261d941d98f071f2e0d442a18efd249943a63e38ddb8baa376c3e84e99a4d6306c74c90e89bb71f5c6ed8db3189a3db479c8d1b266a3acc1088db1077a316496687d90f863d7c3e79325202a1cbc98587cd1d8e3e2480890a49d8f376c6d993351d6631643e18ec71d363134992930b06ae1cbc3e6902d1e720ef46d887d91ebe1f3c8dd8d1b04224b347b68dc51cd61f147e38f410c1e18343b2850b1ef637dc3de8593212e4aac9208d2f23664aea992cddb1b664cd47598db10fb20844763902d0eca37149158f6524c23afc3ae4eb39eda3acc6e290191fde3bf499287c306a21f6486a8794a64b3acc30493249dfb3bf47b84ec78f263acc3eb4fd39fa63b1a8ffcedb23fd4a563e287d9252a1dd464e4da59b4a44cc9584c9d99b632727ddcfbb268d3bee9768d2898a71f3c67182dd18a53f661108fd89c77470c8e3525189fe49429b9cf832519476e7228c1f0fb2476c75d4d1b9a364dca8f8d1f11cb5321e71c8ca9190e38ea6ffd3611bfd3ff681485010ad53f263e88fc91ffa1bca67accf520e21f3267ac7d7057e) (ReplayFast.packedGroup 6 0x3a466a28f7f0f8a3e042ec936125c23b3499887c109fe483c74883e70902462437c86df1add30c66a28f7f0f8a4a543ec8f810bb237f49709019205e47bc6f48ecd26c24cc497187cf26fa30c43e68d6721fe1f0467384ff241e396c3408e9107ce497c8d68f04a1ff3dfc3e292950fb237f48f792e1203240bc7c08d4d0f7a17649b08d452662471c87f84ff241e325c7488f0524bd43fe7bf87c525c247546fd8049252a1f642ec8fd321ea142c7f790fe9a8b4b846854c5da1e2475462e4f7f9b8e1f447bf8d4525c2322c998914b260a35ac05380a50f861f6480c93030eea40bc6208fdb1eee4df47ce8741254a39326a2d2e119164cc46ff92b51ae21f447668d451a9a1ef47848f7e9a8b36ac6a24f7f99164b843e88ecd26624d8472d8c1f1c8a4ad47bf8c2b1bfe35c42ec8dab1a221f3c3e686f3231232843408c81198e32e26a2cfd3266235146158f2099174d849988c8b1cb640742f5925120453c866298c0b0de5494664592512039322e99892e11fa61f046458f211aee42bc6b8914f21823fe408a810902c24a2c8bc87c29acf359c3e6501da6c235dc970901d1ffa4cc499b87cf0fa230be9b08c2f20521ef46b893311fa64b3468887cd04423f241c98e7309fe44040be80ab1ad13ff66bb87d109fe3ff43de8fd30ad644046488e091e423b8461b501da6c2176427f901d22961f0a6bbcd77187e13fc8804c3fa6c235dc97090dd23de30fc7d387d90eea3b143e18cb121f2391460f90af1826390c2ec920f07ce0fd43e6908d205e3b8c7b74e43a5c243748f78d771f4e1f643ba8ec50f8632c464e8cf525c230fc7218c2b0de64db43e84ec589fe45e27d3d36121ba30fc7c187c322f215848574d77a5c2437461f8fd30f824d846bb8f830f8645e48a790ae9aef4b8485a8c3f26c235dc3e68dc71fa61f049b092e1187e42bc8a78e5b211a40bc2ec87d90eea1f447d38ecd0cee2fb47624d779aee3c8c72d4d779aee4b7c3794fa7a6c24b8461f8fa71b16396a7e9d2e11a161f447e985d91b9a4d8493c93311e861f3c1a28339067e1f0481184ff24d615dc2c091010f8615442f6925b23263e0c8e092b2a3271f646b991930f9947167c191c49e8737343e8936126623dfc95a8c2b266547168e091c49fa73f4c3e084ff1fa61f046e6910124a3460c92885eb1e853f4e1a287cf0fa2373464593311b8e4ccc35886ab1fa537366e683450f9e322c74c87d90fa217646e38f9125a61f0c998867d1bfe335c66d857b08be479493891851f424dca6e6cdcd1d321f643e287d11f021f046ed87c30ba6460c6e384ff241e494478d8ef10af6339c85b86771d223c167dc8f0526620fcc1f39003262e1b7c76a91b518561be26edc7c51b9a06749708dfd0f82376c3e7833f067213fc8e291011d2a31ec75d87bd1a5a481c63e8c55252d37369708e990fb21f143e88f810bb237343e091ff20d2408c27f9341241e1f3c77891010f9a0f9c19c833f1f7232ec3c8936b19fe33f468487691972330499585b71cae42342948ebb0a56481c89c532b8fb21f0c2bd8e1f2655373697087c5068a1f3c6e687d1266219f48ea8d5d1c221bca7c8d2e10f8a37f48e28ebb1b993a6674c8c8d0f8a4a541bf8f910f82376c3e7833f213a460c8b1509d8f821f1481184ff213a4baa7c8ce99191a1f141bf8f909d331f1494a9119238b406405690b2a2c71f1494a837f0f8247fc27f92510f9e4404975816518d54b4e33e8fa69b9b0e447c8cf9126c20d143e78dcd068237ec19d92d302fe05ec1a287cf0fa2176469f916325c61f343ec929525ce3aac8e280a51d314b4e61f92d324be1ef47bd8c169d9b40543978d7f0f9942f63ec8f0325c242cc95790bd20e21f34851901f1f02376c3e78d7f1d9a452c68293451af647e46e085972456345483e88291a1e463c637507d810a39cc8c3838720fa49f29a2d2e1229641c43e6912b21664abc8518ddb0f9e497c6b890290f7a08840179345010a026478b909f182231ac69683851ce54d167c090710f9a407c9708ecd1a0a452c3ec93450b1e44243b2936aa68b41c43e692e121664abc3e8925f20521ef40178ddb0f9e1f64851901f204616b40598f0925da4d12682d0710f9a3414851d2e1243635fa682d2e120e21f346bf8d0f25c241c43e6901f0fa23b3489587d9217a376c3e78d0505da087485192011ee21ef463687410e8e4b646ef4d05a5c2452c83490710f9a44ac85992af217a1f6480f8ddb0f9e34146378df9218e0b7482b907b1a521ef403192f6a18f4b8485e8c6f25e2452c83887cd203e1f44766912b1bb61f3c9008f711d7e431c7db8c6d25b2435c79b92070bde1ef462a8f51805e49de784927698df41c43e6901f1bb61f3c6bd91c30f7a08840178d1520f60b749008bf717e631ba682c7cd1bb61f3c69f8c6b1a5a34148e187bd005e345483d82dd1ea134161c28d051a024bc46fc857f24f640ca94dc7d10cfa402c80a8d7e9bb71f449708d0b1922376c9578e8a9bb74b8468592cca1d343a46ed82129d473a8c87451139bb6444a7d4cfa921d137366e690e8996332c487453399bb64ce2610cddb267144b66ed912c9b8f371c87452cda59a43a26ebcdd721d142f66ed90bca36346c4874527da4fa43a29aad35521d13c0e78190e89d0b376c7425031a06243a2981d30321d1))) (q (q (ReplayFast.packedGroup 6 0x42f2914d1d5245135268ea8d48a247475489150a7a3aa429a6fcd1d51bf1347e8ea8d1e9f1b47547c64fdda3aa3f72949d1d525253fb68ea8feca34747548d14e9da3aa3a72743d1d51d0d408e8ea85a6a4ff47542d55255a3aa16b26cad1d51b2947468ea85a2a337357480f919aa25b44b48e84e67a3aa47e47334d379a6e49528e8c7c123a24b848ea8f8b0f2639743b38c9326624d8472d87d924fe4dfc6958c9f204547468e890710f9938b68ea8e2ca5971f446a293311a161e543e686b50cfe4b2a621cc4317fe4bca90dc6e90f46389a72ece5d2495475683891d50f9a42346bf901524364a6c3ec91c1260a1f0c6c387c1247e371c1cc839d07360df41bf91071ff61f140858d750aee06e469491830b96306c8f6901b1d1e1ef26e3d1d50f9a361c3e0923f1b8e35fc80a8f0a9b8f48fc8ea87cd1afe40546e38ce31b561f3a6e3d23f1b0e1f048ea87cd211a4a6c3ec91c10f864c147fd8dc70372047474291830b9615dc61c4dc79b8e361c3e091d50f9a423494d87d923821f0c6ff87d11afe486c8179377203e3cfc84991830b96445c8f68dc11c7647e43de87cf210a19f49578d5ea47f460c3c94d879bfe361c3ca8fb52495361e6c391d50f9a35fc80a923f1b561f3a91fd29b0fb248fc94a87c523aa1f3484687d11afe40548e087c309fe4c1481792fb0f22402c98992cd255e3f142bb85cb1d063a4c2d7523f8f9a3cfc8ea87d11afe4054846929b0fb247043e184ff247e38a4982921b26ee43747578c911b0e3ed48fb91e324023f143de91df0442043c84f90eb17fe39ca648d1d51d5e437427f87cf192219f48438db91f82478c9008e3e9b0f460c3cd529ba3aa1f346bf901525363dc43d391830f354a6e6ff91d50f9a4a6c27f8d7f202a423480f8d870f9e3a543de91c700e600bc11080b3188a3dac7da924b25f635646b88f17213e043c62e8bff1df53dae8c1879a9d2b47543e6929b1d2a3dac63f8e509d2b37fc8ea8d7f202a1f446c387cf1f6a492c74a8dc7068a4b341cb92af20ad3dae94d91d50f9a35fc80a908d205e38e47b58c84a5371f3494d8dff203e42143de8f210f8247549bb87d125b2423488983a323de35fc90d90151b561f3c9768d2d1a7e42d4818850d22e648da85ad1d5216a30748468dff26ee407c98492a3185a338c60681c5070e3692818d1d51afe405479f923f0f86460c81852ed9bfe47546bf90151b561f3c80f90850f7a42348898f21205e3cfc6a592ed261245f491b923f0f86446c3748f4aa2fb37fc8ea8d7f211a407c79087c1202a36ac3e792fb25da45f412282472612352c84287bd26ee4b6485a9113183a0e8c8f78f3f1b161f146108ceb0f86472c91f90f70b3a40026c5ced923aa35fc80a87d1211a40bc79f87751b16391460f8f6f1c72387c8d59237239a1e6a94dc7cd1e421f046e391d51afe486c9bb92af25361f3c1a291c725f63d0466d8cd31a86461c93e82dd1a5235d46968ed91bc21dd48c1879a9bc337848654f418f9a1f0494d87cf238e47546bf90150fa246ac6e392af1e823cfc8f38cf50f863dc43a0874f246e48fc1f291b51db1479e3e687c125361f3c8e38f21068a47546bf90150fa246ac957921b26ee3cfc8f390771ae230647b88feb0e82394c91b87c50eea1e6c76c8da11c8a47327f5d1d50f9a1f443e08d7f202a4abc94d87cf238e479c83b8d711ee21d447f58c0b1e420d146298c19235644448ac8dc7211a4ddc80f8f3f0a16042c62e908b1d6a05ac8878c7307263f7a887c7cd1bfe4bec1a2901f23aa0e5c887825704c2099c8e587db1cda484411b933d0165422e80a902f21ba422c8f783a30f8a1dd471c879b0dbe36848e6c76323b93fae8ea8d7f202a402a94dd1d525353c868c18792a67b47546bd80731ff641dc3de8d71267a3c843e782dd24f93f166ff901f23aa1f447668f3f09fe48fc71491f70165475697091830f2537fe6a291830f253cfe79f8dff20e21f3279fd1830f2543c695792049bff4b848e84d0b9a1637fa93fd27f0f2937fe6ff86b10d5645b43e89361203e3514878921b1bfe3cfc8ea8fc50f8a1aac35893311cb617647f587c11bf61e548e687c51f6a33ec70e910a9fd71e4c3b284ff1b1a3fac78387d89bff17649b08d45266237fc3e292b5203e1e4c37c8767230e45b43ec8ced20de45d26ffd01f1f8a351499893611bfe396c6b88c83201a40643e89015205e1e4c37c933323121d9c3798cf719521f3c6b68c0b090a0fb480187bd198e36242c88ca1258a02949434e858f8a3a140b592e69a8b35143e852838f9a340c9418ef29a8b4b846a291d5203243c47bf87c51f023b3499893610bb235343de8fd30f86471463d8dfd26724df405287c123fe4d0427f87cf217a3cc46b38f87263247c26a2cd452662357480f87cd0cfe1bca7e9cf7f0f8a3e049708d451fa643c48ea8c3121ba4df43e091ff1d224d043e787d91ace46dc1bf8c2f1ce6481c79d537da5c23dfc3e290b30156029486e8f811d9a35342ec936126623f4c9be87bd0f8a497c6b890f502d6316c6fd50f59ae2455487a811d1ef616b4935927aa6fb4d849a0817d0f9a3c5c92f4c31a5c2406481791d51efe1f147c08ecd1a9a1ef42ec93611a8a4cc47e991ef1bfa4a546f487d918623a449be87cd214637ec9718f4f0f9e471c92f92611b29) (ReplayFast.packedGroup 6 0x4abc61087c30b961f44708901f0f9a19fc7e8872f2046466c71392492436387c3d585171ce943a674392e11bfa4abc610912d0fa231fc79590e9202a496c9a487411eb21ba487750e99d0e48bc3e792e11bfa4abc61087c30b9643a48aa8e53214d45563e8867f20153cae3e185cb09ea3caa6fed0710f9a37f48aa8e8b0f9e3a743e192e11a8a0d1480f8c9524be470c6e087bd230e49f48a5802f1a6e0b7493b4e9da45e3fb474587cf0fa241c498887cd1bfa407c8aa85cb1d3a474493f90b11fee1ef46bd8dc124d63eec01780491a6e2fdc8658d031ef5365691787bd044200bc2e58d95234635ec68a8ce7213e3f5c6218e6e9d171f4483887cd1bfa4554745531189ea394c97187ce9ca73a1c3e685070f7a00bc27f850b203e4b841a280492506394a6fecdfd0a0e13d43de92e3262137f6743912d1e0637f43e185cb23de4b843e89313203e3cac6734fd19fa21cbc33f8e26a2ab41c48aa50239d0e30843e18e270b963f4481151558f9a407c8aa90c31a3e470c7b24d1f9d0e48bc7818dfd0f86172c9898d1f19cd4556917915523f2396c64f8df8a2ab48bc3e89155068a1f3c33e8ff50f3545563e6901f1ae21f448aa8d7b238637043de9267005e19f47eb8d150f9e0bb416e8fd8a2ab3a1c97091550f9a4cc42e587c3225637ec9178fed1d0e37f49708e5b1bf24bc4975910d1f9e452c6a09186a2ab3a1c3e6901f0a0e13d48aa87bd1bf600bc97192830f9d4cc691791d0a04748bc8fc857b204548be3b3922f255e4cc48748fb51fde444a7dad3310eca3ed43ec8d5723821f0c83885cb17da1f327dac7d11d0e1d9491792af2662355c7da87911d5630848178eae9f6b4cc47da8794a6634cc491792af1f164b848d887d0a66348bc99892cb25c23972965d2af0f8243a48898fef9d0e4a543ec8fef203e41c43e64fb58f223ed4965924aa45f48bc3c890431a16324c3e887d90ee61dc472e93610bb24dfc72d8d2b193e495427a8fd124b63dc2685d22f1f6a1e448218d0b24952fb63e084ff17da36346bf4d0ba6c217646858e5b0f9a0fd46348f8ea45f1f4491787cf0cfa1e549708ecd201540be81787c2a45f48bc3ec8c931a7e1d9476690c3240a47043e185cb0f2a44b473987c109fe3ecc8804e739d0e3fb41bf91c119264c1494a834520e239cc3e68c01203e445c80d8d149a7f3a1c7558794a45f3a1c91787c11a7e4a546498ecd260a42cc8619205244632341cf867f1d7e2ffc9254d3f9a7e4b843ca4d3fa25a3b3469f90bd1f6140be74391ef0b9640bc6b18de924c93ec63b28fb10e823dc27d8c5cb1f6238642c8859b1fa24a348208e5aa17b3a1c91787c1229637f485e92051d763afc3ca4d3f9d0e48bc3e087c3229637f485e92051d761e5475fce871fda3b343b283451ee241c475f87cd1a7e428c6968dfb070a420a917ce870f2a44b49708ecd0eca48bc683907122ba1f343e18efd23a93a1e3e28fed9fda1f643ba8e869ecb1ef40178f649d0f3fb47438cd9255e337471c91ef22c24b843ca4cdd99ba1f34817908d25c21e5266cce8719b23fb47ee8f5b1ec64d546748eb69eb73d6c97087949eb73a1c7ad87c30f363fb43ec87d119ba1f346859377272a452c80f91ef22be42f466f86f90cfa1e543e792d924fa0b741768f510fa23fb43ec879b1eb633743e6912d0f863a1c9ca91ef217a337c340861b211a40bc766874d1fa21ef48e18ed9183e476c8ee91d920fd457e3e8879b1fda1f643a38fd10eca457a743cf5b0f863f747f687d91c3e1e549708e870f5a327461092af19b53a1e3ca92e10fa23fb43ec8fdd1d9a387c66d86e91c4d3d6e66c8fed0fb21f447ee8cdd0f9a172c30a8f5b0dae3a1c7e88f77211a4b843ca4f5b9fda172c66c87d90fa23f747ad8d811fa23a1a66ccfed0fb23f7466e87cd19b233d4367916d0f86185471c902f211a4b8472e51d589fe47527eec7670f3547566fe91d49ceb39d43ec8c7f1c721ba46734e758ece4b843c94cdd8fa21cbc33f900a9fdb3fb43e84cdb99b6337475b4fed9fda39d43e084ff1fba1f0c77e90710f993f762e58fdc9ceb39d47f68c9323023e0c83887cd211a445e646902f225a324c85191169ceb3fb464991811f0639d488992af203240bc8ba4e75a30239d46498f830f861d947f685cb1f1a4d5c29090c5205e46a27c1cc931f06470487891129fdb3fb473a859b0b2e164c6d68fed0f8239d42cd8c931d9a165c8378d591f72304c97a506f992646043e191c124093fb664991811fda1f0c7c18efd20de444c3e68d5d255e3d4a7f6ce750eca39d47f68c93225a166c6bd8ecd19261ef47d88d4b201619fc33e87cd0f9e407c6bc8049248d39d673a91a71fda1ef48c08c6b1db61f0c2e591230aee49fc71687c10fa24dbc8968d7b1a92399c6af91ef252a3a8c996919b0dee3b5c81b4d5f98d63abc6af4e759fda1ef48c08c6b1db61f0c2e591230aee49fc71687c10fa24dbc2848d491cea3ea47578f1ea6df19fc33e87cd0f9e00bc9b74fa99cea1f0c2e591ef252a3a8c7d48e251c324cb474f86f898d744643c952fd8f7a088497e8c6b17e62fda76dcf8321663bf49578cf51cce1f3476d87d123023d4a5ffcd0b0f9942f67c590c322253fb67f687c31f06324c85e92af222542f63e88fed0f8647046499019a032384490251d5a3aa)) (q (ReplayFast.packedGroup 3 0x4a546499113255e35148e087d11bae48126a2ce871fda48bc6fe87d90f86351475592af252a3c0c1bf91190b961f4488d87cd2146407c6bc8dfb25d649fc72987cf0cfa1e6c6fc8d4923f248e293fd22f24fd446e3e8867f0e5e446a6a2d22f0f2537f691787931bfa35142e587c31d0e4a547818f830fa135167438dfd1a8a3aac95792951e0644643e891d11af6470c8fc8d730f9a3b349bb9305203e406c75c8d14a3a31f448e88fd12016359a7e8c7d11fa24c428e8d22f23a137f66fe90a30f9a1f44805c67f25c23b348054dfd9d0e1f44970912d1bfa4abc63f8c211c223cac97190e89c233a1c89692e11bfa) (ReplayFast.packedGroup 2 0x41c46fe922f1d0e47fc3e7522fa45e4b843c94e87a45e3a1c94a87cd0f26407c3e18efd23a9407e91792950f9a407c3c990a3225a13fc2e592932452483c3de8d7b1c5234dc94192fd245e37f494a8e871fda13fc2e5927f24d64a4c3e887931ab235c48808d95240e4b9c3ec52958f8237f67438dfd0fb2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x12100100210000000102102000000000000110000000000001100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12100100210000000102102000000000000110000000000001100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x12100100210000000102102000000000000110000000000001100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 60, 112, 116, 169, 176, 181, 188, 220, 225, 236, 248, 253, 256] 0x12100100210000000102102000000000000110000000000001100000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 58 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
