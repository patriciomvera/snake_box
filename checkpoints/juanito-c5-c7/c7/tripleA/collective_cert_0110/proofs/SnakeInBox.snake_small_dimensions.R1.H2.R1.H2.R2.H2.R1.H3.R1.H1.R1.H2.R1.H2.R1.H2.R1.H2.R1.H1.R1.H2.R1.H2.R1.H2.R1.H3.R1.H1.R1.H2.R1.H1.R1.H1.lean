import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1322240c809)) (.fork (leaf 0x14e23c44887) (leaf 0x150870))) (.fork (.fork (leaf 0x18220420821) (leaf 0xf7de825a)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xced96242)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x13a8c4)) (leaf 0x1f23c474869)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xb65652c8)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x10c611266)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xe1dbc24e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x13e6754e8)) (leaf 0x1fa3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1d638c35863)) (.fork (leaf 0x13a2344280d) (leaf 0x2b7))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1025fd260)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xd95ab248)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x13d8ca)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0xc157b2f4)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x116e2626c)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee5d5254)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x1546a128e)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 20 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 8 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 1 6 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 14 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(prev h 40 5 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(inc h 11 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(prev h 4 7 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 29 3 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(inc h 46 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x17626c1d81b)) (.fork (leaf 0x117189) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xfbdf03de)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd45a1246)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xd219424829) (leaf 0x129e4c276)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xbb56f2dc)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x111e1c268)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x14968b288)) (leaf 0x4007e8fa1e83b06e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x119882)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10760740c)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xdd5b3364)) (leaf 0x1131ab)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13466127c)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xc7d8830e)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11de34270)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xf35df258)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x106181) (leaf 0x1626bd296)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(cycle h [13, 29, 77, 93] (by decide))⟩,⟨(bitC h 3 1 5 (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 21 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 34 6 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(prev h 3 2 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 43 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 12 7 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 37 6 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 31 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 19 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(bitC h 63 0 2 (by decide)),(inc h 50 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x3205c0a813)) (.fork (leaf 0x1922a444885) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x12e82c)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xd1d9c336)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x13b846)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xb8d6a2d2)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x10e615266)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe55c3250)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x143856)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x19a31446885)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x105603404)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xdb5af35c)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13165b27a)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xc3d802fe)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11a62d26e)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf0dda256)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x15b6af55c)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(prev h 2 4 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 15 2 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 42 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 24 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 12 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 7 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 5 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x19231c24847)) (.fork (leaf 0x15a2744688b) (leaf 0x15787e))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xd65a5348)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12c6514a0)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x11d80a)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x11462126a)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xeb5cf252)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0x14fe9828c)) (leaf 0x1fe3ec6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x11a804)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x109e0c416)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xdfdb824c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x137e6827e)) (leaf 0x4007c8f61e83605c078)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xcb58f240)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x139842)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xf55e33c4)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x18a23444885) (leaf 0x1696cb29a)) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 35 4 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 28 5 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(inc h 45 5 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 13 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 38 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 19 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 66 [68, 70, 98] (by decide)),(inc h 52 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x12223c0880f)) (.fork (leaf 0x15226444887) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf8dea25a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xd0599244)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xea19431845) (leaf 0x125643274)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xb7567236)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10d613266)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe3dc024e)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1428d4)) (leaf 0x1fe3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x15229444885)) (.fork (leaf 0x15a2744680d) (leaf 0x2bf))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x131832)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x12581a)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13065927a)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc257d23c)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x118e2a26c)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x12b8a6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1576a7290)) (leaf 0x42004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 20 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 9 2 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 33 4 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 2 1 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 5 2 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 29 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x15229c14827)) (.fork (leaf 0x1962ac4788b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xce12423807) (leaf 0xfcdf23e2)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xd55a3344)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x13c848)) (leaf 0x1131ef)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xbc5712e0)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11361f26a)) (leaf 0x3bc3f86f8da1ac3384f05e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xe95cb252)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x14c69128a)) (leaf 0x1fe3ec7b8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xb1d5c2b6)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x108e0a412)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xdedb624c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x13f84e)) (leaf 0x1f23d46c879)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc958b240)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11f637270)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf45e13c0)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x165ec4298)) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 10 5 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 35 0 (by decide))⟩,(bitC h 54 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 28 3 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 44 5 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 25 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 7 2 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 19 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 51 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x13225c0c817)) (.fork (leaf 0x15226444809) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xfadee3da)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xd2d9e33a)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x128e4a276)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x11c808)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x10fe18268)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xe6dc6250)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x146685286)) (leaf 0x4007e8f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe3dc5f8b7)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0xda17426845) (leaf 0x106605408)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xdc5b1360)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x13365f27c)) (leaf 0x1141f7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc5d84306)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11c63126e)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf1ddc256)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x15eeb6294)) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 21 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 34 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 42 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 24 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 37 4 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 6 2 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 30 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b634c2d853)) (.fork (leaf 0x15a2744888d) (leaf 0x158900))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1005f925e)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xd85a9248)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12d6534a4)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xbf57723a)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11562326a)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xecdd2254)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x1478de)) (leaf 0x1fe3bc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xb45612c0)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x10ae0e41a)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xe0dba24c)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x13a66d280)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xccd92242)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x12263d272)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x12d8aa)) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x14f86e)) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 22 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 11 4 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 35 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 4 3 (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 28 7 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 1 2 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 13 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 8 2 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 32 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xba1340e80d)) (.fork (leaf 0x18e25c47887) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf85e925a)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x122814)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x124e42274)) (leaf 0x1e23a464869)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x11b806)) (leaf 0x1ae2dc4b887)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x10ce12266)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xe2dbe24e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13f6774ec)) (leaf 0x1fa3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1021fc3c877)) (.fork (leaf 0x15a2344280d) (leaf 0x2bb))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1035ff260)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xd9dac248)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x12fe5827a)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x11e88c)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x117e2826c)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xeedd63aa)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x148860)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 20 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 75 [67, 91, 107] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 40 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 29 5 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x10218420821)) (.fork (leaf 0x15623c4688b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xae12423807) (leaf 0xfc5f13e0)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd4da2342)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x12a64d276)) (leaf 0x1e23bc5786f)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xbbd702de)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1358ba)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1298a2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x14585a)) (leaf 0x1fe3ec7b8ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xb0d5a2b2)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x108609264)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x12689c)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x134e6227c)) (leaf 0x1f23d4748d9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x120810)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11e635270)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf3de03be)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x14c8e8)) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(prev h 21 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 10 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 34 7 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 0 2 (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 25 2 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 7 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 31 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 19 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1322540c815)) (.fork (leaf 0x15226448889) (leaf 0x153876))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xfa5ed25c)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xd259d338)) (leaf 0x15229442825)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x128649276)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb9d6c2d6)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x134838)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xe5dc4386)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x145683286)) (leaf 0x1161fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1422744c895)) (leaf 0x1a22844888f)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x105e04406)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xdbdb035e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x13e84c)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc4581300)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11b62f26e)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf15db256)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x14a8e4)) (leaf 0x60040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 21 2 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [84, 66, 18] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 2 6 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(prev h 15 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 42 5 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 72 [71, 80, 104] (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 5 6 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1aa34c2a853)) (.fork (leaf 0x13a24446885) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd212423845) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xd75a7248)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12ce524a2)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xbe57523a)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x114e2226a)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x12a8a4)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x150e9a28c)) (leaf 0x1fe3dc778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xb3d60234)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10a60d418)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe05b924c)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x140850)) (leaf 0x4007c8f61e83a06c078)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x121812)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x10c15f) (leaf 0x12163b272)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xf5de43c6)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x16c6d129c)) (leaf 0x3205404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 11 2 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 35 5 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 4 1 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 28 6 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 45 7 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 1 1 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 13 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 32 3 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 19 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x15e23c1780f)) (.fork (leaf 0x15226444885) (leaf 0x152874))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf95eb25a)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xd159b244)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x126645274)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xb8569236)) (leaf 0x13225444819)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10de14266)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x128820)) (leaf 0x1141b3)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x14267d284)) (leaf 0x3f43f87d8f21d43685d07a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13a25446885)) (leaf 0x11318d)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x104e02262)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xdadae24a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x130e5a27a)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc357f2fc)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1378be)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x157ea854e)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 33 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 2 3 (by decide))⟩,(up h 76 [74, 68, 12] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 41 6 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(bitC h 5 1 3 (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 24 2 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 12 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 5 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1021fc2083f)) (.fork (leaf 0x13a23445885) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x12f8ae)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xd5da4346)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12be50278)) (leaf 0x1181ef)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xbd5732e4)) (leaf 0x13a26c4581b)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x113e2026a)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xea5cd252)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0x14d69328a)) (leaf 0x1fe3ec778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xb2d5e2ba)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xc214426849) (leaf 0x10960b414)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x105177) (leaf 0x136e6627e)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xca58d240)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x11fe38270)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf4de23c2)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x14621441803) (leaf 0x14d8ea)) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 10 6 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 35 3 (by decide))⟩,(bitC h 54 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [78, 69, 13] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 28 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(inc h 44 7 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 0 6 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 38 4 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 19 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x14226410819)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x154878))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfb5ef3dc)) (leaf 0x1ca31442845))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x123896)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x12964b276)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xbad6e238)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x110e1a268)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xe75c738c)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x1448d8)) (leaf 0x4007e8fa1e83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23a4688c9)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x106e0640a)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xdcdb2362)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x133e6027c)) (leaf 0x1181f7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xc6d8630a)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1388c0)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf25dd3b8)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x14b8e6)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 34 5 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 3 1 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 24 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 37 5 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 6 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1ca38c32863)) (.fork (leaf 0x15a27446885) (leaf 0x2b3))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1015fb260)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xd8daa248)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x12de544a6)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xc057923a)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x13683c)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xed5d3254)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x153ea028e)) (leaf 0x1fe3bc5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xb55632c4)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1338b6)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12781e)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x13b66f280)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xcdd94242)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1c220430859) (leaf 0x12363f272)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xf75e725a)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x16fed829e)) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 23 2 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(inc h 11 5 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 35 7 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 4 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(inc h 46 6 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 1 4 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 20 3 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x11e22c0780b)) (.fork (leaf 0x14e23c43883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xf7de83ce)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xcf597242)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x124641274)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb6d662ca)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xba15429815) (leaf 0x10c611420)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xe25bd24e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x13ee764ea)) (leaf 0x1fa3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1021f43c875)) (.fork (leaf 0x19a2b446885) (leaf 0x2b9))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x102dfe260)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xd95ab354)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12f65727a)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x11e80c)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x11762726c)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xee5d53a8)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1546a1540)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 20 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 8 7 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 33 2 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 1 7 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 26 3 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(prev h 40 6 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 11 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 36 3 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 29 4 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 46 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1422741081d)) (.fork (leaf 0x13623c4688b) (leaf 0x15587a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xfc5f125c)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xd4da2246)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x129e4c496)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xbbd70238)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13583a)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x129822)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x149e8c288)) (leaf 0x4007e8fa1e83b06e0bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xb0559232)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1328b4)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x12681c)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1346614c0)) (leaf 0x1f23dc7a879)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xc8589310)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11de34466)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf3de0258)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x14c868)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 21 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 10 4 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 34 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 3 3 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 43 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 0 1 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 37 6 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 31 3 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(pinD h 51 0 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1a624c29813)) (.fork (leaf 0x15222442809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x12e8ac)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xd259d244)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13b8c6)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xb956b2d4)) (leaf 0x14226444819)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10e615428)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe5dc4250)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1438d6)) (leaf 0x1141fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1d232454889)) (leaf 0x1a22444788d)) (.fork (.fork (leaf 0xda14426845) (leaf 0x105e04262)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xdbdb024a)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x13165b4b4)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc458123c)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11ae2e26e)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf0dda3b2)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x14a864)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 9 6 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 2 5 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 42 1 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 72 [71, 70, 104] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 36 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 5 6 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 18 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19a32c2684b)) (.fork (leaf 0x19a2744688b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x107147) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x124898)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12ce52278)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x11d88a)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xf216424819) (leaf 0x114621440)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x12a824)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x15069928c)) (leaf 0x1fe3dc778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x11a884)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x10a60d264)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xdfdb836e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x13866927e)) (leaf 0x4007c8f61e83a05c078)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xcbd90240)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0x10aa13) (leaf 0x120e3a272)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xf5de4258)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x18a25444885) (leaf 0x14e8ec)) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 35 5 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 28 5 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 45 6 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 13 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 38 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 7 7 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 32 2 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 66 [68, 74, 98] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15224444885) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xf8dea3d2)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xd0d9a244)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x125e44274)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xb7d68236)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10d613424)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe45c124e)) (leaf 0x3643c85b0b416628849032)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x141e7c284)) (leaf 0x1fe3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19231444885)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x63e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1318b2)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x12589a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1306594b0)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xc2d7e23c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13783e)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xefdd8256)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x157ea8290)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 20 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 2 2 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 14 7 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 41 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(finish h)⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 36 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 5 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 18 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xfe1dc1f837)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x15687c))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x12f82e)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xd5da4246)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13c8c8)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xbcd722e2)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xb215424819) (leaf 0x11361f43c)) (leaf 0x1151df))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe9dcc252)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x14ce9228a)) (leaf 0x1fe3ec778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb255d2b8)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10960b264)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xdedb636a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x13f8ce)) (leaf 0x1f23a46c879)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xc9d8c240)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11f63746c)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf4de2258)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x12621441803) (leaf 0x14d86a)) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 35 1 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 28 3 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 44 6 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 13 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 31 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xc216410819)) (.fork (leaf 0x1922a444809) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xfb5ef25c)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x123816)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x128e4a492)) (leaf 0x1e23bc738af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x11c888)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x110619268)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0xe75c7250)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x144858)) (leaf 0x4007e8fa1d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1c2364688c9)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x106e06262)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xdcdb224a)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13365f4bc)) (leaf 0x1161f7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xc6585308)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x138840)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf1ddc3b6)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x14b866)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 37 4 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 6 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x19a2744888d) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1308b0)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xd85a9350)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x12de54278)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xbfd7823a)) (leaf 0x11519b)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x115623444)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xecdd23a2)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x15369f28e)) (leaf 0x1fe3bc6f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xb4d622c2)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x133836)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xe0dba372)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x13ae6e280)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xcd593242)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x122e3e272)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xf6de625a)) (leaf 0x1101bf)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x14f8ee)) (leaf 0x6a0940a805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 11 4 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 35 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 4 4 (by decide))⟩,(bitC h 12 1 4 (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 28 7 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 17 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 46 5 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 1 3 (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 13 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 8 3 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 32 6 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 20 2 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xda1341680d)) (.fork (leaf 0x15222443885) (leaf 0x151872))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf85e93d0)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x122894)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x124e42482)) (leaf 0x1f23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x11b886)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10ce12422)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe35bf24e)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x142854)) (leaf 0x1fa3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x2bd))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x103e00260)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xd9dac356)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x12fe584ae)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0xc1d7c23c)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11862926c)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x12b826)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x156ea6290)) (leaf 0x4007f8fa1ec3b86f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 20 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 33 3 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 11 7 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(inc h 5 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 29 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 47 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1c628c31823)) (.fork (leaf 0x15626c4788b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xfcdf225c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd55a3246)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x12a64d498)) (leaf 0x3dc3f8778ea1cc3385706e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xbc571238)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x112e1e26a)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xe8dca252)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x1458da)) (leaf 0x1fe3ec7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xb155b2b4)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x108e0a264)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xde5b524c)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x134e624c2)) (leaf 0x1f23d474879)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x120890)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11ee36270)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xf45e1258)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x1656c3298)) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 21 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 10 5 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 34 7 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 3 4 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 28 2 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 16 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 13 2 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 37 7 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 31 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 51 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x13a2540e815)) (.fork (leaf 0x1922a44c889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xfadee25c)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xd2d9e244)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x128649490)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0xba56d2d8)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x10f617268)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xe65c5250)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x145e84286)) (leaf 0x1fa3ec7a87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x17e2ec5b8b3)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0xda1742884d) (leaf 0x106605262)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xdc5b124a)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x13e8cc)) (leaf 0x3ec3f87b8f21cc3585b076)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xc4d82302)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x11be3026e)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf15db3b4)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x15e6b5294)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 9 7 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 34 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(prev h 2 7 (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 27 2 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 42 6 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 5 7 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 30 6 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 18 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ae34c2b853)) (.fork (leaf 0x15a24446885) (leaf 0x158880))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xffdf825e)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xd7da8248)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12d653278)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xbed7623a)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x114e22442)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xec5d1254)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14785e)) (leaf 0x1fe3dc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xb4561234)) (leaf 0x16e2644b887)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10ae0e264)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe05b9370)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x1408d0)) (leaf 0x4007c8f61e83a06c0b8)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x121892)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x121e3c272)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x12d82a)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x16ced229c)) (leaf 0x9211404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(inc h 11 3 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 35 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 4 2 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 28 6 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 17 2 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 1 2 (by decide))⟩,(up h 75 [76, 67, 91] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 13 6 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 32 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x19e23c2780f)) (.fork (leaf 0x19226444885) (leaf 0x1528f4))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf95eb3d4)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xd1d9c244)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x126e46274)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0xb85692d0)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x10de14426)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1288a0)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x142e7e284)) (leaf 0x10f1fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x15a29446885)) (leaf 0x11e22c4380f)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x105603262)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xdb5af24a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x130e5a4b2)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xc3d8023c)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x119e2c26e)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf05d93b0)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x15aeae55a)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 20 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 33 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(prev h 2 3 (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 41 7 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,(up h 71 [69, 67, 7] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 36 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 5 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 30 2 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xa213424845)) (.fork (leaf 0x15a23445885) (leaf 0x188f0a612))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xfddf425e)) (leaf 0x1b632c4584b))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xd65a5246)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12c651278)) (leaf 0x1e23bc748d1)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xbdd742e6)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xc216424819) (leaf 0x113e2043e)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xeadce252)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1fa2043e86d) (leaf 0x1468dc)) (leaf 0x1fe3ec7787f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xb355f2bc)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xa213424811) (leaf 0x109e0c264)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xdf5b736c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13766727e)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xcad8e240)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11fe3846e)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xf55e3258)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x12a23444885) (leaf 0x168eca29a)) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 22 2 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(inc h 10 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 35 4 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 28 4 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 62 [64, 54, 126] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 127 [125, 119, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 38 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 31 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 66 [68, 70, 74] (by decide)),(inc h 52 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x13a26c0e81b)) (.fork (leaf 0x113189) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xfbdf025c)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xd3da0246)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12964b494)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xbb56f238)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11161b268)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xe7dc8250)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x148e8a288)) (leaf 0x4007e8fa1e83b05e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x119802)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x107607262)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xdd5b324a)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x133e604be)) (leaf 0x1f23dc7a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xc758730c)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11d633270)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x12c828)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x3004004087e0f81e038060) (leaf 0x161ebc296)) (leaf 0x78070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 21 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 10 2 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 34 5 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(inc h 3 2 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 43 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 12 7 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 37 5 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 31 2 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(low h 64 [63, 62, 60, 56, 48, 128] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 55 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce38c33863)) (.fork (leaf 0x19a27446885) (leaf 0x2b5))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x101dfc260)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xd8daa352)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x13d84a)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0xc0d7a2f2)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11662526c)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xeddd4254)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x153ea053e)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xb5d642c6)) (leaf 0x16e25c49887)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x10be10266)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12789e)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x13be704de)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xce595242)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x13a844)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0xf75e73cc)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x1706d929e)) (leaf 0xb21240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(prev h 11 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 29 2 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(prev h 46 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 1 5 (by decide))⟩,(up h 75 [73, 67, 91] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 26 2 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(prev h 39 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 8 5 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 20 3 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25d44ad8dcd119623746e788ed11fa24426e9c98f131a20744994dd1931e26344b1882312c9373e6db8dbb18a636d44c7898d12b625744a4894b127a24a46e688cb11ba23b447e890d120a241c06484bd0f9537364a58949131e263446188c5019612fc3e54dc59b9237144c54dc992fa36344bf4dc59b8a36fc6e1897912f6258c4b28dc9121e24b4627895b1b97252440f894a989f313c4a04dc992ca258c4828817120d370e6df8dc3122936fe6df8db511fd36fe6df8c5311dd36fe6dd8dbf11bd37166db8dc49b7736dc6dd88cc9b6f36dc6dc88b89b6f36dc6e38db31146229444c889b111621dc43887f910e537166e28dbb1b7e370c6da8c5312c2313c4a0895f1296252446688df11de23fc48a892d121e2444482890711fa23b446e88cb1186231406684c10f95313e6e18db71b7236ec6df8c531b6a36f46278dc11226228c49588b91286233449388df121e23bc47f4dc39b8636d44804dc39b86314c4784dc39b7e370c4704dbf9b7636fc4684dbb9b7636e445d4dbb9b6e36ec4544db79b8e36dc4464dc7910a361c4434dc19b8224ca6e2cdc51b6a314c6e18dbf1b7236ec4a28947126636f44958c4f1226240447888e111a222ec4538dc19132200444d4c4f9266241440a89069b7b24cc48d8819123937166e28dbf1b8636d46298db91b6e24bc498891b123a36f445d88d111c223c44808913122a241447f88ef11be233445c8c4f111a228c04a8898989f221462788869b7b36ec6db88a71152226c4468cdf110d37166e28db518a6370c6df8db91b7636dc6d989171232241448088f111c2233c46888c31176229c4548899111e004443888769b7f36e46df88bc9b7322c46c488b29b8b36d46e289029b6b23d46c988f69b8b314c6e288f298a723946c588e69b8b370c6e288e29b87370c6df88d311aa230c45e88b118a622ca6e2cdc51b86235a6e2cdc51b6a23026e2cdc51b7222ba6e2cdc51b7a225a6e2cdc51b82220a6e2cc49188e21ba6e1cdb51b7e22fa6dacdb91b6a22b26dccdbd1b7222526decdc11b7a22026e0cc47188a21b26dfcdb51b7622aa6dacdb91b6a224a6dccdbd1b7221fa6decc45188621aa6ddcdb51b6e22426dacdb91b6a21f26dccc43188221a26dbcdb51b6621ea6dacc41187e219a6d9cc3f187a21926d7cdaf181536c66048daf8fc2301a6d1cda315f936b66d18afa9b57368c57c4da99b462bda6d3cda315e936965798da38fae2bc26d0c0091082002a6cfc009107e002a6cec009107a002a6cdc0051072001a6ccc005106e001a6cbc005106a001a6cac009104e002a6c9c0051026001a6c8c001101e000a6c7c001101a000a6c6c0011016000a6c5c0011012000a6c4c0011006000a6c3c0010ffa000a6c2c7e30fb21fc26c1c7e10fae1fba6c0c7d90fc61fb26bfc7d70fc21faa6bec70f001535ee386800a9af31c2c0054d778e12002a6bac6e7001535ce372800a9ae31b8c0054d6f8dc2002a6b6c6df001535ae36d800a9ad31b640054d678dae002a6b2c00b0daa00226b1c00b0da600226b0c00b0da200226afc00b0d9e00226aec00b0d9a00226adc00b0d9600226acc693000d355e34880069aab1a3c0034d538d1a001a6a8c66d000d353e33580069a9b19a40034d4b8cce001a6a4c665000d351e33180069a8b19840034d438cba001a6a0c65b000d34fe32c80069a7b001c32b80049a77001c32a80049a73001c32980049a6f001c32880049a6b001c32780049a67001c32680049a6318ec0014d2f8c72000a696c637000534ae2bf80029a5315f40014d278af6000a692c5790005348e2bb80029a4315d40014d1f8a06002a68ec5010015346e27f800a9a3313f40054d1789f6002a68ac4f90015344e27b800a9a2313d40054d0f89b6000a686c4d90005342e26b80029a1313540014d0789a6000a682c465000d340e23180069a0311840034cff88be001a67ec45d000d33ee22d800699f311640034cf788ae001a67ac455000533ce229800299e311440014cef8006113c0004ced8852000a675c427000533a6212800299cf108c0014ce5880a000a671c40300053386200800299bf0ffc0014cdd87fa000a66dc32d00113366195800899af0ca40044cd5864e0022669c3250011334618c8008999f0c5c0044ccd862a0022665c313001133261888008998f0c3c0044cc5861a0022661c309001133061838008997f0c140044cbd80120c0c0054cbb80120c040054cb9858e001265bc2c5000932d6161800499670b040024cb1857e0012657c2bd000932b615d800499570ae40024ca9856e0012653c2990009329614b800499470a540024ca18526001264fc29100093276147800499370a340024c998516001264bc28900093256142800499270a0c0024c9185020012647c00504fe001a646c00504fa001a645c00504f6001a644c00504f2001a643c00504ee001a642c00504ea001a641c26900013206133800098ff09940004c7d82f6000263dc103001131e6080800898ef03fc0044c7581fa0022639c0fb001131c607c800898df03dc0044c6d81ea0022635c0df000131a606e800098cf01740024c6580b60012631c0590009318602b800498bf01540024c5d80a6001262dc0510009316601d800098af00e40004c55806e0002629c0350001314600f8000989f00740004c4d8036) (q (ReplayFast.packedGroup 6 0x36027cdc0431f3301dc78d4f978f8e1f927cac7dd10a218d27c9c7e50f8221643e34f918e6a1f7a7c7c6330fb93e363e087e49edb01dc3e44f719ee23db27c5c6450d7d3e262eb85df0fa63e1e0c287d09f0b0b941738d7e9f07169c3e84f3783561f3a7b4c0f11ed23ad479b808701513e0635186c29eff1f3c0318e509efb105c38385369ef702cc05a8d7e9ef3190439a4f778fa6073c63281d29ea7049c0908d829e6f3cdc05388111ea53dd63e7818503553dce314862d0fd13dc60f585d90fa53dbe0f381ed0faa3db62f087d09ed7012c0674f6980fe01840574f6781763b0c6bf4f658d86351435f4f63821637ea7b0c7cb008603427afc6410c963d7612d87dc98ef1f2400a8ebb18ee33446c14f5b8e6e217439a4f598262360a7abc4d10f953cbe19c8f2f0e613d560308f5380e235fa7a8c77f07321f927a7c6ff1cde1dca7a6c25d0fb93d2e72e81d29e9339bc1ad87729e8f03643e54f459ab236027a1c64704e21f6a7a0c4eb0f953cfe3458f1c9e7b0b9c7274f3b9e263c0472c4f398c861f7279bc0a90fea02b279ac1bd0fa13cce0e887d29bbf1f340868dde9e630b6c17186bf1e5f19043ee4f2d822a04643e48f2b881a14da794c7dd04da3c9e108825a9e4b1f940f1835b1c9d3c8e33b866f1b013c863e584cd109a132a78fc7cd02de05dc6398cd51b053c7637e876c9e37033c3e54f1983c607640f287e50fa61df43e24f17846e1f6a78ac3d904053c4e38b87111b093c463e987cb0952132c67485c69e1f127425487e89cff146c73f4f0d886210e43f44f0b8f9a111c2b44f098c061f52783c4ef09d60812782c3d31e0707741024f018e3a1c546c24eff8fa207b477c4efd8d163bee15a87da9df306ec3e84ef78a4214fa77ac7db0c1a1044383863f0c453ba67748b949dcf3b9c5ef4ef39dd22e5a778cee917313bbe7738be09ddb1f2c775c4af09953ba65c88d9917253b9e5ed8d9f17b93b963e881e303753a5e2a68e969d533aa45d44ee39d522eaa770cea917593b7e3b68edd8e823b6e0d287ce9db31f2c26384cb1a8633e46c04ed79b3235fa76acd9d06153b4e2eb86069da3172c3e94ecf83821f42766cd97068a0a1a765c7cf068e0692764c64b0c8a3b1e11f87da9d8b0dbc0cb4ec3896202f43e94ec18faa13943014ebf8eda1dbc39e8d6f1b093af63ea84eb0c053aee11e87da9d7308ec3ed4eb785560a846bf4eb5854e0a746bf4eb38faa177c3034c978fca325c64c83c89bff1f4c3e885851bfd3ac6293812d0fa13abe27286029d5b053419981709d57367419b830a9d532e946cd8ba69d4f13c43014ea5869a1f3a72bc5591cad3a8e18f830a9d43078c1054e9f8faa03c41014cd7878a335c1e44e9d8f9201bc08a80129d371a846c04e998f861f9274bc5451b093a366ce8e8c9d2b1f943df8d550f893a4e6658d829d230b5c3cc4e8f8052104c3e44e7b8ce239ea746c6170db939ee3f286791cf53a2e21684d09d131ccc3ef4e879a9e3a1667b8d809d07353c6c04e818d2e360273fc5251b0939f603487ca9cf7360434b8e798ef61f0a73bc6ef0df2361273ac1d903d637e2739c5470aa23612738c6970d8939be3a8874b0fa20d9c3f24e6d80d20692735c7df0e0a19143984e69804a399e03780a69ccb143c2838d849cc70e343c587e49cc31f340ba8e5f828e39760a68d829cb71a1c342867f014e00c43ed4e5987961f9272bc55d0292361472acd9f1b05394e3ef87170dd21cda728c1a90f9d393e1e487e49c9b1f4409381be9c971f5407486029c93180c3ea4e4784821f6a722c3530f9d390e61d8c4a9b2336445b94e419b222dc271fcd9116dd38f66c88b6c989f313c51c4e3b989e28da71ccc4f146938de6278a329c6b313c5184e33989e28ba6e2cdc5138937366e689ae9c6337344d64e2f9b9a26aa716cdcd135138ae6e689a69b9337244c44e299b92261a713cdc9130938966e489829c4737244c04dc39b8625da710cdc312e936fe6df89589c3f36fc4ab4dbb9b76249270ecdbb1245376e6ed890a9c37376c4844db59b6a23ea70ccdb511f1314e62988ea9c2f314c4744db79b6e236a6eacdd5119138566ea88c69b7336e445b4e139b7222d26e3cdc7111538466e388889b6736cc43c4e0f9b6621da706cc3d10c5382e3f1878c9c131f8c3ab4e078fb2187a702c7e30b15380e3f0836a9c031f5c1184dff8fc206526fec7d7001937ee0d687ce9bf3181c3ea4df780321f226fac1bf0fa137ce69487370fbd37c60ec81be9bdf1d243b74ded840a1f526f5c51f0a5a36126f4c7db0c82192c3ee8211046d379e3ef86410e6137963a081a89bc71df43cd4de18216377e0c0816e9bbb1f3c03481a89b232da46c88b6a989f28ac6c78a2c9b8736fc4ae8dc3189d375e044808b0fa235fc2448d971b0136fe6dd8dbf1bad370e6df8dc3125936ee6ed8dbb121936fe6dd8dbf1221376e48289071bb301b43e5847100e61f226ebc929127a24fc6de89229b7736ec6da88fc9b7736ec62988ec9b7736dc6dd88dc9b6f37546db88ca9bab230c4628dcf9b9e1f2c22084490f9201243e64dcf808a01343e484450f9937166e68dc5136137364d18d95134937166e28dc31b7e267c4c68dd31b9a2504495892d1236243c04989049b9b37246e28db71b76314c6df8db5133e374c4d089891ba2) (ReplayFast.packedGroup 6 0x40c66bd9030a1df1f2c876c4eb0999395e0a88e56a1d7062c2c287d0a1d31f4c68b8d190b99416e0c0905aa1cf1f3c7bf8f371afe041c0ab8d83048e0cba872cd250e321fa2871c6310fb9438603790df804e029a86ec6450e75436e1e983d90fca1d143b74e639ea2398c3e94ce399ba338c29e50d98df61bc46c250d780fe021c6bf50258fbe1cc48128734a1ab365c32f50d383b2078c868c7d30efa1f92867c1d903c61f4c6f187e4a19b1c7c39087e8a1971f7c32287030e6140c66b99030a1931d043cc4d8f9b1e05f26e3cdc71141431e6e3889ea18b28ec51e50c3947628fa860ca3b148142fe54a8a98a17b2a5454d50bb952a2a5a85ccabd158142de55e8ac2a16b2af455f4ffb9ff62b42859cffb15a542c67fd8ace9ff33fe45c550af975e2ec27fbcff717ad3fd67fa8be69fe73fcc5f74fed9fda30427f5cfeb18313fbe7f78c26a15b28ec52150ab94762912854ca951539429e54a8a9ea14b2a5455050a3957a2b12850cabd158d427e55e8ac8a13b3fec56a509b9ff62b5a84ccff91719425e7fc8b8ea12b2ebc5d95093975e2ed2848cff717b1423e7fa8be8a11b3fcc5f8508b9476291a844cffb15b1421e7f78c289b9b37344e050859fda304a841cfeb183542066e689c29b8b37144ee507f8aa615246c2507d820a04446c14c99994e3264056507b86760cf46c150799b9e012c02087dd0f92183431850778c221b7283ac3e707ca1fa2839c7d3010e06e47bd81d09c8b39141a3876ca0e31f2c16980b501a941be3e781a51d9639143b6506d8e621f7a835c7310fbd41a63e7807b1ca1419e3f28d451a8e1f0a832c7cf1bba01a40d780aca0c71c043ef50438a72344429b50278fbe1f3c81390430f960e8c342868701ca01a47dc80a7034a00cc08c905ca0c31bfc398505f8fbe1bfc398505d8dfe14da82dc7df0dfe14da82cc7490ee5409e82190270f9d415e39887dea04f1f2c07287cd07460e9c0348f1b2002373c7074d138f9a383c2b68d13204d41563e78dd908d6402c0d250539e263f2a81dcdd92075414620687c8a09f105420487e8a09b1d243f2504b9cfe3614284853aa087410c3e74df19b9e012c26350438fbe410c37f8730a07704740d250179ae63612821c6710cf2410c3e9900f0d0a1a1c3ef83a50746211c1d386b72026039403490171f72029c3e48413034a145481787a2a0273c8426587c91b9e404a821c8470fbe0e2c82186af0fca0e441c9839f074a0e8c1d387a30e7a1d843b28f970f861c44789903b0f9a411c7078d130ad9411e6e7843d20261f2281dcd952076411c08c81170a7e360c73f851f0fa206146f88e511efe0da4824c0751afd411e0d28f7500de1f443e4851b0a1214fa81dc10b20763e2479b50459be21f42821c7df108e1e8c3b28730a08310f481fc1730f9940f61ae8384a0771f3c0c0810b040e071c79b50399a0a360281bc1d9040d40d60ec81df0fca1f443a487c2a06714dc2a086ef2063345c6c2502f8eca14da816ce7f0a8140ae2578ed0a0531a5c36150279af63612812c6f71e25408e3f2838b0fa5408667e8d011da1407e3e6850d087a383a80ec0e5203701a405350199d9631bc72850178c821f740219012a02b019c6bf50138c823d7c808c2110fb9403e25284af1b0140362898e8ca0130634804500b822a1f22804c1071e6d401e1fc87c8a00b07942f987d0a0071f446c28e7f0b0e169a800c5111db53ffe12182490fcd3ff66558cb901ad38866548cb301ad370e1c483c89ce710bc2b68e0f0a2e39ca707c5690f9936ce3e685450ae136f627584ef0405374e32087de9b9302e46bf4db9881a104c20887db00d2039c15780a69bab06140c887d10e92374673f85a69b83370449c4dc59b8a37366e68dd11b76376c6da8c531b6e37546dc8dc7113e22646e4899b131a387404c891a9ba337446df8dc91336374c49c4dd19b922674714899b1ba225c26e0cdc11b7a387449d4dc19b82371c44f8db91baa36dc6298db51bb636f44904dc79b8e36cc706886110be383c43887f310e537266e48dc31c3e252c4a48e2112c6207c4b24ffb9ff61f4c7fe87d5159a077c5654ffb9ff61f9456685ed15953ff65668f7115953fee5668f6f15953fe65c38d9717113fde5e98d9d17a93fd65f287df0e022f8a7f9cbeb1b422fb27f7cc23184a3fbc7f8c7870fa53fbe6128f5118453fb66068741181d3fae60a8e6f182d3fa60c281a89fcf3dd43e94fe59cde1d247274fe3825604943f34fe195fe183c5804fdf810602143f34fdd8b4a1f427edcd9b1b013f666198c349faf042c3e74fd583a61f4a7dcc0691f713f4e3ea83dd04053f46091811f0fcd3f3e11487e69e7309cc79c4fcd8f9e06946fd8351031235fa7e5c7df0dfe3eaa7d9cfb30fc93f264d9811913693f1e0bb880702e93f1603e82869f87271c29389c89f83148c3f44fbf8fbe1c047d54fbd8fd2148c20485409f770abc7dcc031014d3ede1fa87c89f6b07740ec81df0fca1f447d9c7491f51391e11c87f71c8d3ec611287e69f5f36e46ea4fad96f62c2c71f8b1d16ba2ccc5a44fab8e6e1f7a7ccc7cb00823e627d4c7c50fc93e9e3e781851ec53e963e7810b1e6d3e8e57f861916013e865888b13044208b43f34f5b9eb61f7a7c7c1851bf53e567ca8f8e9f3f1f2c78d80d300f63dea7cec47308f2))) (q (q (ReplayFast.packedGroup 6 0x388e7118e2a9ff73fec70bce17213a3bcc770cee1215e425684a8ff59fea423c7f9cff3211b42347168faf9f5e3fb283bc6f520ed3ebe6e08faea06f40dc3ea4dc79b8e4602863d0c71b6d45fe863917e9b77431c6dd51a1a18e46027fdd0c71ff5385e8638e16a13b431c84e4ef3a18e3bca770d0c71dc142be86390aea12b431c84a4ff5a18e3fd2847d0c7211d3fce8638ff2a11b431c8464e2da18e38b27f6d0c71fd93ebe8638fae9b83431c6e0519f8bfe1d728cec5ff0e59466e2ff8620a3331ab435551978d5a12ea8cac72b0e51464e3958560a3231cac20f518f8e5611328c6c7910f1d462e0f782f4a3130bcc0485187868608ca8c2c343001d460e1b7836c9b7f0dbc0474dbb9b7636fa8c0cdbb12a5387670e8952a2ff38748bf4db79b6e253a8bfcdb712a937066db8dc0a10f421c6174ddba10e30b26d7cbff1b5d42468488bf6a18343045fb5097a12e376a8bed097178136465a98d90a15b2d4c856517b96a242b2706cb271675384e5928b3aa13f2c9c59e4da39b462c3a859d0b3161d4296852909ea137429484d4ef19de2426a70aca6114ed314e52f8a769c33297c53c4c4f941a313a842ca0f189d424e50790929b8b37144fa4e299b8a27ca70fce1f1c5136fe6df90849b6b387c8424db79b6e24da70dcc31186938464388e10a10721c484150c390e6420a7fbcff717e9426684c90c29bb742645e14e33a1322ef27fccff91775430e7fc8bbe9b6f36dc4904dbb9b6e36ea843cc21210d3fbe60f8fee9b5f30146d74db1980636c2848cbcd212143065e59090a12f2dfc84b4d9196ce3642856cb651b2139065b18e40a1572d847204e3f96be38fa845cb5d1c7d38f65ad8e3ca16b2d6471e4ffb9ff62c5a70bce17160d3fee70b8b029b472bbc6d150b395da368a6d6caeb1b59369e5748dac9b572b9c6d54da995ca36a284ed09d1b4d36965708da69c2f385c6d2509d9c2e2b8a84fcabb213d426e55c909ea1432adc8505089956a4282851cab321453ba655890a2a16f2abc85b50b9955a42da779cef3217142c655490b89c2f385c8584ef39c2e2aaa852ca9321493bc654890a4a14f2a3c8534ea9951a429a854ca8b21513b8e54490a8a17b2a1c85e50bf950a42f2770cee1217d42ee54090be9c2f385c85d4ee19506385e70b8a64a15f29a470bce171499425670b8a50989f289c62750939452313a71dca251c753b9e5118e3a9c73288471c4eef943e38e271bca1d1c6d38d650d8e369feb3fd471a50c5942e38d270bce1721893fd650c8e179c2e27ea847c9ff1c2f385c4f04ff393ca385e70b89caa11b273c70bce17136d38b670b89ba9c6326647184e2f932e38ba7f6cfed1c5938ae4c98e2c9c2f385c7154fed9c2e2652714c9731c5142164b88e289c4f25bc7134e2592da389a7d7cfaf1c49388e4b48e249c2f385c7114faf92d6385e70b894c9b83385c4a84dbb9b76370270ece1d1b81385e49a8e17123d371e6e38faea18f431c7d74e43986e390a7f5cc391c85384642f8e10a10721847084daf9b5e420a6d8cdb11fd536be6d790849b6336c47f65091a12242327fbcff71fe54246848908e9fef3fdc7fa5091a1223bba7fbcff71dcd42465e890909fef2f3c7fb5097a12e424a84cd09921293fe67fc90aea12f425c7705099a1323b8a7fccff91d51425e84b8ba2a13342645d04ff99ff22e7a84bd0971de1426684c8ef29ff33fe47745097970a425a84ccb8321313fe65c08ff89b4b2b7c6d2509fa13e4222850d0a12135428e851909ca16f42dc85950b9a1723fea858d0b1154e42d285dca7f2175313e627908a9c7738ec8554e399c7242b271bce37218138d671a90c2a18b431450a8e329c5726447154e2392ce388a6dbcdb71bb5385e70b8e1a9b6f36dc6da4e179c2e38626dbcdb718a5385e70b88d91c2a22747094e119c22383443a4ff19ea23fc2839c1b520e541de28b9076a2f31cc43ef51778e621f7a8bac7310fbd3f166cb8fc4a2e73fa43e7503583ba40d2739ce730f99418683087de9e5b042c7964f639ec61f3a7bccf790fbd3c5678a87d49d4736747514ea79d4e1f52756cead0f9945c66e7844a9bd319146f44e219c421f2a7fecffd0f9545be0d487cea2db1ce43ef4f059e0a1f5266bccd70fc945ae6cd82c8a2d3361c0104d899b1200f28b3cda1065d45960ea87d2a2c7073c3e95161878a1f928afc5cf0fa545762b887cca2b715bc3e651598ad61f328abc56d0f99455639c87dea2a718243ea51518c0a1f526c6cd8d09b9453e2e287d2a29b171c3e9514b8b921f4a8a4c2610fb9451e0b887cca28b08e43ed51438f7e1f928a0c4cd0f9544fe2d087d0a27b17343e9513b8b3e1f4289cc5a90fa144de2d387d0a26b168c3e8513389921f2a898cd89085544be6cd8694a25b36542824dd78102375a895cd8d01c144a66cc829aa24f0f1c3f25125839a1f4a891c3c30fc944861e687e49c0739bc701511f8c4e1f6a88ecd9d0db9446e1fb87c8a233069c3e74e099cde38226c5cd8b009d445e0ba87cca22b05dc3e6511382de1f32888c2090fa9443e10387d4a21b080c3ea510b840a1f52884c4cb0f95441e26387caa20b133c3e5510387f61f22880c0d50f9543fe12f87dca1fb365c14350fb84c61f7287cc0d10f9543de00b87c8a1eb004c3e450f38c4a1f6a878c6230fb5) (ReplayFast.packedGroup 6 0x351480787470d3a3a626a2cf211da2062c6ee52098faa444490487990fbe1bfc3f287410e7a1cfc909920b23e21f243be8d451e4236e4034905b23f63b726a2c6ff0fca403c24e84a90e8e1dbc6a28f971e26474c28e840b2199495692487d5241e1f340f1911122161f7c1eb92090f9601a478d925380961f74928c64120bd48263ef86ff249e1e643a0873f242647c43e4900f1e42377403481891dba04640b0816320b6036c7478411014e1f6c3438eb724121afa927c6710ede353436251f18fa606148f88f74a46b1f2c6c0924b2469491e03781151bf549263e6920f0f321f5492492470dfe1f7a923c7e50f9e1cfc07880e50f96491c3b78e710d8a353490a900f249607643e952478f9e1cfc07287cb0ce2485480787d303b2491a926c43f220949263e7873f0faa03c407287cb03c61f7c37f92490ede1b1490a8d571a9a492e80787d31b0206142538f32a4931f3c39f87cb0ce2485480787d3248f061479992458966129c6c0524380461f9a920c53f109214e2918cd9d20f533de3e5846919ee1f2c9118d8d24613a763e480270422011c74e523f8fa6063491ec1471fa948ee3ef863d0d8634c48aa52238936488a91cc7df0e7a482c7d5851b1e2548de89f8d01226d48663e59219246b11a488252339f9e4512918d22f0fd1484e3e7806f242548be3e58469085a4412916d111105a4432915cdaf1bb547c60ab8fd499ef11f467e87e919ee47c43ee4cf78f9633dc23f91050fd2373c21687c9004e084474e4e5d8fa61f3c79b8fd5020e045c72e5229893e12ac3f4521d880e1fa290cd2192439489e57f8213160148964fc814f13ed488e25187e8a42f1f7c3249056a41f1f34907921724461db437f87dea4471f443ef86ff0ede164c90552178f9a485c3cc52218422011c87a521f8fa235643bc8d811cfe487667e9134a42f485c3e85215a42a1f3a90dc7731cf61be43779002a41f1f349078799242e1f4290cd00f0fa606446828f330966360290bc73d0eca482c73f8fcb1aee1e6a90ad1411e4237643e49213822a3b72907c7d10faa1f7c37f876f0eda1d2439e87e5241e03c41eb910b03ba1f4c9058e7f0b1e1e0c89e8d7b1f95482e3e7853f0a7247ec4248edd242301bc3e4520f8faa1f3c3e887490fca1cfc39e874f0dfe483c6ec8de51dba045408c87c92422039490552118f9611a43628f21241b355c6c0520f8faa1f3c3e887490fca1cfc39e874f0dfe483c08a81190f92483403480e51bca482e9058ded221a07740b087d30a7e3c6c2c2900f1cfe1e0c768520d8fa21f2c35f86c523ea441c8a08649085a34346ab8d811a0a4832905c7490fca1f54416920b2221483e3e7873f1dba483c03487d30f96403c266520b8dfe04640b1920b0a7e39fc3c1879aa41f1f3c39f87410fa23b7479b806f00d206443e487cb0d7e1b148fa9107228219242168d0d1aae3604906ccfd22723f062908fc0a4171d243f2882d0dfe045408c815702c21f2482d91631eee3f547478411033a029c3ed91751d6e4826320864b196e43fa903c7d10e9e353c89f52058a42148c78752038fca1f443e9877d1d323a042c190211fb948063e88f9d1b02160c89c51ff8bae3e243e981eb1be93b561078ed4a3fb15742ac8d84a3f704643e750fd841a43f28fcc6851e61391e72387daa3a714dc82191d2a3ef1f2c21e846b220d47d631e86bea3e73a0436251f18f9610cc88284a3095636028f7c7e51ede45828f6cf6f0fc947ae3e787d1072606147ba8dfb069e0d447a98ecf1bea316c6538d7ea3d307f472451e79aae44128f2c0a11db5478e5fd8bf906820cfc3f351e197f63c045fc50238baa17948114f59939204a44e34d8f9f9e33246c74fcf843e3f3a64ac7db228a3c5c1118c949d031a747404eb19d623d628efc5090a263c4a81dd1072076383a8eec7dd008e3c9a8dfd15d1b6646fa8edc6ef0ede35d429f51d9929602dc4a451d7962608ac58851d59e6a333c7674f279e4e1f728e9cd6b1e25474628585171e25414e287850720a5345668a8d11226d3a0e67e8e82a39f360c78b8cc51d8d346668c913ea39b1f2480388512205472e3a48fdca39339fc29c51c79f3a1d3c7ee51c598ea3a4a8d3cdcf234d43c630690f0a387061c6fd51c1830e3cda7f1c4430ad146c66c28f130e8a3ea27facd1b22b94256206905c9c2b0c8418e8d829f5f2fec3918bf89b8f42346e38e251c5e26f47d78e2b13ce3bcc71a8db51c6226fc4ea89ed1b9a38a44ed89ef210a28247738e15212a28147778a5d14b23fd45398a6f14d6426c85390a9217a42cc8448ee92172384c6d38dab1b522c345858b0916422c7458c8b3716662cbc8568b4f169646c27e8cfd11fc6360a8dfc54d1b0946f63e98e57227946ee5a0862b167d46ce5918b1f22f646ca8dcc6e9236f1d143b951b59b2a360a8d9cb3716662d345a491b1a156422c5be8b7b22fa38cc5e490c0a35f17442ef9022a35b1f7c3748fab1ade1dba8d5c387072246a63f285d70fa5325664a8d7ea34f159c88951a580561f228d1c06500f235fa6dbc43b0fd146062898f2a9fdb2cb45a34e2d965a2d0a847cb051629385e70b8b1a9b4b2c1458d50b1a162369285eca67217942ee53390baa18b43145274ff59fea29527f9cff313f942be4f189fc9de7278c501509d93722732715c9b913a5)) (q (ReplayFast.packedGroup 6 0x36048999275224944c67408e98a4ff39fc3a691369e871c1c3ed5253a00a1f92924c7d5249203cc3e6925303024434888882d0fca1f7c80287cf0216433c37f8f430e821cf439f927f1e6d3f6e2448fdb1afd3d0e3ea87cd24a649243ef86ff01e606048869111105a1f9486787d10e921dca93fc7e50fa21d246f792030d6237543bc8e98a4a71f7c37f87d5249203cc3e687cf24a61f4493b905f1f5649fc39e8e7f1aee1e6a93fc6b70ed949de9058e671dfa1db2929d25321961f6a929c7d50fbe492407992530f9e1f3493b910b22221e643a091f120be190490987c90e7a05fc0c186ff24fe1e6c3c192811e8606147ba816322613d0e3ef86ff0f9a1f543e7924901e6494c93b91110f321cf490987c90e8247c4885927f07ae1e6c3c192810f0a417c3598bb90d6e2e746f184df178a19043ee8f431f5634bc67a8bf30e7e05fc0c18add24fa059c0ad816306660cdc76e8f371bb2018c03a81870316360c83d8d9f06c63614891850920ce46748af9279097e12c46cc8d7f195e0ba417590fb04263edc88d8e8f07da36243f38fcf010a04bc8b4519d9a5617dc393919d0bf949f655186ff0f9a1cf490987c90f9e1d048f88783250229f460e8c2b1fd63f646ed864516561f749138f4316ea2d5c697873f1802277c7e48dcd1c52298c4c68a1324fa380c6ec806300d201d40c3818b033a258c5258d15096216fc807894913f236646da8c4f1afe38c4629916b1ffe26fc778891b2256276c8598e1d13de38945048e2f1dce26f452d89d714e627ac75490891b4e2c34706917b1f42451c7af90ff19b6083c6578d8320f6478e1b191229f431f3401f8fa11b5e2fe48f187251b0e3c3a68ac7dd1e8634bc3e68d15228e3d7c93490ff19b6083c6c18e571b3e0d8c8af8d851dfe34ac28490751bd644b2940ce7f248149fe3ea87cf01e644448f88de30fc93eb61eb87e49c0744c47014fa1a44e284c3e6803f02b23e844fb8b21140a2cdc7778b4d14ae42ac5378b7d22fa3b8c8608ee9179236ac7d68e32a2570bac895516b9682092c59f4fff8fba021404192691ffe00fc8b582e90fcd49f63ee87411dba495c0b08f4d24f70aac87e51318fba1d043e78de51e6e01d408b81611e9a3cd48ea83650772439a8c1d12d0a3a3c3a701c73d0e821f3c6f28f3700ea04640b08f4d1e6a3b3c8ea8deb0a7a3a3c05482a1055e380c1ef918307c1354e1f4912ca33f17f48cf8e089a2b373c02591329a1311a42378d80a0cf142468b85570aaa487429e52798fa6403c93c8d809e9b1f747ff9269105e3d3293cc58922bd46c63f28ed12296346c8d852778faa1bfc93b81e31ede07743e887d30f321cf49058e7f20be3eac3c1871319ea35ec902914a9ccf490429c87c91d1e399a93bc7d50dfe1f9480292770fa21d243b9876f0e7a1cfc90987c924f2419c3bd87791cfe44dc89f8d011a923602833c7e50fa21d2480286ff206a3ed48338d090e221c5c7898e7f2006345489b913f0a76360468f8d1b1d063e646a9842d226149e63f287d30efa3ecc8338f13201e160476852778faa1f940ec8de30fa5494e3e787cb00d2494c78d52759b323d9a936c7e5094a49b48075273a4da3602938cb1f16662d3c8558b7d22fa43045e48e3316f6422c5a48b4b16822cfc597824b163235fc589822f16213a0e6ab8e82a4df1834871526d9d021d1c74c526b9d1e226a934c7dd21fe3d741068ffea4cf35fc86b81891e6949963be879ca4c719c433c900ea4c3129c2598f671b2e360492fc67123e531463e787d10fa6061472e8c511ca149760c581852299496e0c581851da1496628e853c9deb43342f58fa89fff02140418fff21ad3e6620584072199479e5fd907b17f1314604991d4a4931f3c3e687d524920604628911123ce3e64869879c9a8b1f2c6c0900f08d23d5a7ccd24918a2479c3ea87cd03024444886882d0fca1f443a487730dfe1f7a904c6ff0fbd479e3e687d50302444488687cd02163b740348dd90e823cdc41687e50302441c6e791150386378c3e94c51a49231448f351cda1a61e72628c7d50f3203943e580f10f9a042c3a0873f1eea1f4c90a900f249e1bfc3ef51e78faa49243e6810b0302479c628879899871f940ee87d298a31f5407280f10fbe1bfc9278fd19dba37643a08f370e7e1f2c3e69215220e403c6e787d3038644528f3d24923ce1e62681d1950f2548ce3e6923f0fa61f6c085920f246600fc4039117029a051470a81431a061f9c7e88c5119863ae2681c7db04d6451478b821f198639828f3c7cd02161f5476e809d013e484c0c080e501e203bc07187df0f9a042c76e8dd90e7e1d043e586ff249e49548f387dd246648668079214a4671f3408587d3247e48ca8f3c7c90f9610fc32091050d861afc8f387611b02486468185330a624732919c7db0f9a483c01f8807222e05340a28e1502863b547e88e6104d648ca907c7cd222644547568337029605149078d82a4ab19fc7c5520f8fb638547e7914504a63ae2924d2490f9d494e3e692530fbd492692487d5241e1f3492a87e524121f2c7cc80690f923c6c02587dd1a8a44448698ef50f41495e05687ff015d3bd603487411bca41940d78efd015e1ffc77a4d4582c21f7c7e58edd0dfe1dcc3d287a0a4131f943ea920921a6076480287d30f3a1d0439f92130f92) (ReplayFast.packedGroup 6 0x2bc6488c9b18c235fc1688fe30fb9314686b80aea4f31f543cc87410e7a49e407980f10fbe1bfc92a87db18a23f2c82b86410fba3f246bb879aa4331f2c39f921898a31f5493c80f301e21f7c92a8b2b0fb61bfc91d92171802277c4c780e50f962fcc3cc873d0e82486c60e8feb15ba30ac53e8c511bc63f643cd8ddb1f96415c325864116ea1f745ab90811ffe3edc8ae90310a7d3eb65a0824f167d31463e887410fa631440c287cd224a379293cc7990fbe1bfc8bc92791f961cf43a090cb0c821f6c3ee8fc91aee1e6a7e4d2811cfe3a7429f8fff0f9949e690d87d522221f7c37f917922161e6492487d124f21f2c7e48de31f5a49aa7e4c7410fa647c40c28de500de407c3e4526ba4361f7c88886ff22f219043ee90cb0fb6489c5ab864b16ea2cac90b8bc524921f4493c89630f9629f47e58d2f180226345f9879914c61cf43a0926b13be30747f58add126630ac6f18fd90f36376c7e484df0d6e1acc5ce8bb923c63ffc4da8d151422457480f8db3237e16fc2e0854b0a9e40c487291e11ae2252c55189f7139214f466e8cdf1b5e2c4c8618dc6a3c71e0c3f287cb0fba1f443ef86ff22221cf43e68e9d23c6061c0c2818b24ee37cc6b990311b0a14747878d4b22be37648ce8edd022e41ea93bc7cd0dfe49da6a5c7cb226610b43f48d2b1a4a457a8f1c7e50e823cdc0b191e29f931f2c3a09287131a2fcc39e90811ffe44947db8de524ae407c6d981b70f923c04870912319523ada840c7cb244e2f1493589631b7638c48408e2914c61cfc39e89330f9a284c7e492151d3a26fc2df85c30b7a12742589263201e276c4fc8aa3149625245ce86c51a961a844f78c4f141246847418b13176e314c7738e25123a3bc452d8e2f218e42cc53989bd1c46384c75489d71c5642244f589e71b4e28145008b0d1dde38d45908a5714a62cdc5378a6b215a3b8c85f8ee9217236ac6d48b0b16122c7458c8b33165e2d3c5a590ab21162df45bd917d1c662f248488daf17f24784392850920ea460a93cc06924f1380e86b80aca4f31f7c86586410fb61f7492b82d124f1478e3a087d1250e379479b8c9323c64a2267fc91b09022472896c7cb24c63c828e7cd5924953b9686b8ee4a1cf365483d51e39926041c08b81a320f6478a944c7d121ae4a228f1cc8b1952478c87352899e6a0d946bf4eff89663bfa90dc7cf0faa486c0ee87d3105a49243cc9289239e1e6c8968cff1c06443407991251dba042c8acc113021e1f2421e91591e41380e0c08d871dba376403787c9087a380a67fc7d501ca01a48868edd0302361a896c7d50f960394034910d1dba044c09a9169014e02bc7a38c91193631746568d7ea39f1d043ea87cd0302042c909910d1d3e3b7479b87c901e603946ec809d013e1f2c8838dcf087e444c88a87dd0fbe095c19b8259066631e492a91ce9a933c5c6628d82a513486c3cc873f0e7a1d043ea81dd0fa6078c3e88f6f25121f347ff879b0f061e1473f8d490e9a1d3c74b8d851b0216048968cff22714a263e8873f0e7a484c3e4879b0f061e146a4875f250148de75b87daa4df1f7431f926ea4371f5490d873d219e1f443f287491bc61f4c80287df0dfe1dbc73d92370a3639fc78987791f69486e90d87d4a50f06247bf4dd58efa1de46ea87d2a4371f9480287a121a61de43e8874924354a163e891978e921dca90dd21b0ee149e616f90d6a2f737ac6d08eb0a4d749ac44c5249a4921f3a7d0ccb721f549269248fa122f61f5493c8ceb01e603943cc91251dba042c6c34ceb8faa1f7c88881811b0e43243cc879b1e6e1cf439f8edd1bb201a403a806f224a1f2426f843d1c1e455c899850b19d616fc6be8d591b0a1f4c3748e531eea064477f8fab1c161c6c6b790310f2a46348cb85fb097217e467e913aa4bf3424237925e9f4345ec3ea927924921f2c07291110f9603943e787cb00d23c6c3cc916902263b72941c7df0c8a4a0a8bdd27924921f543cc917b1f421f9441681dd0fa61e6c3e787d5250a3b746ec806900de44943e48dbd087a0604701ce0322ad4a160858d869f431f547d081dd1bc61f4a941c6fd22ed3bfe7b384a71b3236026c3c113021e49d47074fa18faa49243ef92790f3245ec86787d10e921e6c3bc90050f9e1cf47d0806900de44943e48d8723a2142c8a18d850d661ba48aa4d87a19e1f2421e879b1a02383a7d0c7cf1dba042c089810f0f9210f4707517b8f9e1f543e580e500d23b7478d810b0226373c70751598b7e456283bcd9d20ed38763a687729b8f24746e3512b80623adc053511b8efa1e7a905cbb70d4e2ee27dcceb71f71354e2c38d52a4f349243ea87df0dfe1e643a0873d0f9e3eac7ff92792416446c29f4fff8a1a48448004fb78f9e485474e85bf1f6d36d666990fa9a2b1f3c3a091f1242605943e48edb087a376403485731c0716fc89951699b9e05a47074d898a7e446e818915ca4171cf4909920b0f9240c42868fb7887a15ca93cc7cf0e7a1d043e580e500d23c6c76e90011b9e05b429f903122b5419e732853ea4fb434c3cf4cf5811635fa892c7cb1bb201bc8839275887a1f226a4c7d11cfe44dc89f85830b0236046c28d490dde1dba680c7d10f9e484c3e4843d0e7e1cf43a087e5200a1df43a487790ef6480c73f8dd5226e44fc6f28f371a023764034807502be)))) (q (q (q (ReplayFast.packedGroup 6 0x17ec2fc913aa30b32cc62a8c5f0f96130406080c5018e030c8c2918b1b7e37f4178808d19f635546eb51878fa2313465281990336461c8c48e01011a339491a52d58f361eb47a5523589063c3267bc7cb203e059476d4c958faa492493592a9242a03c407983d50fb61f7c3cd87e525ae0acc64a87c9004e0dfc6f44c958f961f943cd877b087a441c234925ea05303c407180f30fbe1f3c3ed82b30f961e6475286ff219e1f443cd91251ffe14dc74780ab20521f2464a87e503ba48e47df8de720ae48ec90b87dd0c963a741088e0f22ba3b1c6e784311a4a329462690f521ee042462f8e511bfe066c8c4808d0906121c3f452399bd248e264ac7990f3640147a5c73d1baa3792814c7d10f9610f47908573220e35642df8d090fa6394424481dd03be06443f287551fb948563e787cd0fb61f7c90a8e9d0fba190437f9178a42b1f54924926b255203cc07880e30f9a1f7c90a9029221e3d2c64a817f0fb60acc67b92350dfe415c7d5923b242e192c96a87d10fb64abc159924124321f4c91f907b1cb2449c1ab83771b063684199814d2502459c39e8513223a1874640824d24863c5a90cc7cb240a3c8296acf2525aa1e6489692190d421b1291ad2491d4a1e627e7d07b1cb133de3ee864120bd325637f8fab0f5e1e6a7a5d2490faa485495480f10fbe49ac07987e51e96192c3208c950fb940a692487d50f9a48543ef87db255203c407780e301e649ac1ea87e51e96190481492b19d3a1f72814c7db0fca3d2c324863d0f9a378c81487d10f361f943bc8dc70dfe3f2c3a492b10a6e1c843d687ab080e33da7a5d2d70f3540a691f87e50fb640a47a5831b06be1bfc7e590570e22371c7e750298f961f74320843f1eca40a4871861524693f3e3ed86410fba192c91f87d305663d2c0c28fd5028a052c7e791451d1e026466f8f34a42b1f5495480f124d603cc3e6921524914b5e7c887ab0d8533de33c8e7b0ce233da958d2b125014b5691f8f4b06b60c6c1c24d1f8fa20bbc1769266a383041c8e0523d8fa6064c91e4c958fb61e643e687e51bc63a747908c950f9a347c3cc4c95a47e1f4c3ed82b3030a3d2c7998de5063602ec05e809d19294b4e242913aa5a31d8c89b4d3f8d7e3d9469f52cf8d861eac8aa52398ed21afa90ad0cf0fa21e6c3cc8fc90e7a1da439f92150ec639fc3628e83226a44fc2de81df0fa54b3637c92b09a7f34fc80752a9a1964aa280bd0d303b2405a954d249255249ac3e587db0566407c3e490e10f9d4aa686592a8a5631d2439e87769e971f4c95781851e954ace0a68fd4a55349ac92487df25521f9437f8fab0faa0f5488581dd257e1f3c3e887d30f363f243ed82b321c21f243ef9179256614dc7db92b11a5214fa959c7cf21c21f242899280a5533f2c3ef86ff0faa4aa492487db05661f3c87087c90fbe1c446e3926b22f2190432587dd256614dc74792cd22160dfc91c92811e2e084c88e52cda1c21f243ef87111b8e14dc20392170e3e1c846f187d3200a07743a492390f421ddc3d586710cf239ec35b8cf6a55f0cdc95752b39bc61f4c3e787d502fe060c3e890cf030a442c8f88fd506e2056c9598f34a5972c4c4188b10a5932bfc10d8b00a58f018c6fd8c6101594b168079132a58701bc960c1151db5484674784112422029a95fc7d507aa4af60f1910aa577076488552b99042075a95bc94b0962252295ac9c922f6271a959cea50696499486b87d3030a3f547998159195a3d3272bc9f91cae27da958cdd90f96101c205863d1e1e44cc790842d09be1fa2756d1471d5a051c6c14f19976e2ee4874c2ef05da35fa80bd01721d23c646ba8d84a55f0c7c1a481171da94ab648d808912394aae23f913aa55349243ea910d07aa444486787991a3f1f443f287df0dfe48e26c5c02f1b15354e5a08833167d347618f8d82a01b1bdc80651038f92440c68e87d11aa6347c7408d810d8e351c244913aa54f359481252a59d021b0a951c7e51b0a3c4c3a98fa8a4d7492493592a300d21f3a841d08307d63842951c7d501ca420486587daa5431f3c0878edaa53f2bfc3098b00a53b45144178eb89e473a0479186c6a5371f3c0858edaa10300c4840529986c23cd294bc6ed0dee36126f5c9c91bd6271a94acb13044e2c42949c64b0c8a49a43ed5291a1c21f6a947c8530a814a362408dd6a5170d2c87e5183a1060fb470850919ef646728bed1fb0a221f3272ace5520fd384e66c8d82989f3c6c40f80daa33b3d1c40291009a970c6c6c1527799be371e28485132187361478986ed1f55337e2a085370dee39fa66ecf131f5543966bf818f1ca1345635284831b19478e3528d8ca5070acc3ed526b8f9e01a43ea80e524921e643a0876724d61f347ff85371d1e029c15992830fb549ae76e8767242604643e485371f6f104474787db21030acc0534ceb85a20b7c6bf4fc98f061de4661521ba1a6079492d5017a1d2405a924d2490f9d49e66528d7e9b1709bc6c55243805e490a924d2490faa49e43cc921b01e603943e58fc9224a3b740858d869f9303943e580f101e61d043e681810216484c76e8f370f92376404e809f220e373c21f9113222a1f7c3ee825704b20ccc63c92551e2e38543ed521b8f3249e43ea921b249244440c087cd1f9233ac3e54fc98f9a01a476e8de50226043c09a87c9014e) (ReplayFast.packedGroup 6 0x153c0aa87d299f71f4c3a7874d201e3a5c67d52fb8fa244e442c9134a5f33434687925a9ee714842918f731cfd4bde75889c6a5eb33cc7074d219a424572979c741068e1e62978cedd0eed45f66ec917d1db54bbe32287dea5db192c3ef52eb9bb23942974d2a10f914b9e3e992e58ba2175c3e8835b0fc94b8e7658edb0e821e6266ccc7319b14b8677687cb1a12441a906d109205248328d1c02721ae02c2718d06306f61db2842c77d1d313fee789873d2235335688a8cd522254a7e0538e8f20b946ce3e781151cc136fe5f98dbf236549c66df8bf324e142666df9098a317462c94f8ffa9dc3462c94f8ee0a11b462c94f908c9c5338a484250939c52424a863d29f218d45fe94f917e9b834a7c6e04e2ba31638aa6ddcdbb1c61468694f91a09c2f462c94f8e16a12f36fc84b509da3164272860cbf321813fde5f98ff69c6736fc7194ff99b7e3fe27f9d29f23163fca669d18b13793ce68c589be9b9b37344ed4e619cc21f3a66accd518f2360a96fd2df07060dfc83190cb0fb60c7c18d80ed20ae432c3ed87c9004e1f7c79c87c925b21f7416c804304223ca417f90fb19a632bc8d18d829edb3db43e751a38f9219043ee80430c8a1f6c1088ec9193a468c87a8c7121ed4b7e96f87ce9a031cf488e5017a4a639fc80b87d0a5bf4b7c034837b01da0e0c05390631a0204ec76d4d0180d234040768069014e3a3c29b52df8f9e4b7c3e6837b20c63cb40348edaa5bf418c89d83231cd61f6a96ecdd91db54b6e73783750edd483635f8f650d8619e490652d98fbe1bfc6f34e759ede1f942ef85d70fa239d43e94cdd99ba1f7a921c33922b932063e5900f2281459e03491009bbf1f340238ddea43319043ef52358a96150c3f44ce580860b8c78d4ea59b9e110c7528f1a9c0339bc3a48e589d27435c0554cd999b23a4a8c4c7cf068e3cda6ebcfc1226933ee3e9914b10ae45326fecdcf088e444a716c3871b0534fe69f87ce9c7b42d471e8d531c59387e3c2879a9b97450474186c49b8b376494d50eb832243ac3e94e299b9a38a44ef8dc5138e20a44e44dbba53e36ec4b289631b96387a6a9cb551aa62d5a6dfcb9b0d0e2e726e6cdcd231726cc8be89b4a53f226c94f87db0836226294fc89b006622626e2c9d91b89387e8d08e1ea44f489c94f87daa54f0d3c953513b881a143429b4e57a44a395c3e9518d8f661b02946c5d70c1546160c38d82a28b06248a2518780620abc0584db99b721f227b6c50d1eda4002641caff042e2c02963c53f0a7249048be87c900864b1a8a2c07f1e69440e0a987d29d73174430550e38e82410c74780a71dfa483e1be876ca473029c0578c9b18c235fa953c11106423b52791c6451e45398603b8edaa58f105c3ed840d0f9201dc20c840d23db1f24903c21121e9470e08391c29e9b3d3492b4d3fa1d637ea86dc7df0dd2436a937c7d31d2e44f2802cefd014d314629f85371cfe3a3c62887d09a0345f476d4e6983163942752c2e30fb9494e7b79252a4931a943f44f6b85c63daa7e9c1092233061c88c526b8e9a1dba919c7cd22ba455c2888dcf21e94aa695487d5246649ac7e992490f323a9473480f30f9e1f2c0c08d87224a3b6a734d26b0f963f4c95487d524661f7c0c092491cd21f6c7ad864520d61bd437587cf1a2610f43e487991d4a361c0378eda9cd3492493592a90faa48cc0c087cf05661f2c734901f0f9148ce3e7924924d64aa47e987d524661f2c3cc8ea501e634048928d871db53406892929aa467492493592a91fa648cc3cd87990faa44448678d0121961f6a680c7d522221f2c1598e690f92407c3e981dd1a0148ce3ea8de30fca0f5488680f30f9e1e6c3cc8ea5224a48cc76d9159a2b21f2a919d1250f323a9494d4fd39fa61f3a7e8c7cd0666053481f4fd3a5521f543e6818124d649247e980f301e2038c077879b1fa2443c1ea87df0fca378c92a92329e3f0cdc78f52338fbe1f6c01882b324661f7432090050d853f463ea80f10f323a9407987cd0216433c7e887db24de1f940ee87d31a7e19143ef526f8f96378c93787d29fa31f340c083230062050c41487691fa21b14903869d23d940163d58f909fa71f343ea81810f9644448868fd307aa1f946f19005219e1f4c0ed87991d4a4b1c937c7cd02161f540c0929b1e6e01bc0e187c9222e4454403926ea58f378c96387d2a4df1f7421f926ea58f1f7c3e6810b0fb60c8c01882b3210243840548143258e376403a87c91052398495388072472362c90752a78f921f7c3ee8641087e4a9c7c890e30e2e185c30c86151b0a3ae42848ca51afe366c881853520ad398688991171b9e070c79b83491cc233448a28eb90c9609543ee861921c54aa686592a8989b0f543f24d3f8f9634fc790914125831f246ec92c0a4731f340a3810722293256361885b0d894a3e947853ea053441c67c9108a42b142478952a98f9e1f54924926b255248548148c95221e03c407987991d4a1f6c15987df0dfe379c3ee923b1f5645e407191251ffe45a467b87c91d3a009c108903b22ba3b2491c80ab21ea43dc18d831f0212313472852d5a06214fa626cd8318be31346528d250f961e647528fff224a1e6c6bb92d50fca41ec72c91271cde0d6c64187d10a6e461c6ff85c102aa06448b18cb3230a45046ac84a11c164a34786918d19c2)) (q (ReplayFast.packedGroup 6 0x44347818eb505ae1bfc3f286bd224a1f34078806f0f921e6c7f88779277d460630585dd1f821bfc92053b781e24edc0c0820b24a6182a75ac07500c64dd475a80f10c960bfc7c287e51afe328435e91250f9a01bc3e481810dfe490428d8fab0e223c4c6e39181262614da9bac0690f9601bc3e4806300ea376435e80f119164dd49de87d1224a1f348838dcf087e1f743ef82cb0c8a192c65787db27820abc65882fe995f1f74322864b0fb60abc17f8f85195e1f9487f83391bc54f063e587d303b206147998f671e414ef69de82cd26ea1ae435e80f1224a1f343ef86450c9619043ed87dd055e0ce417f8cb1076e1d041a386ff0ed94ef63ef86bd224a1f349ba806300ea1ad407886450c9619043ed87dd055e0b2c17f8f8519621f949de879b0ef24f043f2806f0f9203c49e18ccb2552103493b53c38fca1e642ef876322854f063bc91250f9a01bc3e4872f0f5a182c9dfcccb2552371c795537587ba0f5c3ef93750fa24ef63f286b90dfe37ba9bac6bd00d20f6c1eb87e500de1f246f190cf0fa606143e58f210f363b0c9ba5355887e4d543e6513f8fa21d3c69c8d33227d4eee32287da9b6b36d47ae50fd85560b7c87e53b9a69e213c8df534fa2ae383c6b58e96a3f747ec9a787cca76f1f540c08e9ea76b143494f536586a24d9273ecdcf087a39f478d53b38f9e01bc950508b9632422c59a8b48a5774aec3ea4efb8d063bea9d8c0b926a14ebe1c98f32a75b1f2c3e68f6b24321f729d5cdcf087a46968d291eca753190435f53a78dfe3eaa9d2c1d922214e8e3da87b31b1a43329d0c67f0fb541360ec81dd209a1f429cfc6850ed940166c784911d1e40129cecd7b1aee44f262ecc5d1e6543d615790e09d631f446fa8f531d6214fa808cdcf1d4a111c3e4901121e94e6e6fe87dc9dfb125477e4e1d8dde38729cccdcf02f14e5e37f8772a63f32cc650931ea72b1dcc9b3c5930a7d47a66c791e8993332649865353a1ae4d4c9b34f6f83d63dbc3e885f30fc94e4e0728e4aa7234d3c6fd4e7583ea39d46fc51539b1e07dc8a9538fa0ba1bfc289917b248143461ad818521a13bf677e80aca71b1394305538b806202aa915c7e51c363ebc91550158f9e06148b99069202936de2198db69997332c3ea538987b23c229c3d3230fb94e167ea8cb922c94e0e59592cb16514e067f8879aa6ff415c6b68f90a6fb1dec3cd537b8fa635843c1926e9f3f1f2c7cf8ceb05be019c84853799b1e18049bbd253221540ae3e9878520554dc66568e2d26e2324405353759fe23cca62dc1851e654dce747931326e6316c05353739d1e4c4c0538ca720914dc67169350a6df1f540798ccaa6db398c1c991a91da14da69b4807500c6435c75a80a8a3530e241c991a8a6d7331c63a8d82a6d3029c057807f1d694a7e84a929ea6cf35fc86b808b23953ee6034925718c23ee265accb521fd4d96155807505ba43f29b1d229244636029b0ceff03b24592752c43d1d494d7e28e90cca57b0f4c95e535d87a60f646f787e4a433486482f535ba21a060482f87df1f961cbc96a53598fbe190483053578dfa415a9aac3390fb94d4e04091caa6a302bc64d931e9e87009c7a18e2d804a3a3c29b5161a2c2449c1b18e2ca5271904949515982164562809d0130f9537366e689f09e7337344f74dbb9b763ce29a7c5190f9204743e74d8f81d21f2c27680f30fa9497e234925e9d5b3ab43e64dc79b8e1f7a668ccd11b1d47ae1c891ea9d4b3a943e54d878216361a8ffc5df23fd46fe8df87cc9cdb39b43e74f039e061f529a6c3d51d4139a63a08e6899cb33943e551c3a3861f3a7e9cfd30f9d484620b9210a38347043e7512580d24492945c2a9251534562f88d14a01340243e74fb7881a3eda923d2470f9d38c63a08e30a54f0cd4953519da33a1f2a8d3d1fb234d460e8c187c8a4a349443ef534b871e0eda9a4c7490eed4d1e3e981dd07163f529a2c6ff0ed9423e5978b31211e2caa9a1cd470ee54d06893882b22413a6e34d8e9aa67f10fc883533d821a1f227f0d2c91fc21f7299dc4eb0d7d4ce63e584e7220d4cde383876ca66739bc99953359fe21e72999cff10f524cba998c7d509e23922873d0e71e014cbe3f28f6f1c9d3a1652490eb1495424684887ca9937029c64d80aea61b1f440c2930ca6374c6c7429138a11f2ca4965908ea65b0d94727532b9b9e012c7074d198fa21d2468c91caa653390484b8b7b1c7f422c71f8d5316894c9e8ed91be9fc7043c089810b1fc61f2268bc10f023a14fa688cd111a2e457289fcf9d227d472e8e587d0a64b1f4c3be913c9f373e6c3e553238f92043c021802b042201dc87a53218f9613948fb4dc58e82371298fcc5d1afd4c766b58d111b094c6e89b8d512271332e0c0910c999f333c6658e58a6331f2c2759106a62f435c75b80a8a62b1f2c78d8f4705c23dea989ce8f0151459e3e580e522cd3f161a582a505aa08647e253119296252495b8f670fa53fde5e38ff717f9334e48d8081123938be7178cd2a61f03940799108a61b435c79a530b9d1e029a984c21104261f244269006a18327e42a789f6a12f2df484b8e3321814c1e3e584e723ed4c162368d80a607063c6fd53018ce219e46c052278f9e043c73052c58f96342496252c9a592489c3e45099a12e4264860cbc921814bfe27586bea5fb) (ReplayFast.packedGroup 6 0x4f3637f8f4f1d613d963618f651aaa36029e5d2e51cbe1f4a9e4c2e31ec1422e3f285e90eaa3a62824c063209136fe28b850b1b09425e7dd8b23163e2ce45a690ab1b22425c6df8b7b2706422a9e3c35b1be93bf66c78efca66f19fc99b53c59ee2454293bc1851bb93c7633f8f1ca7873a3c05552f7a5ee27229e0cb191e732cbc994cfbb265138a6275860a9c7b1f540c091109fdb3fb471e52c99b76320c7428fe11f7627544f58a051dde295c5378ee322fe389471789d113ce280471a8a5314d642fc8518dab16161f4c55291d92172431c6d48e231612427458f90af166643145a790bb1b2242c46d28b2f26532d2c9944dc98f9a46fc3c18e6498c7373c2218f9f0fb94ee69dc87cca62301a480e93af1d1e416a6e8cdd10fa1384641d83ce9b8337048638e11129625249888c631b921f2a94ed29d0fb5424e6e6909325921f4c71490c114254b266e690931c5248945084dcd9b7637344ea92c90fa23ce47d1cf5913bd4b266dd8dcd1f862752742ce850f9d3f867f087db25923e8c3ee50939412424a657c5870b554ef66b28d5f1cfe15029adc3d51f561eb43f24dbb9b76320e4c78d8f13193e8e7d18c830f914c966cc900ea44348843e44e47a5da391a87ac67f0ed93c966a68d809d231e0c3cd4ff7976e3a6c5dc4ff9896e1f4a965cb23166e2ce459492cb163938ce7198ff917923fda96fc3591c9d3f166bb879a99871e143bd8cc2a347376476d4f85a1a61df47f88fcf9f9e1f927d2c7cf030a3e92933c7d30f9e3cdc80a90691ef641f41cd8f32a4f710f428b8e0e9f772ddc9768b74a4d746ac0aa8fd4a76f4edc3e7532da4a6434c74c5085a21a4214105518783063d32842d2530c154efe19193bea76f4edc15787db0c8a1f7a8c0ce6f0edd4ede9db87dea6eb1dbc76f859323f614fa9dbd3b70d7a1ae49ba9181210a191432586410fba461c37f80f1265a49ac3b68fbb1e061f4c39e86ff01e23b748fd85371d1e029c79691be9f771bfc35c876f0d7a182c2c9853f23f63b7a996d0850fa2078c9db86bd0d724dd48c086450c9619043ee86ff01e24cb43ed876f0eda39bc3a08fbb0c1649ec17f933305ae1e6a93dc7d105f20b9c93d92669f77460484281e301e2442a8c3d1870dfe042c76f51878fb603c48c387cd1f760b5c9b282ff1f0a4c7c630919d1b0e37ea7ddc7cd0fb61e643a08fbb264639b46c391a29f771d043ed80f11f7647dc9d987c8a76f42148c0937501e20ac43ef86450c821f6c3ee93b71f8a3c0c3e992df05f20b6416b8e910f961e6c6f187631fe23c943e8901f0f9243d4108802726494b7e9db87cd01e242148c08fc505621f7c32586410fba499432287db26ea0bfc93d92df1f094c96058923308f616ec2d88fdca5bf0ac40788e9f22160efc1c2906325be33dc7ff87c922d238b410890f718be02c27a5d3b50f913f163ef93b70c821f749ba92f31f8a1f248d193b71f8a407c3e451a38f9a03c43e582d91cfa40047074fc5a5e61f7c9db80f123024214158864b0c821f7499686450fb618f49ba86bd21ea08440138fc51d8e02c46f491a3194a418c19187d10c163ae42ed87d31e964242996c2cb05ca0bfa7a5c7cd0c1617747ff8e0f0a6e102478653b78fbe19043ee86450fb646049ba86bd01e23a749db82b125e63d2a75ac53723f63b6c76587410f3149963a083470f313d2e94f91fb1db5421635a90851e963a6493287630f453d2e3f2877d0fa63d447a58eb4a0230cc46c14f4ba4ca0d1c7a5918105624dd40788dd30fba0b5c1db87df21960ce419883350fb61f347ff8e0f22d23a9478d87c9004e37a4808831b0212360a75ac7d30d6a460484293750d7a1e64078860b25763ad43e853afa3f63b6a7a5d181210a03c488686bd0c15421693290850e820d1c3cc508581e246043f29253210a4dd472850859f12442a7efc7d116822cfc7d6824504a2360c7ef91d4a4cb499484287d10fca3d2c3e9877d0f353d2e9ba86b9030a3794904876ca4cb42143e8918101e2499495d81d91e961f7c3e881850d72191432586410fb61f74157936505ae0bfc9d78f351cde1bfc3b753afa1ae4c7c9d753bfa7761f7a932d18101e21f4c7a5910b24a6499484287d10fca4dd435a86b90ede1db43a28e69277e1f743cb8f8d0fbe191438887db265a1f3474e93250e7a371c9ad532d8f2e39a439e926ea77f19043ef4f4b8fca175c35e860aa4cb1bfc3ef50858fca1d248c093750d6a1ae407887711d6a1f4c2f490849d6b1f9475a92651e953ad63f28749206a3ad474c5265a4a63ad62ef910aa3034dd435c83db07ba0f5c3ef87e523021f4c37f8def0fa206146f2876ca303378c3f253758d721af46ec806900ea018c9ba8d7f1b3246041ed83dd07ae1f7c3f28eb50fa6499439f8c809d6b1bfc6f787d103b24b6c986518180c601d49ba8d7f1b3201a43e5806f0f92376435c86bd224a1f348c087d3220e32046e7843f0fba1f7c32287db1d6a1f4439f90d504264efc93291cd0f3a1f947f88f8526594efe19c82d71ebd3ad635e80690f9644946ec91810fa6441c03787c90fbe18f46798f210f9a48149db86ff2481460635e80691bb2441c031937500ea35fc35c87df23021f440ec930d0dfe39bc1b0876ea3031af403487cb224a01bc3e4843f0fba1f7c31e842d19e61f3407893b72302))) (q (q (ReplayFast.packedGroup 6 0x432c707905721864cac3ed8e7d25da447406d93650f92085c01390fb196e4d42819cefb20394e8e3a08ce501ca1f349d187cf00d23b6c7dc8e50a7471f3c0348ce50e821f347ff80e5274645743cd8e511fe24aa40fc8d7d0e7a40cc747901d015e3bec1c08c6123b64c9c83f8d850fa6458c68880b5251e48da9d1cce50f9e01a43a093a30fa24d7407287cd1db6489c8fd87c91d4a383a9aecce50fbe1f347ff86ff26ba14dc77d8e8f20394e8e3e7806919ca1d0407287cd1db647ec9d192270f923a9470753a38f9e01a43a08edb23f633941ec87cd25b21f7417187df0dfe01a41e987e501ca14fc29b8e8f19c240740578efb0112383c3b78dcf19e23c6c62784c508624e8c7e5518d8fbe0f6437e876f07b60f4c3f287df25de46348b64c87990e00c4a09805f262d3646082818d1bf542b68568d911aa62d328b5c7dd16ae45aa643cc87191201ac8954d6d9f3a1e6c6aa86c4993339443a0879899cb4cc46725315a0fe3f52838c7df0c8a1bd482b4eb39bce1f72861d15d0fbe1f346d9854d218538ce50093eca7c71f7c7898f5aa16b36947f08b3516962d1471f90b527af4f5c9f18e3299cb1f543e7806919ca37e47598f891bca1e62759cce50f9e01a43ea87cd1bf239247258eb31ee2175c7c487d32722383c6e784c51e3641c498a82e1193150067db87c8a2db1bf4322916ca7df1bfc9404ce58fca33941e887990f9e1f9467283d1108a4fba839c7cd22ae213c8ae53ef8e821f343ef87d51f5a392472584eb00d24fbc3e98edb1ca241cc8fd915d1c1e373c3cd8f471afa50340538e8f1f72337a9f7c7df1f5a4fbc3e4940121021f6c7ad864520da359c6b693b8a80350c43e6850d1f6e457429b854d252d4fbe68390cb0fb5341e15990e099cb339468387cf27de1e62683c7df0f9a1cf467287d50f9e39243a08df91a0e392c99884f300d250047368fb922dd50063e6850d0dfe4574707905d2482348c217840720621fa431e873aa7df1f3472580691d4a14347074ce58fbe39246fc87c90f9e33949f787d30f321d04a0087db24ee1f443e4807725b2418437f87dd0d6e1dbc991859323d9339603b8e4b1d7a339496c87dca86b1f3437486f3286736fc8df54318f9a142c6d950dda1ba1f6aa10c73d20614fbe72593ef0f925084948cefb0cfe4a42a10c6ff0eda1cf43e691ad2842141c8df511b87b2446aa17d0eb239550b63b68f2d1db950ae0729110a85342246d35427821639b283cc2b3281a41e43ed4e03990a380a8dbcd851cee46daa12c7070cfe1dda8b3d2770f9d32ae6558cb922cd508e9ac87dc9f2b1f3c08b902f869e3b6a802ce5b200a40ba8ddd3650fb5365e38184110a6d41ce3e787d1030a07a493b8f351bea45141a59073072e4a227edcfab248214dc8218d771ae6144c6c24cd39cbe360c1ca8fd499ff246c48e8cff19a63f6c2448d971b0243f43ee8b5523753dce7b98f94a2474c7c89151ed8a7e490429c91fb0f923a3c02191eca33f467c2fa5099a15639046a98b489c2f4f547428e1716622d2c71f8fed27ae4f8c84c4f1996462c7c59c8f18a40f009c9035101995232cc8805145a28a1f42a10cfcb1d223afa8cccd6f0fca34c46a68e090eb21d6c8ca91990e4e0eec3548d551aae4532701c2a31c05425e3be87a2a1e719cc8f9511fa5523fc43d04f198fba43f478c4fbb8d023e2a78ccb57215a479c6d787dd1e323eea6b8ce251905437632290dd1ae2447c42590f2a2d745ac84b5401a8021f7a6cbcf191b2e3fda713d17f1c4d507e8fd8e0ea83b3e243f24fb99fc61f748fd87df28024cac3ed8d871e360b447dc4fbb997a3eec6c1541b994a4a72878d0f10f91506683d9122a1e300c474786ff21e21f6a8ddd1bb212d505e48d8fdb923a022c7ed52b387224acaa0acf6b0fb941e632290791e8d504e92b807f225550460a98d82a81f396c3b6540d85460ab47bd4fdb9236247467f8cd31fb5502e78c8d931fed49c685892712175389e7128e2712ca502695b90c6a80f388c84e5405805637a2a01cd8f09e24432766c2191d99500637e864520d94b7e3f2838b25bd38be9df8e2ea7f31c8c1e74fad9f5a1f52915d22b0fbd3eb62788f08997b2d5c3ee8cbd1f5a479c9fc53ffa1464fd29f8d3f10fa93b4e76987d4a7fb458c63c8f32a7f736a49f29329963e4ca29fcd0971b5d4ca66d28b351fc22d3c99451c78fa2471c6c053299b224ca263acd9d1b0531ce6398c751fa94fde77493f59b564f6a9f9c9f923fa27da9f8c4f11c914fbe3ea84f11c914fb671a93e698a736ac6d493db18a54fae6598cb9265d4fa66d493e498a74f9484b4ff99ff225228c5d0b9216e2a8c85d922524e342bc8624e2fa0c6415a847c6ff273d3f867f0908e9907320c7174fbb9f7649c2742ce8519063f848c54ee19d0a320c770508d99064232711cc831c45368e7f08da29c2f3a146418e169b4b3f846d24ff399063fca859cfe12165431674290c4a127424c7428c529c333a148498e18a7cf3a1452953e59fc22c229f1cfbb16f137366e68a089b7736ec4eb53e19b9a282a9efce8514ad4f767428a5aa7b73f8458553d99fc22c329ebcfbb16f54f567dd8b7ca7a736ec4ea522b980248aa79ccb3316322d3c79c53d185524f427fcc94b23b23fe2792cd551e494f4610a8ecca79f417437f848b0ed9) (ReplayFast.packedGroup 6 0xeac6c5864120ad362e3ee804b1b1539861e987e507b619fc9778e610d8d362e3ee8d8b1e9931463ea87df0dfe0f4c3f2920301ca1f3c0349277274638f482f921926ae3f2c79792ed0fba1f6c388804b05c64d9474e80db1ebe43fc6e38213196e447462852038faa480c1ec92770f31480e93b908f0fbd4b2e59b92cb165539867308774a26b055c8b252159ad6485281cce831aae40e489a4f738fba3dcc32087dea4ef49dc90193a30e82509c3e78069282a1cf43ef86ff0e824c449d7853ea857363c07291509ee71f747b99240a62339fc7e28fcaa82b4e8c1e98ebd27264d64a0a52778fa249dc98893a30e8250ac3e484110fb61f3c9eb80691db6045c6ee8c6f250e480c747927d1c5243f46fc8069040207e480e80af1d6e06dc8808cab28323f2a87ed0fd26b21f7293bca7d14c6424c9eb87410f9e1f4493b8aa31de24e8ca1389df0fa624cc9568e27190636ec4f593e11bba4c44747806924fa4e4c05781b5138e27444f38a071c764f745398ea92112368c901928728561f2420887db014e0aac7db8edb1df6307464d8dc11fd6175c7ec8b2b18de045c6dc8bc521d61f7c60086ff0ede508c615873d1bb6395c5008e3927be29bc7718ee91b5a4f64706919915b63af46d5896527b6388c84e90af1c6e4f9c53590bf217236a49f28de71e3146663e985d50ba6175c300879b0d8a3a447e585b12331508e9d183d31d7a3daca114db98f9e50ac6dc5203a4064d643ee4f9f8f9e3e246ee52038fca4f5c9888e8f0f9e49f487e87d12406177c9d1804b00d24e4c7148c9b1f3d480e3f287d10e92177c39f9202a1fb49f49eb93111d1e1f3c034874127463774a158f890f9210443ed90fd1c521cf46ea925b27264ec48ce4cb99afa39fa988d3110dfe1f7a988d3a30e82509c3e780690a6e47ec76d5427a84e1f3a78cc7db16563c62a15c7cf022a01dc76d53d78e824e8c3e791b30f9201a476d929b23f642543ef527d8e824e8c3e787d524fa03940348edb1ca24f5c1e9882d255250ac928816126ae1f743ed925718c24c441508eb719d632e406d53d78f9e49f49d1874100d23b6c8fd91b30f924a6c9eb87d10e7a1f7c3f2874900d21f5407286ff277a3edc74790330edd4ef63f287d52746416c2a093bd285639fc78992530ef23eca9ebc7410faa1f3c93e93a300d23b6c8fd80e527ae3bec80e90651d1e416ca1553d78fbe1f943ea927d01ca1f3c9d18741250e01a476d91fb27ae50ac82d818302fe49440b1816120be4d5c74787dd25da1f6c0578c9b19d649a29ebc7d524fa03943e780690dfe1d047289065035e0e0417e92570ede1f6c3228f910f661b1a73cc7e508e63e747408e789fdb1f9437f86851bdd49f63ef86ff27461f3c0348f2d1db9480637f91d31f9544fe89f9200a15742ac9ea53b99b4e4f6268cc77b0ef23462730c7b322a9420e84187c8a6af1f7c322935699cb1a042738f8aa7c713c47bc5071a0e24f8a945c07b25154e8e9d18ce50f9a39841ea837f07021f943ef93b921961bfc82987db2276415c29b87c9005a37a29dccce51cc21f7c9d1868527720f543f2927d0e921bfc3bb4e3f9c7e3fb49eb527d99ca39841ec93b90fa249f41ea87e522361f4c1bc83750f9e061479a8e4d20d2499c64590d6a773339473083d50fca394c9dc8ce51cc20de491387c90ec61d9c39e93a30fbe0f543f28fab20ae33743248e72a77339843e7873d06f24ee493b87d29cc34e8c73087df0dfe1a143b64d199f3a34646c251e796462cdc85691e71b5e2c7c65e8b331b062d3c8eb93c09cc34e8c730916d0d0a436c8d687d10fbe1bfc6ca541b8fb60a84a0d80b09b2b1cf43e793a31bce3eac3ee8d95258e39fc6bb879a9b2b1f3c67287e50fbe1f3482b86450fb6379c3ee932327461a1496d8fab0e7a4ee43e9882d0e8241cc6898d7b1b9e10f46c28d95202a318c64280691cda00c41508de51e8e044405881cb20f6448a80ac0e519c939863e793a30d0a1cf43a091ad277249dc3e953b98e824ee48df87c923f639828b6d3a30d0a45b2739cd110fa241cc7398d1b226a11d423b90cca2db1f7c8b687d10dfe37ba7bcc5df0c1545b63e7874122da49dc3e94d218dfe3caa8b6d0db1bc54d16a0390aea1b74e8c34287df21b64d1283ed1bf0fa607640c29314a1b733949d1868521b61f3467287df07a61f9482987df20fa45b43ed8d210f9e01a467280e51ef141f66908ce50f9e4e8c1ed83d30e7a1f943e687df0e82489c3e491d10d0a3c4c83e90150e9237bc7fa8d11249211dc0349173226949263e691d11c1e10dc73987210e3e492427087e8a02b1f343a092270f9247443e8901503b2061498ac7cd22ba46fc98a507d8f9a1f7c3f28f1323a236cc3e950158fa207641c9839123d6061480a907d06d239327facff51e254926397871f0e4239cc92486c09ef31f347078f791d4a4e1a690d3a319ca1a141e987e50fbe1f3437f92d90ede37bc89d876d0fba1f443e487410f9e01dc9638e69200214dc20484151ca206143e98e0f1f964574690871f0f4a1ed467487e91da2130c25a93c8a85350a49ec5299810e4a629d1d3a30f321f349d187cf00d2339407283d30fbe1f9496c87dd05c641fc3e990532196383c99587db1cfa036c9b287c9016a009c9a8507f8f9a1f7c96c87dd05c61bfc03480e520a6)) (q (ReplayFast.packedGroup 6 0x39fc9684d678f9a103489d85411cfe359c3cc502d9ace40b28b3cf130ef23ea270bce170fa21f4c8b387410f31385e3e987cf1c2e3dbc0348933285e47648d08aa51856480c7218a632126346460e93e30f9a284c912810b284e3e9c6e68edf1dba29ec53986871cb619fc3b98ef11d520394a1580e70fb62cac3a485970b26422456d8ebd178a4e2c3f28fd9123a27246d193b912ca376c8638e0d1ae2388ca038dbb13d228145008eef27da29bc5358ee3217e3ba485c93f527d21f3c3e98e171b221f7c9018c0120ae190435787dd0f422ee4025933323ce32841aa8f7b1ec54f8e3e780692726396c3b68edf1f72379268cc7cf1c2e3dbc034942f0fbe4e4c84087db0c8a41aa7b7c7990e82385ca138f6f0f9e1f4c3cc87411c2e489c3e48d19285e1f7c3e693e31f5a1f940348e6d1cf23f8c09b906b0fba4edc6314f6f8fa61e643ea87410f9e480c03480e522ce3dbc6f64f638f9e3d8c67590f89a3350bc3ef87d32406363c27887d526f24aec7818ded20d61f947d586b30e2e1e6439e90350e7e3462631d1fb1c1e1f343e793931cf2318c09a8fbb2835326687486c4a85f1bfc3ef4fc59f8a419a8a8cfcf1f95385e3e78e170fa61f440c280691bca1e6270bce1724064544a178e4919321f3c3e98e170fbe1bfc9f8940300d21e6476e91fb19721d048d987c91b2e1f6c82e8e8f08161cf49019151285e3af46c784e3014e326c15590911ee545463e987cf0fbe385c64c86ff27e201a465c8f7128561e643a08de50e7a46cc9d781c50f92417494f840b0d0e37bc3f28e791d7a45448ce84e31ee5500e90187cf28061a1403493750c154fc690187d501ca443264ccc9927e23a3c3e987cf00d24f6c3ef8e17240647a4a17940d20f23922a06d393014e503472450799b1e13ac83c80a6a3d33a3c3e987cf00d24f6c9018f7128563edc05387c90f3237e43a09085236650329f8c7cf00d21f7c9f887410f314fc676d91fb20b9326670b920319324fc4a17c0e50415326664c8e172406500c7b8860aa3934a5c8e44c999c2e480c3ea80e52219385e3e780690fa61f3c70b87d1030a32629e2c1d92789385e3e780690fbe32e470b8a13285e47ec76e8798a85f1f4c3e787df285e47a49ed8cb9244a24cc37f8c1d1f86277c61592031c86298c29f85370a365004072942b01ce2b6c75e85df26ea4e542ca8bc512ca1f947ec867f0cf21d0439e8a7b1bb646cc8f08cff180236baa00ce8f0dfe029c64d86871dbe4dd408a81610f9210443ed82ab1ef638a47a34e1782ca3b743cc4cb98dfe1e643a0873d0f364ebc29f8cb922b947a6a1787df0dfe1f3c342942d0eda1dbc3e68741200214fc2c991e909e2182a8f4d42f0fa61f7c37f86851bde1f94753920301ca3c0aa17c7d3285e4f6c8f487991c2e50043e68da91c91385e3e9942f27b61f7c3e781fd1c2e1d0476d86ff23f614dc7db8e8f0f92407408a8687281a0ac41598f8b0fb5385e3e787d3285e4f6c0fe87df21961e843ed82b3203a438474787c90dfe3f6a9edd2030faa4aa40728f511bda071c72887410f4150bea17840d0f921e643a091b327b61f32a17d42f1db61d043cc542f8fbe47ec82e4ceb831e33aa73cd20301ca36aa7f1cfe31dba1e62833ce7f20cd3dbe0ee8f6f0fca1f443a4873f1bca39e4a1752c9a1d2449aa06c7cd1b1e13aca068f471b9e1e647078741200142668748d931d354f963e7811706923b6aa00c7410ece3b748d991fb280136a63e780691b1e1e643a0876727b640048d99401a80214da9edc7410e7a1d9c800853f1cfe45746be879a9b57077410553e79d223612712d3b70d9133fe59587db154a1f4c8ec91a11ae227444f38a0127da29ac85f90b927d238ac50293e114e63aa484493b921263bc46d18e3914de3b8c77493f51646427c67f8e249f3f0d8c6c153df8b621e6a903d2070f914f7680293269dcf04c46fa4e3ba1ae495aa07c6ff281d4f869f08e3a9b9b373477353d9a7c23b9a6ddcdbb13d94f4e9e989eca7ab36ec4f54e2ba7a627aa711ce231c55390672093d49b5b36b49ec4e3b9c764f72773cee727b938e671c93de9ddf3bbc9ef5327a64e1f3293bc60b221538d67c587dea00b363c8024cd399a61f4a8b0d1610fc948ce8399232a69f4d3c3e65053a0a61f7a641cc830fa936466c887cea5231a149484d079b1e341a7c7cf8f0f9d318e21e8c62a65b078c9964e119c2239629d1d2bd0fa94dee6ae937aa5170b7c9455341a6821f92943d2870f9d3dae7b587caa407480c9d18e3524ee0f4442187e51f3e37e293bd2770f3138d63ef93a324ee1bfc724876d0d6e41826d3c9f902a227da641c5d11bf138965528dcd1dce4f7453987d323b246847128c831b7627444f68a051dde4f7c53790a72112369c9ec89e7140238d49f38a6b21523ba46d593db16462cdc85f90b91b524f9458f8b33169e4264849909b2166383485692c91c2e420c7fb52958fb62cac94a8f389c6729ac4f38e329b8f36347e04efb8dee144c29b53a3a4ee1e64901820124ee1f3c9d183d907a61f9403487df266e1bfc9ac87db1f961db43ee87111df6396c74e8dc7253d480e3ea920307b24a12901d20324ee447a942c7d524ee0f4c3f287df0dfe4a143ea8c5103e61f7c37f920301ca1f3c03492772746078473087db24ae06bc6ee83a906a2) (ReplayFast.packedGroup 6 0x412a84ad1fb0216045484a87c898eb31d48fe50e3940a4f8293fc7d11ac249fa759cd8306623aca797cf2f0fbd4d2e198934a9cdb40f40c4835f1afe0aa41c2503d853e40f27f4cfe90f9d4af695e87d4994f481c3ee4ca19942329c99750879f8214fa7f7cfef210d3df67be87d501ca3df473687df0dfe438c3e793230d0a3dac8fc8069244e432c82b87db25da1f743ea86ff0f9e39149018ded20de39448fd8c6f1a4214dc3e4802d0086084462780db21ee43ec63581c518ca315465b80bf01863b1490d8dfe9efb39b43ef86ff21c61f3c99186851c8a3dac8fc8069240641bc72891fb1e5a31bc84a905d1efa14fc3e48409082a1f6c6f3811b004e1f748308fcb00860844976863d1a5243dc6da90fb1b06315c7988f9b1ec231a475380eb03ee07f480d87d3030a07243e88cd128063b241c18ebaa0371f34305915d0baa48d2798c7cd0c16383c7b88f891e1a17748118f9f0fa1438e7b590e301ca3922871c7df21c61f243e780691ed61bfc99192911e6239148378e5123f63d0c6f3901b015e1f7483090cb18c2010c97687db01b608447d08eb6a1c73dac87180e51c91438e3ef86ff21c6489c3ee50e38f9e01a473687df0dfe4c8c90182e321c6489c9d68edb1ca2432c8fd87db26ca31f43e885371d1e3edc80d92390d0e37bc3f28389076e3cbc75253ad8f9e39b43ef86ff21c61f549919203244e37b492980690e820d1c1a892171f96432c82b87db0c7a31f43e8876d24821dcc34387490b1e406c3f28e8f03ba14dc77d8fdb0fa6143481893ad240a453a63ec7cf0faa01a492b9203221a37b463e82e3035e37ec8fd8ea500960ce48c350e39cda1f7c99187cf00d2480c7e590cb0fb6495c8718edb1ca247ec8758c61253e3adc9c982e300960ce4627936d076d438e73686ff248235cc99182e30f9e01a472290e30d0e4ed494f87cd23f6144c02583391bf636148188c4f01b6451c87581c91aee45327b5cd8f0fbe1bfc3e7932300d23dac3e492270fba0b8c7cd8043098a432c3ed8e9d283e481a7b5c7cf00d2363c3ef86ff2646480c7b587d51bda4de491387dd05c63c6c9958edb1ca2398c8fd90eb038e3a940258c4f1da1489e3ef864120ad4cae9918d8f24061f3c03487df05c63c6c1db8edb1e5e47ec7524f1ba6461f3c3a0834720ae1adc3b64f6b89d61f3c0348d8f26463dac9ac87dc9ed70b8c7b58f1b0f9a143499552f7a47e3f3aa07c10b1b0e1f32752c7cd1d4a383a7cfc7e51f3e3f3a9c9c7cd1c1e4e4c7524e6da7264c8c73687cf02161f34034810f0f923a948fd8e0e9cdb1f3c03493231d9639b43a0940f0fbd43c601290f0a6474c8c97b92270f92385c7f19427266213c483993df0c154cc63e792f726464cc4736806901ca509c3e68fb91ca14cc69988d8f1c914cc699887df1c2e320c6f187e499074bdc99187cf00d2385ca1387cd19061f4488c8e5b24063f848fd810f0222361c8ae8e0f1b661f242a68dcf286a43746438e211ffa3eac83d8ffb268143763e6915d0a9a437483b94318e7a46fa7f0d3231cd936966d28fe0a2331f3c0829118a6471d043cc5433877a0f0468f50778f9a1f6c86e9077286543763ed86eb21b93f8e7f180e50fa93f8e3ea92f724061f3c70b8ccb1bda01a49ab87db0f9a387c3ef92531fc6396c3ee9323286241cc2a694351f563afc7fd90810fca078c3cc873d0e7e40c489f52f7a5ee392c07292f7a5ee46cc70b92030f9e50b49ee87df0dfe3b4c6418e491bf21f447b8806923861e643cd87411dba3fc49d78117200a46048a853dda85a4bdc70b87cf00d239243cc87410e7a4ebc9ee542d9c2e480c3e78069285a1f7c37f8e9119d21e643cd87410e7a379476e877d1fe24ebc63781170a7e405c8a8542d8f9e01a497b8e170f9a1f7ca16868725223d2aa16c6ff0f323b7c39e91fb264d46ce8d992a91fe21e6a8d9d1b325ee1f7c37f87cf0d0a01a4a1651b3a3664aa47f8879aa3671f7c3e68e1725ee1bfc3e7868522764e7c3e487410e7a01dc99391fb1db533a697b86ff1cde1f3c3b78f4f0d0e1a14072874100d2029c9d78e8f0a6d4bde97b87cf0fbe01a467492f3275e46cc3e48ea11b1e3922750cfb720b933a697b8e170f9e01a497993af0f3645742d88df8a5ef4bdc6748e170fa2480c6f187e501ca3a8297bd2f719d21f3c3e89265205a470403493e51c2e37743e792030f361df47f890d11cea4542816d2f719d21f7c70b87d124061e643cd8de31fe21f941ad86ff0e7a39d46e48e590e3a3eaa932c7410f314bde3ea8ce90fa2385c07292bf1bc61f926d3c9df14023bcc6d392f7280d33a670b87cf19d217443058d8f00d249943cc92f31d2246cc9d7902d0f9149962e8860b09e201a46c784eb0f9a49947078db322ba373c2a68f471e361e6481687c91a0e4dc486c87daa4cb49947b6502d9f6e40b475a4ce9a4061f5467480e5221933a667487cf1ace01a476d4d67a4ca1f3a674cce925523fc43cd4ce9a3f61f3c67481150fbe34843e44ce9a3f61f3c3ea8e1724061f348b48e0f1b66457467485430a9a359c3e480770212046c3ef90cb252e337c3ed91791bce3eac90b802d0c7a1f747de928b0422138423a85e721ee49947288c6725a207c43cd8de31fe216fc3f28d8d20f64b22968c7cf0faa394487592031bda494c0d987990e7a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35fc6f8903d1d5950b67be87cb23f61f3c8c48f891c51347681e8d1ca3671f7c37f8e4b9b123f2a907c687241d44fe747813f0a6d48ae60e922a9d2b1f943e88fdd08e63e747408e950e5e1b1a840c7df0fca1c447e54ebf8dfe3cba7dbcfb70a6d4a7e58f929ea6ef17449bb5121a0f64482878c1811e294e8601893a121e141de32287daa40348043ef4ff99a6a3fe2985c48b0d0e376498550ed9efa43b43e54e0b9d1e10727a8c7d31ea2382a702c7cf21d63812703c7dd0f92086c7034c539de6314a736c31b1cd949fe37f87dea393472466f518fa31e1f326e1cdc30fc9313e2eb8c4ea6970b3c9a54d5b9ab649fa8a9cf7122a5380e6458e02a1df3df487753199efa4c627fccd391ff14d066b9931ca28b39bc8a24ffb8dfe1db263ac15118e93ff67be87caa79b4c6488751b99efa1f2c9d9929b0f9237648109106990f1e646438e210fa20f641d691b9279938861ec83d3268a1f928dcc79907a61f943be87a2a79b1f3c3e98f7503b206148fd811725664f32643c7cf0f320f6c7be87cb07a61f941d883af07b21f3464391b91c42363c7fe92911b7e1f227fec6ff0ed938863d1877b0dfe3c743ed87cb0eda4b3c9809047205136fe3e6843d1b7e383a643c7790f45437639e87411cb6146c7898fca9cb71f3c920853f0f9247ec72d51678a36459c73f5435a04e0eda7fccff928121f2a7f0c7810f35375692981dd20553d168a087a31a0a3d12635cee3215229f45358fc318d64fb271ac67f1c694b369668dd4a39b1f5488691cd22214d163a49396a74b4e943ea4e339c4638cc9a24f818c7a3e0272dc06f1db546460ab9190a2331f440c2928899071f3c08b83491db54cc63dd8e88a5031bfc3e7871520f6367408b834f25024cc2773c7d106be3b9a7dcc7d503b240dc4129110a7bf1f540f1910ea6633dd43e84c75829231d2a13d33525513f8e3e78185248d31766308c5c9c2f1d047b08770a6571f2c223920c99eb318467a4d579b02355c6ac8e989e371f2c7869106a83f3d843e75021a6aa32ba939d2730fc94d5621e9354995f373c21e91129cd336648245003a76a1f7c0f99253105a1f2c3cb83af0e7a1cfc3e790030fa207643e9926d1da2452c8d88e690aba15346ec903f1b9e44ca801c7e524a61d247d992a31d321c447898e811cfe400c65781d920414ed60fc92a91fe21e6a8e6c7df06f21d048e6882d0fca1d249cb51cd8fa21d041d691cca7271adc8095409929649144a452258faa03c41eb8f02a6071f3c03193029de745fc6b889d113ce28047799225280e50243e94e8b8f96128c7454c539c5645fc6b889d113ce281c9f08a731d5238e45378ee321424ee49f68a6b217e428c8b88c52a53f2cd459993831631461e1678d7e9d4b1e2476852398fbe190482b4c7d859e0eda97fcf7d25fe1f2a7e6c0631f994d869b087d2a75b3df43e587cf224a361c76d5011866a40427d0cdfd267b111c21f933d0f99370e1728dc29d770b746bf53fba1d63cda938c7d3154a489493853358e820e8c99a50b7a16242dc9fd5359a6b21f7299dc64126754c162339304a0c341846978fca9cab440c72a52b3a5661f4aa01c7db063e352a6fbc5d70c1531ee63d8df699a31fec728527ba4f61f328b8d0b923162a94a049406a31f397c7e3533fa67e1f2a80dc07521ad46469c290489a8747ec6ec8dfaa7231f2403793909dd73bac3e550fb87ba03c410552e38f9a1bb494b8e651a2215027b0c3470e821e62753c18519a53f1e7e387cc9a6f1f2c69b8d3b08ce3202627cf71189d395697e8e549f371f4c8078d810f0a452a881c54f22054b2e59192caa78f4f1c3e84f318dfe3cc43cc874118d214fc39e8e7e9e6334a47be87cb1e623e6c74784eb1c5217447538f61220e4b8c81491090f321e6c87d8d431ab23d9470586490f26464420e92410e7a39fa971cdd90a4614fc8fd92e29ec33df43e58f311a5213ac71485d11ec23a9c3ed8e8f19e2406c67784070a4614fc8fd87990f3643ec8c78e0b1a7a34d46ac8f65228219046ec92210fb9463e3c9918f22e21da49d4501b9a523df47988f9b0f9613ac71485d11d4e1e6487d901b0ed21b1280dc79b0f3233c47478d551c161e4c8c8841d24821cf473f4ea78f9613ac92a4f618f9a1e643a086ff1ec231a67ff87ce9ec314fc39e8e7ea1df4c6467390ee9f3734a420687c9081210543e58e290bba176c27586ff0f321d0491d87e90f9e3e6c6738431196e04543e64f9b891a4ce281dd05520753cc67be87cb1e621bfc9db90569e6313ac7244c578bbe38a2757c4e51d5e3de4626503d863640f2694ccdf23921f243e7806f1a51472677d8509239134a666f91fb1d963b6c3a087989bff3a743ed4ec58a0e143c8e44cb789ca468c8a04c558bae13ac30552a39ab635846b192a2a47b3dc42ef85d7247a1f429b5d36b1e69435630d90d498cb103401687c898d72804a0389e8a7970d7c9e553c58fa24f147585411a5fa504286fc2b321bd43ee7f891af0f35313e9728e58a68b42fc85e8a7d218a3f0c9a24c6f9f221eb43cd4eab841e3aaa837c10b0f9d37b683192ed20ad480e1c583b6a44f4fbc3e85381873e4e0294cd2990fa147e60138de89ed7148c2038540a647191497f51fd8e0614da7f5c6ff1c8948ae9158fea9fb33f647f54e1b9c363faa825c7110e2e) (ReplayFast.packedGroup 6 0x4e549e7879d0cea19f43e891cf228132de76f87c903fa50b469487cd03023f6c3ed87cf21c2045429b93410c023df43e5853f1be6468c65b91071a16339c830904e9cc73b7c3e481fd285a34a43e681811fb61f6c3e790e1022a14dc9a086011efa1f2c29f8df31cc6507c65b91071a16339c830904e9fb71f7c7ed92110f9d3f6e3438fdb1e7e1f3c08a806f1db93b7e76f8d290f9a0604a168537081614fc6708df31efa1f2c2758e291e42342c8bc924f250248a43f48d0921dd4a063ef863d25023a228bcd3b722f13b7e69487cd03021f7ca168537081614fc6708df31efa1f2c0fe8fb71bb238a487790ed1a161fa431e91789e8734a43e681810fbe50b437f853f1e861f247be87cb1a521f340c087df285a07f429b8df31e563384208840b0fb644fc76f938d0d0e0abc7fd92ff0e7e13ac31e924f26c63c829c6c40b19c2029c6ec938c9dbf50b469487cd030207f47a187c90a6e102c6708df31f6e37649c6d3411efa18048a091071a16339c83087e89e8734a43e68181285a07f43ef905d0dfe14fc6708df31efa1f2c7a18415091a124c9c687d3228241847874f439e861bfc3e7806f022a029c76586871dbd4e3637f853f20ba3df43e58497271a4bc47f187d0a5e31f3c2c98f2d00de4bc29e2c7d30fa2061495993c49a5334a43ef51db85460d641c24f4180d23d0489252759e8649d470752819a621b0a731cf610f9d34a669486ff276e45e2694c7cf03fa07d4a168d291cc64a047be87cb1c5213ac8ed910721da43bc21e8d0b0f921da48fa93230fb63c748cf904f0dfe14da8cfcd270ece14fa8edc7411efa1f2c7148dd919ee3b6c3e481651c1e457421884391a46476c98587670a6d476e7be87cb09d61b148fa93231a1e1f6c3f490df08121d9c29b52819efa1f2c71484eb0e7a1bfc82e87cf0a7e493c6708d27250237649858edd1bca476c362876f02ca3e248df8d0f0b26467a940cf7d0f9613ac88390ed087a342c3e492811e35398e7be87cb09d650b40fe8e630dfe1db49cf86870f9e449489f80a69cc73df43e58e630f9210f43e7901f26324bcc0b292dc9cc71e643d18e631efa1f2c71484eb285a07fc0fa81fd25ce45742b9815d02d6059486584470fb61f743e792f31e3a0edc65b82dd0b6a1f4c8b18f771faa3d9c77f8f8925be19ec64c87e4a5cf1e8c3e78d29285a07f49735211a42247f2973d2f31efa1f2c71485b10fa613ac86587db1e3a4b9c8308f6521de10c4a0f8e0e9ecb35f47be87cb1c52348c7b293390aca413c97185369ecb3df43e58e290b621f4c69184eb1bb2507c233846d1c1e3fa47b284390fa218f47de52e79a1617748a087d1030a4baa91dcf7d0f9613ac37f8537247612348278d0b21d93c769ee90e09a5350b40c087df1efa1f2c70791691e1610f43ee87c91a523c7497393b29e3b3c743ed87cf1efa1f2c27587c9021e44948d24d298e824eca973cf610f9d317662e8d7e999f3d4c6c187d1235e333a83bc2b320ed449e3f2912723de0e2c973542da85a1f346948c68a7bb1a1c7ed4d298f9e3d847ff4c698fbe50b40ff81f518d23df43e58e290f321e8c73186ff0f9a1dcc73787a91cb23eac38e87151cc931a63a0942d18d21f32a16c1ff03ea07f40c087df285a1f4c69486ff27ba410c29c8d6b1ffa13ac3ef8ffd0dfe37cc7be91fb1bee49dc3f293770fa2480476e87731a8e35d470487590f321e8c7d59061232a1e0c73187271b0a0cec6ce91c31f3d48066ec9263228135ae3ef86ff0a72410c7fe87d323f61db43b78edf0e8235ac39f87cf1cde35d479b8d8521d63eac9008783273a1c546bd8f3b23de45346588e69201d4f760fe81ff030250b469487df0dfe1f4c8fd88490f924f7476f806f0f9d4f767fe8f7d26164d04300926322814a0694891f49a5334a494090dd23f61f3c7b08edb00de1f242848513248236146b98faaa83f507c82a4d298fbe34a43438fda9a5334a49ee87da9a531f4c69488490f923df48fd93410c02412c3d185b522823764765504b9dba01bc3e753419efa38a43e54d298fa64a043ef91fb208614e43e791891d960d1c8758fab1ae634a43d18d6b26823c046d0939d26ee4b9462787d1070a46a40c38d1d209134a63c1877d1a5236143f287d11b3a0d6c0c38f84a0b31e0c3d152818dfe1f7aa16c18123f650b494090590fa2327e3e78f611ee9416682c87670f3141667be87cb0fbe437479885df1c5143767d58d770f3541166bb879a9fb73df43e582b305624c8c3ed52818fbe1bfc8fd92811dbe1f3c7ed806f0f914a067ed87c903fa4a443e74fdb830250b43ef86ff10923f6c3cd542d83021f7ca1686ff1efa1f2c0fe87cf25021d04722834f241e3d3c3b99045273e38a42c98e66a08b1f3c3e88185208a4e3c94887c8a71f21249c7528183021f7ca1686ff23f63dd43e892810fca437482c52818f9e47ec7ba87d1030245f476d90090fbe50b437f806f1cb61f24297851b0a42148c28987cf03fe06043ef86ff00de1f241c58f7d03ea3f2c82f906125023cec700876f193e412c8934c9f8f96327c82486b72282366c3249223260150b63ef81ff285a1f9437f87cf068e45f43ef93dd0fb63df43e5905726323cbc32085671d5a1f729eec7df0e06191482b4ead871647ec3e791891d960d1c8be92af031e0edc63e8c9309d6)) (q (ReplayFast.packedGroup 6 0x3cfc33c92470f923c8493192451e6532b67bc85d71f121f4c6568f32a047494c91f93cd204618049ac8d291926469a9e6c3db01e250b28d3cf7d0c0241749ac90631a52441c8a091a71a16339c29f85371a4e338467887e9279a0f6c94053cda6b241749e64c93827a46e29e6cf7d24a650b407890ed1a1634a49e691a721de1804831853f0a6e349c6708cf125021fa2811c7cf0c024d648318dd922fa3b6c94d81150a7e14dc3e48d2719c2102c1f790230fbd48fe7be87cf0c0241746948f61247e469c8be91069d770edc63e8ebaa47f1f3c7b0935920c648fc3e891c1192646ac82b87df0c8a500a649d23f0fa24d641bb87cf1ec2494c64985d71f1247fc6638e5c99271f3c7b083d920ba0edc91f935906ee180492987e51cb24cbc17c8c9325fe1b146e987dd05ba50ca649cf7d06ee418c33f87db063e48e49e287dd225a3a7291fd35906ee1f3c92983d9285a3d84300905d235e17442ef83b7265e48fc17b8c93277e19fc3ed831f22a14efe83192ff0eee4efc9b34c938fca1da439f86c522a242646498f94a0bb4d648318f2ea6b34d643ef8f7d1e7e41747eb936323de315437f8dfd0fba38a49788d29249e49543ed94050f9232bc790910725c23764018846b1a121f4c3e78fa71b3612cc6e292a70fa24c0c8959153028638847a95405a4aa1f6c37f9405279d41769b191ef0dfe37f43ee905d24aa1f6c74e87cea0bb3cfc7be8c550dfe49046948fd7195e38a49b1905d0b261dcc3a092dd220d417682e8f3f1efa1f446948fd7195e4d8c8f78c551e9e1bfc6fe87dd1c52494c28687cf22264cf49c78df5030a1f4c92792e0a67b3cfc7ca8dd91be1417679f91ef1c52315437f92411a4e34a47eb8caf26c64174205840720473df479f924f1e42441c9068d090c7a48a27ebcfd71e7e3df49b192f123de31547a78e290dfe37f43ee9023249e47ec82e853f1a4e338499e9029241a442431e864924524c0476c876ca67b1bfc678933ca0473df492a87db0bca408c6878d0b0fca1b0c3628f2107a6404c33c87c905ba38d299ecf3f25021fa421687c9022a1f3a6fecf7d1e7e38a46948641241a1b0c8d38dfd1a1e4cf482e853f1a4e33849408db69e9f3df479f91ef26c634a43ef8e290dfe3afc7a787dd0c823eac90686c31a5634c48d38dfd1a1e36dc99e941e9e9f3cfc7be936318aa1f7c7a78e6f0dfe1dbc76a92631e42484c3e44ed59e7e4bc462a8e6f1a521f7c37f876f0cfe3afc7a787410fb63b5494e8ca3199a38a43e992530f9e4d94872839318fa39741e9941c9dab3a3c018905d22fa469c98c4c558fbe3cfc1ec92f11c5231546ec8ed5070a4b943e990090fca177c7f487d0a0133cfc71492f107b23b541c292e50fa61bfc62a8dd906b60d5c3e887cf2012320c76d929b22fa360c08a8e5b20ba36843e48e7f07e6340276acf610f9d38d63f2932f1c6a42643ed91f90d854986320920c98ab3afc7be8f3f18aa1f948f78e2926c634a493092e506ae0dcc3e98e35220e1f6c6e787cf1daa045c08a8e5f20821f2276acf3f1b9e37f40bc87dd1daa397a930c3d925e23a243e74c5587b24bc462a8e890f9d31567be8f3f23de38a42ef87d11d7e31543e9925326c634a41b08e35220e45043ed92610f9e3e248b293cb255e045c9cd51ef87b64d8c83b92530c1541de078942ca5e34d8c305925325e20f6c40d942ca5e34d8c3ef92f120ee1a1c37f876d0ede39bc30592531f161b143ed87b70fca0f4c155942d013e026c39f909923de335c7ca91c4a0ef182c929868720ed4bc63e7868726c61f7c3059253235e177c3f283d325e23fec7f586ff285a1dbc7f282fb1d7e1b141db8c910e7e4262978c68720ed4d8e2758f3ea71b1bfc3ef53259efa3cfc6ec9049264a44ca8a9c7d3072205348a99162a1e343c43ea4e899ec20e128bccf7d12c53cfe7be87ca9943177c650541fa0ba338429f504f804e02aa8e7c02b02854f3e39887dea66b0e2c8b1535986724d6265bc1d92859398e2e88e28a683378c3f25131a2621f927a1cff107161e6a7edc7471f2d466e3e78f750ff63fa2743c6c51d0e372a703c7d501e23a7c80191109dc31f343a093aca16f1f540ee83d3221d4cfe3a093b31b8a4cfc3e45191a3221f4a860ceef1c72284c8608a00a4233df43e591fb2422042c6c387cc9e3f3c7c88953f58dfe3cb2774d1d31f2d4a5694a8d7e9fdb0f641e98feca49b49343e54cad995a4c32872d04921c946463e881851eea394494c91909eff063c7bf52e99efa1f2c6ec846b25d13b9677287d0a1131a149d44dbb8f9a141c6d94dcd9b9a46846b890c71c4636ec5028eef14ea42344f48a0127da29c485390892772386484d90b3215e431453690a91dd24fd4591909f259638cc85b908d215e431485d8ee11f8629f28e2cef9238a3cd2667cccf285b50b41054e0b9c16381c8cd8420999f434c3d14c738faa06048875343a6861db281dc7cb2076441a7a9cf530fa23dc48d785df18e6333a83bcedf20ee1afa76fc3dd21f603c4a16cd292215459e885925303ba4aec3f291670fa134a63ef86ff1efa1f2c69487cd0fbe0604a1681fd1dbe1f247ed87db1e861a1c157933b25621f3a907c741241d3d0e76f87c91a521f340c087df285a07f47a18fdb0fb63df43e581f5268218043e790e11cc632dc3a093350eda) (ReplayFast.packedGroup 6 0x49ec79f4eeb9efa3baa629cf3f22f2314a8b8cf3f22f245c2779cf3f22f23bca7cdcf9b1e7d32067be8c80a6c34d8479f5409a8123cfa99dd33b1e7d503ea078f3e9b4f45e46d34ebd9d7a3cfaa03d179280d388e8bc8e229ae345e46b84ce599ca3cfa714ce291e7d4eae9d58f3e9c633df499c502ba0563cfa906cf7d24194c1e7be9306a6134c2479f4cfb99f63cfa962cf7d25894b867be92e09b7b36f479f51a99efa32026e5cf7d1b95441e7be9106a4bf497c79f52b7a56e3cfa6c3cd871e7d40a67be9028a2b33df48ac512d9efa44b267bcf7d19ed48a69148f3e9a8b3df46a2522f9efa48ba925d24b1e7d49b69368f3e9a13342479f51f79efa47da902d2051e7d488e9118f3ea4c7498c79f4e85a2f23a12846d17921193fce8bc8ff2a0273df4809501fa03e3cfa82ad0551e7d403e8078f3e9be337c479f53219b7a3cfa790cf7d1e413c1e7838f3e9e1f3c3c79f4f119efa3c42786cf0d1e7d3c2e7858f3e9ddb3df477652e99d7a3cfa761cec31e7d3b667be8ed89d8310b479f534188723cfa9a6c4351e7d3abe2188f3ea2833df48a04e63893e3cfa899cf7d22653c962748f3e9c2f111c79f4cbf887e3cfa877c84d1e7d48ee21e8f3e989b11b479f508589be3cfa78fc4e71e7d4cfe2758f3ea3cb215479f4f8388ce3cfa679c46f1e7d41be2348f3e9c5f11ac79f4c7789623cfa8e7c4a91e7d3aae24e8f3ea5af12fc79f51a389823cfa88ac4a31e7d48462558f3e98af12b479f50fb895e3cfa64fc4a51e7d3d5e7be8f56a2133df488452f39efa441a882cf7d2209339e24d8f3ea1e73cfc236846721e64c12703d0f11c0e1d043cc4e079c0e376494d4e079c0e1f4c67392f3193e1f42979cf3f25e6060487d9111285a0f5462b87e4a1f73cfc92990fb09d6182a87dcf7d1e7e381c3e981dd0fca339c97987df21e243ec0c0910d239a4ed467284e7267248443cd911503863cda88acf3f0fb60c8c6e79115234610f43ee87c925ae3aac8e7802b04224bb463b4ce782161f3a979d2f302161f3a979d0f125e61e643a093fba7f61f3a979cf7d21e243ec70387d31b1e441c979914119ce1f7c717906f03ba07643f287d11f021e6c7f892a90d0a1b1435f86a50f4e33cc7e08f82a4230534908810b0f9d48466e7817923464842837ce2f0302443c878906f0f324e043a091e5255138be79f8e2925e743c43e7810b0f364bcc7f88e2f23ca4aa2717cf7d21e21f3c6c791071b9e4bcc94d810b1e6e1e640c082011f1238bc3f2809f013a4eb499f838502861f741ab8f1e9c0f3df48788e07210a363c8a085b50f354216703925321e24214a1685d7189942160c0922d1bc61f92703c7cf021643c43cd92f31fe2381c84291e5255142167148f3e9c0f3cfc0c08e070fca0f54714910c9c0f43c46f150fba1f643c43cc521186661f7287dcf3f07ba06046de818121f648447be92530302182c703521187ba060484a8e9ea39f0c8c8e750f1a1e20d1c3e750f19e7e3df49ac818121e2363c3e7929b2766042c6ec87c92042441a63dcdcf18f6468e79f8dcf088e4452876cf7d220d377e19c8ddea7eb3cfc3e684471c1d48fe8758e50994f3cfc6e78447194d36ae0788d290ba2177c3e987e507ae36aa84ac6851e7e13947248f3f212a48fc272860b1ee243ec79f87cf247e42549fa84e50fbe182c87691a327ba48443ed91fb210a4cec3ee923b1e7e43bc725846b1d3a383a876c5d30bc61f4c3f283d51b55392e79f842d0862348e74e87cca47748ec3ef53f59e7e468c8fd87cf247e421427287df27ea182c3e68e0f0862457469187df01e248ea84ad1a323f648fc84287cf0fbe1bfc84a876d0e7a392a8d1cf3f234643b42728e25197e385c3a0876d0dfe1f7a70bce1709323a0c39f876d0dfe1f7a70bc7cf081a1f240378edaa3473cfc2728e2508da119c8d187cf0e82385c79287a2997f32fc7314e259c4a1b12731cf3f0f9e3d8491f84e52632373c73187d31db6327c8f28f37224a1f4488a81c31d5e50b2731c7cf1ec2398c3e8934d1e823b6a9a6c7cf1ec248fc3e6935923ca4d349a04e639cc63cfa65fc7cf1ec2468a842cf3f210a1f3c65f8f6109ca182c7608f710e7e43ec97450859e7e1f3c65f8f6109ca3b043cc9389210a1f7c37f8777264204f48f253219cde1f3c65f8f61014a0e1265fccbf0dfe1f7a65fcf7d0f9e32fc085810f0f9a4c843e44cbf9e7e1db43a087cf09ca182c7b88ec11e6e1cfc7c487e525d20f5c8f2942ca5d33df497493b31b961f242068498a0470cd46c14ea384220cd408d8ea2a4d749ac3e9523f9e7e34a47604fa19f423cfa8e5cd0519fa472a930cf7d24c146e63e7810b23714d6679f935909d6182a8e2c7d121ae47129acd35920c6494c300923f0f9e408c3a08cbf241e0d443b98e6f273e4cdc3ed91a91c620f4c10087e521c21f7c7bc85d71f1248f43e487d125664f146fa8e15271d46a68d591a9235e1f4486b936b1df138c68118741247e494c3e793cd266e1f6c9ac8e310cf2418c3b98e6f26860d4465f860120ba324c6568f890fca4cbc84c86c3234e3cfc7be926327261f7a656cf3f1efa408c3e792530c0248fc9ac8e3120c61d049a18c93033e1dcc7378351197e41746948cad0fca4cbc72c8ca9234e17449318ee5221233649cc51a79cde4bdc7df4c939efa))) (q (q (ReplayFast.packedGroup 6 0xf4c3058c71253a46bc9048772a35f46bc2e88f711cde38046648fe4a53b4a746f68ec699933dc46648c9d1cbe4fac8b193fd1c25397e8248ca1271533069749359203d31c697493590f9a4cfc3a0873d1dc23ffc8d94daba67e4ba46d5860a9d9b418c3e74f55810e435c7aa82ad05ba3b32650cf7121ae1f448d78ca118b9413e159904ea5ab4b547d55063a67e418c3e68c7126b23922638c7df0dfe415c63890630f9a4cfc7248e070fbe1bfc91c87dd2502330430586450c921f6c74e92af1e4249046f98e5f0fca342c77387d3030a1f44798879b1aee3eaa773c5b50f35342e6858f711dce1744787852b278d3b9e3e98ee71f82315c7a18f329dcf1f4c3e68ee7278e463c6368cd29cbf342c7b887cd0bae177c7c487d31dce463c72f91fb22ca14dc62b921ca0c71f7c8318c71267e4e2478482011ad94e2699f9388a0c74cfc30590630fca3e247b091251ca1418e831933b0fba41b4638933f0fbe182c7b0912523b633141c29255250533167b0835706b61f448d78cc520220eda8edd06326761f747b091db20da4cfc3ef860b059e0b749ee8e8925ca43943e9533b98e21f7c99d876b1bcd418e3ef90631bce1f74836933f0c163dc484a8f6127ba39ac8928fbf0fb61ef49b2831b063e3c249ac901f198a3ffc3e4907b1b064574716912723564bf4055931f189e458a836cc71267e1f7c3058f711ec21e6c9ee8ff1224a1e643b3906d1f5619143d68d770fb61f9481d838506360c7c39e87690d8a384479d833b236940ee3f28f6106b61f447988d871db531c66388edf1ee24cfc3054c71a67e3922660cd291c9133167b090189d4f3a9c3e94f179b9e1f6c05280a101463c5c7638ca721ee33146608c711b05463633f918c999740c47e54cfba4761f24037810f27553a963e990fb1d49349e3e985370a7e338469392352279394e1ed90889a4f342c69387e89f6749148b24dd187a6078ca164cc39ada486c6618dd11f661f4437f87cf0e7e1cf43cb8e531a5233ec665876f07a63fb434390811cfe399a729ce5324a640ec8868fed21c13ece6618dd10f9e1cfc39e8d6d0f2e1d0490d87d11b0e4fec7d98e5324a640ec8868cfb245a43843f286851d2a37ba729d42d22220f4c99f8f790fc93ece66187cf1b0e1d049fd873f0e7a35b43cb921b0fa234a40c093570fb633ec7d99253285a0ebc1d883d30fca394c6898f971f221acc9d64d138f72344c91d90470f924a443634cfb8e9233ec78287e49f671f447d98f050fa649bc768913d0dd24dfc8e78eab201e150c7d586490c7a1fa46b992d29f671f443f28fb325463a64898871f0e423c4c3528d131a224aac7864dd19ada330c90d83d9285a494c81d873d0ec6332e886942d24a6332c6e8913722ce4dea7e4c7cf1e6e39440b287fb203e1f22665c7cf0e8237349fd87c902ca407a661cd6d24361f4464387a3285a494c81d910d198607743f287cf0e92332c7e4905f268a4b3476586b72249332e0b286ff203e1f2494887769f9346249a24cc3a436321ca1687a31986494c81d910d0f9e1f446b687d31f9243ac2de85830b764c0466586ff22ba1db40b29188999743ac8fd8d431a7e44cc0378ccfa4761f227e4d21b190e50b43d18fc924a635b46678d5b1cc9333e643942d24a6356c643942d24a640ec3d18fc919861f3c3e986ff0fa2333c88e8ccb1b7e45743e485bf252201bc3b693570fb6437c78f8d37228235048e34ccba85a494c81d87d30dfe44348b490cb19963cbc0b2925120be1f6c3ee92ed0c9218f41098f5d0a7e0ed49028edb22be37642b29132999f46fc6659066a43735b490d93a3a67e4e8c6678797219e494c0ec87d30e7a1cfc936914b0a9a46c2867c7cf267e4e8c3f287970e8250b488893810e7a394c8678f371fce1d0474b925d25ae3ffc2b950cfa3f6059483e521b9ada333c3cb87410f9e44947f48e5120021f4c90d942d075e0ec41e993571f961f9439e86ff0fb61c5c82b8e97208e15ca90dd25303c6486c39f926c999f321c6674d6d8f321e6c3a08ff11ada433c954903b275f4cfc3e78f411db63fa49d787d30b6a16c4790900b22b9433e6b690cf0f321d043cd8ce51e3e47dc3ed87c90f9e466c3e9942d0efa1f941ea873d0d0a3df40379141275e4a8482a93269efb1f4c78f91f70f921f3c3a08f7d1c2e1f7410885bf0f9e44949098027246535b63cd8ff10f321d043e8873d0f9e35b4954933f1e824eb49d786ff1f9614fc6b98fc49adb1f446b68f9d26b61e6439e87410f363c7c8fb86850f9246b49d986ff1f9635dc8334d6d8f321f3c39f87d10f363fc481d92a91e3e1a1436286bf23ea35b46aa864923ee1f243e887411efa373475791c722723e0c7e08d0d22813e763cc87cf0e7e1cf43e8879b1fe250b49298fc9198640ec9548f1f23ee3e743e48dcd202e44e29adc79b1fe24d6c1ea90630fca177c3d887ad18de4aa47ad8f1f23ee1f6c36287c90d0e47e26e6c74127f643ac668503ba67e182a7becf7d20754ce67be9338a2f345e46e64e879efa3a1a926cf7d249949d693a8f3e9c6745e47195021a0423cfa9aad3551e7d36fe6df8f3ea08f411c79f50039efa400a635d17918d537566ea8f3ea1c33df48014f459efa3d12995cf7d26554e4e7be9392a48b491479f4e8b9efa3a2a982d3051e7d34de7be8d36a4f7) (ReplayFast.packedGroup 6 0x431c7118c6b214238cc8518dad213e06140b0816302fe060c0f98e49178a045c0838f0d16ae1f746cd8c870e7a1d046f29135250e376482480751e4244cc79290851d824ad41e983b120be3f2c9ab87e51ebe18f47898f990e421f6c83a9308a56b4ad43ef89df14c61f3c69e8d351fee366c6158fe127de29f488c8fdf2532314c9154e499d4e39243ea83db07ae1f943bd879a9c931f3c08a87c91d724cfc7908d590f353a9e75387d5267e3924753c7cf1d4e423c9908d351a724b043e981d9206e3e3c0c290c91fe21e6a960c7cf1a6a34e487d91a91e424b02847c7cf1d4e423c69a8d391a7a06043ef86ff25861f2439e9241226a3c849bc8d8719963e6a89ac7cf1a6a34e487d92450fa6076489a508f9e1a1f7475387990672423c16b83b71fe21e8a847c7df1d4e1f3c78687dd0f32383484792bd27be363c92a87db20e646de3e78e0d0faa1f4c7ba818502ae4d1a847c7cf1d4e1e6470687d51a6a423c96187c9236e1f4c6c38f75030a3fa40ab807526c146de3f2877d0f45423e3ef87cf1e1a1f743cc8e0d0faa3e3c6de87d324aa41cc3ed4ea78fbe1f3c3a08ea70f320d4484791b71dbe366c86b87cf1c1a1f5478687dd02164dbc0c08c8d24aa35fc3ed82a11d3a4e2c9cbd0211bb243b276fd1b70f9e1d043cc8e0d0faa3c343ee8edf1b7a3e3c92a87d30fb643ec7908e9c9dbf3a9c3e787410f3238343ea908f0dfe366c1a890d71e1a1f7469a8d3d1dbe1a1c33f87db1d3a4e5c95e92bb1d624c4c3f287d324a63a043c48f8d0e22410a9cbc7cf1e1a1f7433f87db1d3a1d043cc8e0d0faa1bfc6cd835121ae07c49cb8687069e39bc920859d1df23cd48bd81a127863bea76fcea70e821bfc3b651b78e821e6470687d50dfe4edc82b5043a0863bec8db4ea78f9e3a9c3a083470f314d869b08f209d4f3a9c3f287cf20c61f5478687dd1a6a34e469e8edf1d024cb48878f07192a1f6c83987d323363dd40c287c902ae3ecc7905073a1f641ca996cea70fca34d469e8e810ef61f3c83187d51a720764929932d0fa640ac7cd8f8d0b2243ec9fd90eb1a3634946bd8e05225e0454728858d19da1f246ec91931e423134990856502ae157a76fc7cf20c61f547038d9b1dbe4cac6c793792576443481587df27f61bfc8fd81150f923cac89f9368a6571f3c83187d51a6a34e48d491410fa649140ec8fb9226b3dd40c291349dbf1f3c83187d51bb239447f490eb20ee494c8154ea79d4e470476f4ea78f9e1d041a387989dbf3c343ee8e550f9e418c3ea81e31dbe418c3ea81e30fbe4afc6c7835b1e1a1f7492a87db05660e1418d8ea721f641ce7908e9c9cab1f3c83187d50fbe4afc6c792af0fb603c492a527b8f9e3e546ec806f249a1f227c7d38303b2443a8f5d0fb22653f363a08fe89ca7394c3ef4eb1a85a1f5298ad229225d394e78f8e529e7b1f940f18f3ca3671f3c1a3919a9c67277c7194f5993ce27a44ef8f59280d36ae3ea91091b1e330c3ef526b8a6e122c3b653af8f12496a786c7df0dfe379a830d0fb1f6549fe3ea818123994ce63388e770eed337e8878cdf26723e1c7248799285a1d0407887cf2586418c3e4923b25c249fc9274cdf9c1a443a99cd33f221d4e0e9ac8f869c1b3ae47c352218e824b748834c65881a105c3e487db022a3194910509fa13e38349c18b20a6334c6499c92a89d8b3b1466f536d9bb2400482a8e0e9e931bfc3ef501b814e406c0544c5b8b6e316a94ece1722113dc637f87dea66f1bfc3ef51578faa4cfc72450958dfe1f7a95acfc32569361e6c78cb6a38f45042da879a989b43ec8994f839f0631348e34dd197722edc176920b0fc943267c38f33248e491479087c89d734cfc9ac8e489eaf40847ab528d87ae41da75ec5570ab6361295ad2b50fa14e4628693909f0f1f3c7c387d3267e3af4638928d1d721f943e890c91ba2361c3a0834f06a242548ab85af261d425684a87cd203e1f2483193370fb6009c99f928d0fca3af41e98eb90fa231c47b8806f194e47ec084929d22ba1a1c93185ad015646bc86b8f4926da45426c3c7cd1f0e1f4c3e78c710ba617546c38dbb203e1f240378edb1ffe383c8ae854d1cee345c29b8ce120c23c32864c7cd1f0e1f4c99f8eb90fa231c486493af0f353e1e3e78d87203e1f247c3926b23f6466c3e88dab0f321cf48d9526ba03e1f2483191fb22ba042408d8741033e31c48648f710b6636ac1a8926b0fa2360c6cf91d521ae0e4c98a86f90ee639bc7584f878f9e01bc76d90c90f9e36ac7c38dfa9b0f1f3c6c387d11b563f326c3cebd267e361c8f58fcc9b0f1f3c3e6901f0f9201bc6c390631b1e182c7248edb1f1e1d043e993370fb6329c8ab85af261d47ae3e78dab23d637443f251eb8f9a1f3c6c3860b1ee2175c7c48f371bf61f4c1a7806f23d61f247ea927b1caa41ca7e6d33f1dc21e62646c7cf191a323c7e64d45a4763512638d33f0c1536ae6d5933f25d24d643e68c710fba4cac32087de98e3418c6388cc10fb619fc383876c998331c48319337212a4d9466087c9004e01bc83192e9267e3de43f283d30c1617449ac87cd18e24a9c94e8687015632846cd9301235e4e548fd8ca7205146be37f87dea53b1db437f87dea54f418c63892a70d0e1db437f87dea54f4a9c84a936519821f24108802720c64ba499f8f790fca)) (q (ReplayFast.packedGroup 6 0x363c8f28e029c3f387c786cd210f9e3a9c7c387d50f9a3c343ee83d9068e46cc3e990fb257e1e2469a925d24b6151492993791e7a1f24736807d20e20b749e887da9a6b49ac3e64e6d9a421f3c75391b30fa63e1c3ea83d9285a363c79e87c900de1f3c75391b30fa63e1c3ea8d2107b250b46c78f3d0f921f7c3e6910f257e1e2487d83471e1a1f747658e5123f649742a2854d252e415c8b492ed1cda34d43ed8f2705ae3a4a69ac7cf1d4e1f3469091b30fa64afc3c483471ca243ec92e854520e139b63e78ea70f9a3e1c3ea8d2107b20d1c8d987d3285a363c79e87c921f64afc3c48e5124ba1514765811b20323c343ee8d9b0662360c73690710fb54afe3f287cf1d4e46cc3e98d211f0e1f5495f8d8f03c63cf43e487df068e3c343ee8d9b1a6a34e4037928d1eaa4ecc76591fb19023dc492a87db1d36413a8d9cd210f9e0d1c7538f870faa0f643e691b3196e3fa43e48d8f1bb248ec97953458f321d047e44d218f9e3a9c3e68f870faa34843e993450fca486c6c781d9251a47543a081851b3644943cc8dab24761f2495e87dea3ab1f3c8928fe8a68b3a9c7c387d51a421f4c0ec9345279a1dec3cd5345a6fa34d469e8e810fbe4bbc3ed8d351a7a3a049a28c950f9e3a9c7c387d51a421f4c0ec81850f9a3c343ee8d9b26ca435c76791d527463fa46fd8e3b069e47ec6368d8f1b0639c41c886871faa02aca0880270f9248ec8ad52ef8cfe191436353a38f9e3a9c3e691251d4e3e1c3ea87df0f9a363c9d153458fbe325469a8d3d1d021f3c7538f870faa34843e981d90f9a366c9a28d8f1c764bbc037904900c601d43ed87c9010e0a8498b86ff262600c47d591d10a6d4d163e78ea71a421f4c3e691251fd21d049a24c958d0a3c7c73852458a1a42547954dab9a6a34e41d18dab248a3cca8a5c7450e2e3e5a690cd211c3d49ae3e78e511e6e37643fd8ccf2265348669087e524d634d469e8e810f9e3a9c7c387d50f121f3487d914b1ca2496c92993cd192a363c78f8e3a992b34d469e8e811e1a1f7464a91bb1d2538ee3e78ea71f0e1f549e68f0d0fba366c97787db26ca38ea935c7cf1d4e34843f287cd1b3634d469e835124d63a047498d8f1e3e435c77e86c72296495c3ed86450fbd452e6cd8d3500de452a77ecd8f1b3634d477e92912297333c9924e939a6a34f474090fb1b3634e47388c811e42325434386851bb21f243ed80271d2549ae75387cd1a421f943c490fb1f0e1f541ed926b1b1e32dc9bc914b0a9a151473b87410d761db2935cd351a7246a487d926b1a863c843e4526b8f9e3a9c7c387d51a421f943c490fb24b6494c9e64d438e821f3c7538f870faa37646fd810f1a86366c9358f69266e3a3c29b526ba4d61bfc3ef4d219d4e1f347c387d51a42486c07887cf1d4e3e1c6908d9b0f9a486c6c78d391a6a32046ec90fb1e421f247f487df257b1d043cc86ff06a249549cf87db004e435c05586870ed9486e3ea8cb707ae486c3ef4d219c3e1f3c75387cd1a423e1c3ea81e31e1a1f7469a8d3907a64af46c78f3d0f921e1477591a90ac637643d187410e7a379476e8fd31d2e062408d8d9f0dde360c75983871d760d948618c969d37123429b4f3da1f63c8264bd0fb1f0e1f5469a8d3d192e3cf47278fcf0fbe3a6c64e8f2124aa1b0c7df8e470f9134863c290fb0f9e3a9c92e914b1f0e1f5469a8d391c3e0f4c9bc91a91a864572753cea71a421f5475b8ff907b60f4c3f28f1f0d0a39c27fccff90f321d047ba8e1f0fa53ade69087d51d4e3adc64387de9d6f3fe43a08f750fa6387c7fc8d210e823dd43e792c30f92366c76d9049010e1f4c87d8dd9250e3cdc9fd87d51d4e3c343ee8d351a7a0f6c19c83d30fbe1f9437f8e810f124bbc3ed8eb7212640840fd93131b4e373c9a68ec12476451c77486c50d8e421431e8ea524ba17ac2ac87e91f961f2490a8f1319c635a66b490069dd31f943b08ee89b4f43ec89950218f9e1d0496187c9204244ca849c181006240840548d8f21d934867fc8eb90f321d047ba8e1f0fa53fe63e781150f923fe475c933f1e4235643cd4ff98f9e04543e4810b23f63fe469087de9ff32b747fc91a11ae21f3c08589df27aa045c531909312664ab48638e231eb2369c5038e3927c229d453790a7214a42cc8718a1327da29ac85490a12772427c62d50e3a1c61f543e781150f92366c69a815f247641843e990fb264a4c3c9169111239a1f9492993af1ca141863ea8d351a7206140ec90612769316e62d8e48a76b4e946c78f209c934ab449990e315ba1f547248bc50f9e04543e481170216041c7538f0d16ae1f746cd8d351a721e64a1393b50e7a4a1c8888d8f01de4b0479087d3248a06147f49165209201d40a292b498b71f7c87187d51c921f3c08a87c91d4e34d469c8d3d07a61f947408c87073e0eb480191111b1e4b0479086c50fa6491462d87611cf5438e3ea8ea70fbe321c7868ea70f9e045408587d521c61f4c3e490fb1e424214792816102c647ec69a8d3d1c3e0f4c3f28e810f1243fc89752ef8cfe4bbc36350ff87a61f943ef86ff0e7a0ec482f8fcb25da496431790fea4b33c4c7cc92592199438e56e8a631ff246846b887cf0216277c9ea815713ee438c5399093140a05945098eef14de429c85290b3022a1f248fd87d51d4e1f7c69092ad1266) (ReplayFast.packedGroup 6 0x35048658e0a9a5b1f943e992e920c61f5476583471ca24bd48fd901921f60f4495d8d8f24e607c478587dd1ee234b4343867f225a1f6c3e492751d46409c3ef91771bd20ddc8a84d2d8fa61b143bb8e6f1a9a379c3e4811b0f463fc48a852f5a1d647ec87d92e920c60f4495d8d8f24e61d8c3b387690e7e1e5c39e86c50d7e4bd46968dd523f604e47c592f90fa137563ea8cdf1fba37547434f8b8a7e14948df52f9a5f2457491a853f19c214da974d2e90fbd378e87586bf0d8a34b43cc86a50d3a1a5c76c8e871d5e4d046f187d3030a1f4497dcfc125f53e0e92981e31baa3e0a974d2732576363c3cc876925d21f3c39f874127521f747c587cd18ca4aa47f8879aa63b49042038529263a14da632cd8f20aa372c24c80a118c93e2e93992bb1b1e1e643b48f8b0fb64ea43ee92e90f9e1d9c3cd8ff126ae4b54954913b1d394b563cd8ff125d24aa493992bb1b1e1e643b493a90fba3e2c3ed9357203e1f2410887cf0e7a1d9c3a080a301423ffc96a9232a6af4ba43ea87992576363c7038ee0a5771f7c93987cf20c64aec3ea8e0719861f3295dd2bb0fbd49ae87585b924d54aee95d87cd0f9e418c3ea927319854aee3e790630faa49cc3ef8cc30f9e4aec3cc874126ae4b0c3e453578f9e418c3ea92bb0f321cf490493571d62437470653578f9e418c3ea87df25761e643b4873f0e7a49cc90483d50fca4d5c35f86c51e4247cc32486a519f23a2c3ef924126be3eaa9abc7cf20c64aec78f938125514aee95d93570fb54aee95d8f0f0f914aee90487cf20c61f543ef83d925761e5c7588f2f1e0640d47da87e50d4a474c34b869d1f323424760905f0d664bca797d2bb0e7a1f3c95d92510fba4abc83187d50fbe0f6490492411e5e1e5c3b18eb11f5246f47968f14a37b1f4c3e790630faa1f7c1ec92bb2412490479787970ec63ac4929834727f646f482b8dcf0c9218f491090850d663a646a487d11ab63f049028ebd229d3ea683187d524a60d1c1ec8c7d07121f947d48711202d4aee95d9325201a1f3c90490630faa0f6475892410fa6416480b4f1585661f3c83187d50fbe0f6478a8347241247ec083905b1f6e44fc9b9904920360e143e88d1d1b424fba8dec7d324a64fec8a391bd21a61e0c91353259e1e1f22806c7cf20c61f543ef900d0fba48241ec851325761f4c79783470f4644747f8861b18fa14dc7db83f126494aee90487cf20c61f543ef83d91e5e3ac4929834725763c0ca1687d10fca4d2469994250d0e4a44338867921021f6c73387c927de4724a1a852f1f6e3a34989930b00ea1f7416793531e8a1adc82f4f0f8f9e0d1c9614e0da02e4902939c7df24e638343ea93b70dfe415a77aceab239e1f9477a8f0ea79f1f7c37f8fcb1a5e4f3a7eec7d5221e4f7c9298fdca3131f3c1a38cd1231136266c48fcaa4e71e6497487d5276e1d9c9e752e9a0c61f3a694cd2925d1393e9ef81891f914fe69fc8e4ea85b4134a164d338d0a1ddaa0bd2ad282e1f4287dd0fb0fbd34e669c8d331a761f943be9272a1f743ec63887d5231a4c8495891f721f631c43ea918d26424ac46f38d331a764a7466f92530f9e3a7c37f91251e4247cc3628e830fca35340f19427247e3f72958cc710faa43ec8c6932125623a7c92a52b198e21f543e790fb231a4c843ed8e9f1d3a49843ee529d98e243ec3ea918d26421f3c33f867124c61f6c6f3929d256146368c687c91a8a484c3cc4d459a8a363c63887d5104a49843ee918d0f9e481c33f8dfea40f35146c78c710faa209490383d30fca1bfc7d587ab0d89498670b9260a31b481c7f88c710faa48ec8c692a91c5e4c628c6c3d30efa1f92903cc710faa1e6c6a28d8f240e46343ed520798e21f543e78d451b1e20943cd83d3240e4b6474e87dca40f1f946f38d3b1a6619c48f94d4598e21f5487d922d0fca35141ed8cc29a8b1df43cd4fdb8fca36047408fda98e31f3c638933f1d721e643cd87410b6a3c8496187c8a1f743ec974535fa6be3c4a87dd0fb276e1f7c37f93cea1f71f7c87d8cc29bcf48ec97050fb8f9e43ec6f392e8a1f71f3c6c791249bcf03c43ef86ff1bce1f746c7816502d234a487d8d4524aa1b143ed9207247647dc9708d4d284e3b6a87dd0fb1dda49547908ca70fb5509e64c94269a8b363c33f86710cf21f6c6a29206a7071f3c6ec929b06a2042c6fd9383030242dc1e98c7303c6494c8788d3f0dfe1f7a69fc7d30fa2376469f939f0eda43d4907867924c61f6c018938b1c3a050c29391392636366c67a4e1d8fa238743e9831d0fbe3afc88b8c7522bd422678f90889e1b0d1c3a0877099f7385c67d87dc99331d041a387749b870e246e18c991c9d408e1c4934b20460eda690d0292601352e6a583849a931f541ea81e31d61452e8a587e49b6b3b1c6da8d489d4f3a9c3e68f870faa3484786937d1c3e1f4c66787410f31333e8cd8ccf196d387e3e78e1f23d6062475387cd1e1a43ec3cc874124d5387e3e78ea70f9a3e1c3ea8d211e1a4df41a58e1f0f9248ec65b87d30f0a1e6a65bd2bb1fd2363c6ec92f29c3f34843e7834b1e1a466c3e987850f3547ae6cd8d7f23d6387c3e451eb9d4e1f347c387d51a423c349be923b23d61f4c65b8d8f25e637647e68798a6fb0f549be87e49c3f3c3470f87d323361d043cc51eba1f634848f591091bb2)))) (q (q (q (ReplayFast.packedGroup 6 0x47868f087de9a4714fc9208fff1a453d268d78f491e061dbc35b905e9e074cfc7c38d8f1e064dbc78387d30e824b0c3e48f4924821f7c79290850ec2417c9db86b31f0e078c3e892ef0d8e1f6c320863d0fba48147e08e4b22654d6608591fb0dfe14da670c73f235148267c3920920ae4edc90491af0eda1d0496e873f1b953ca63ee82d71e5145ae8d78c1c9ba337448b550239e1a408a9c2cf870fa606140ec9384a1cb1f3c1ce90e499e314fc29b8cf119c23bd27acce231eb1455e99f8adc9f0f1f5499fd33f0fbd45e67f98fa322f14cfe99f8f8722ae4d6475c87cf0e824b0c3e48f210dfe38a46949239208a1f749dd810b2536371479b8f411be23e246f08fc70fca0cdc63c8fab20ae1e6c8e38cd51a5641ec31e8d591b3e1c9c6818f50a77746bc8ab8f8726b23ae43e786ff208a4cfc3a092c30f921cf439f924127764c746f987d11d4e493c9db9056a49f3c8492792811b023b649a69222a7774fbc822d0451f553ae67c38eb90f314c860c093210e8246e2952c6bf0cf24a929dcc73f0f31379e085810f0f9a379c3e450a1a1424ee28fcd1f9277543961c990e4a35f46bc974927325ea3b343ea8c9f1bb21f3c1a387df1db647ec80c8e512576363c92a87db1f02381c3e683d924c21f748c4923b23463abc9a087c925423a8c64a90f3209e0acc68a87d11eaa06dc9a58d4a992b49cc95d8d8f1d4e32543e8904f1a2b345484351899c0e4ba464f8dd90f9e0d1c76d91fb1c1d327e97487cf068e327c8fd8edb2576363c70391250f99327e9748c9f23121f2470387cd24764aec6c792f2a1ab19e43a190d4993f327c8e087cf25ea06143e8874920c619e43a18776a0c7418c95d8d8f24e64bd43ef91c1193e3e0470387cd22821f3c0c287d1031e43ac97483471d9a1f541ec8d8306620e4475d873d0f4636649798d591b023abc9a08cfd19ce4bea6c1d2732576363c3ef91c1193e49543ed87cf031a36746c1831b24e64aec6c787df25ea49543ed8e070f9a1cf43d192f3199e4b3c91d86c50f921a1c8fc4c9fa576363c93987d323824bd48a08c9f24c647cc3a19096999f4bd43d58faaa3834ba43e783471c0e1f3497a8ecd0faa0f6495d8d8f238245043cb909725e61f4c91d8ccf0f921f448c48749269243ac3388679243d470697a8e070fbe4aec6c791c1220e4d543e893491f561f3438b87111dc2419a883d27325ea4aec6c786bf0c921b1434e86a524aa1f6c7c08e070f9a45043e792e90fa6441c8e78de70f9246248758cfb1a4d4d5670387cd25d21f3c1a38ecd0faa0f6466751c18ed21e8a6e9d2f324aa3c3e67d87da9c0f4ba493992f51d9a1f541ec92bb1b1e381c3e88ea71e1e497c07180ef0f9e374c1a390ed0fba47049438dcf24764d546a787db05664d9495794350d8a1afc35392ed18fa35fc1b0903d070a360c86b9129043a089411a9149049a336c3f3817f207d31f63ee8c7d059e32d2a1ad2e924e64bd476687d507b2374c3ee92bb1e1e363c70387d11d4e497c3e790ed2476373c6a787db255e4d949aa8347250e4704a1a82cf1afe40f46c18fd103e244b48c84f0f8f923c3c9744e07a5d249cc97a8ecd0faa381c95d8d8f1e1e1f248f186c50fbe1bfc7ee51e3a5d249cc76687d51e1e1f243e783471c0e4aec6c7876b0fbe478c90892e924e64bd476687d51e1e1f2476090ef23c634f43ef92bb1b1e381c3b58fdd0d8619247c086791cc5478e93992f51d9a1f543ef92bb1b1e381c3b58fdd0d8619247c0930124be43b476092410a4614847e092230be211f48f14fd1a576363c7e8912d0fa53f767c086a50d2e497c8768ec1269a3f726e9d2e924e64bd495d8d8f1ba61b0c34b8f0f0f92497c65f90eca5eb4ba497a87cd1dae0ce490c87dc9daf4ba497a87cd2576363c76b90ed1a1a1f7465f8f0f0f91343693992bb1b1e4bd43e692e90fca0f443e783471d9a1f5468687d103c61f7c92a87db27be46dc1ad8ed721da373c72d8e552282498c362928726ca347c6e1916119ae4712686d2f50f9a4ba49398ecd0faa381c3e783472576363c3f283d11dae43b46e78e5b25861f2465f87dd1a9e1f6c9b292af0fbe1bfc8a08d0d24c650d43e982cf07160774872835922a134369a68ec10d8a47d46868fdd9f8249026a7cd8f24aa1f7a72dc7cf0f9a041c79b8c79228d398e95d8d8f22824ba43e7834724e6398c9808d810d8a1a7c7e092409cc7398c7e08e5a9daf4bd43e6927325d21f941e887cf068e3b343ea8e072576363c6ec917d1ca23b6c87581150f9243bc679906f241a374c3ee87df0dfe49543ed93651dae353c3e84ed7a5d21f941e887cf068e3b343ea92bb1b1e3a9c0f1835b250e4c046c08dc31dad353e6c7920d0f9e04543e48f210faa18f4324921126023604362874f0d3e353c3bb8fdd0f2e07c40ab853f1f82481462b93351e214846790920d2422398c31e86491f82396a97ad2f50f9d418e96c87dca5eb4bd483192e90fca0f441a387d5216e07741c592bb1b1e3f240c6818f224a3b2c8008cf702ca3c2c7b887c90fba046c8a8835706b23acc75d52f5a576363c89287e50fa64ba483187d51d960d1c72892f521d60f446968cdf27be494c9bd90fb23f63c2c3e890630faa494c95d8d8f0f4645646d98e0f22ba39dc91d93410b7e356c6e4853f0a6e450488e85231f06) (ReplayFast.packedGroup 6 0x4f4a8f2d1e50fa63b147f690891ca61d049c692d90fba0b5c1db8e9f279a071c7e4538d8f9a47943e98fa52112394c3a0938d244a4b0c3f287c90fbe3cac90a8fca9ca71f7c37f8e52a1131f7c3428f1f1fda1f3c8f287d31f4a3b1437f90891ca63fbc72287dd209a1b1471787c923361f443a487e50716480c7f2873f05ba4262717c6ff0d0a3c7c717840d227612643e68f2d24113fb63e791e50fa61f7c37f8fed22f21a1496d8e450fa241347f48185012e3cd28f2c7cf23ca1f6c3838d5721664c1c3e493b323ca1f6c20b90b31aae3ffc29b50b39ca63c7c8f287db0d12355c3e690b320aa4c9c3e4840f0932354467051e58f9e47943e49359260e1f329acc7df0d0a3c7c8f287c91c5e103424c9359241147968f287df0f9a1f3c6ab8fff1d8a34dc9fa8e0f1b9e3ca269bc6ff0d0a3c7c69b91f50d8a1afc32490951aae4eca84ac7cd22ba1a147f78d4d212a4e7c2048d810d3248d28f2d2c31aaf1f3c6ab86851c89355e37f87dea65342c49f493289ca71a1486a4ec58f9e3b1492993cd1ca61f346ab8ec524a64794780905725da3f2c3ef910b203e1f2484490cb0d0a1f743ed8fef21aa0cc41088d6f1e2e4d3a8f2cfa70fbe1f9437f8fcb0f6a45e2762ce531aae407c3e48dbb1d8a1f441d991e51f4e1f7c3f286ff1f964914789868522f2466c86a87a50e8637348078ed0a3cb47947188e531aae1f3480f87c91b763b143e883b31c2e3abc9a087dd0fbe0cd46ae929722fa415c7d58e6f1a5e35bc732915d233649ac69a8eab0b7e3584a078d269ac3394c80f87c9076601bc76d4d5d8f9a407c3e48d5d1ac21e0c8df91fb27f6466c937517d9ca61f3470b87dd066a0cc43ef8d571b763b143e883b3252e45f48fd8e651e6e367c8c2517da0ae3eac6978e530f9a385c3ee83350fbe47946ab901f0f923b143e883b322ba466c935917d1a6a3aac2df93411d5e41ac7878d269a6b34d476881871f0945f6729901f0f923b143e883b322fa4b5c6688f36a5af394c3e68d5722ba415c7d58d2f25ae16fc3ef8e170fba3b143e88187036240441b18cf120ee374a8becd35228206c46c7910aa3cb394c6ab87cd203e1f246dd8ec50fa23a9c1d98dd923ca45f49b691a325d64c148178f0322ba496c3ef854d252e351c3cb93389a8f39bc6a68d471f0a47e43624f859f0a3eaa762ce531aae1f343ef901f0f9236ec1d98fff22ba4ecc2a68ec5252e125c7c5873d21a9394e75f87dea48b19d43a38fee9aaf1f4c3ef8d570fca0ecc37f92450f9a0ce43ee8e531c9e1f4467d8f871f4a4e9c24b91d29c9f3dd40b19036a48b1f4c3ef86ff1aae1f947d283b3248a1f248cd87d10e9245e26abc7d30fbe3e941d98fa707164bcc37f8d570f9a4b6492287dd0f920cd47e587cf2336393c3e8907b1c021a147f74d579d7e1f7a938c7d114f63f0c9384f018dfe1f7a938d40724e148c69188f009c9f06340848f369f0f1bfc8cb51798d0a3fba8abd15722f137866f08f86a67f4cfc7274eb1a67e3ac2729ce531f0d4e0e9c18f86a09b41347c34cc399863e1a6c3cd871f0d443e99f910ea0ef41dc7c34ddf9bbe3e1a712ce251f0d4f369e68f86a45b3e1c99f922ca16f4cfc85b4fb9a67e3ee27f6cfed1f0d4e9699f93a4a1c343847c353dfa67e4f7a912d33f2449321e6438f86a5534cfc9545271a2ae49c29f4d15727d141f683e8f86a76f4edc7c34e3da67e38f27c2cf851f0d4d1e9a38f86a6df4cfc9b75379a6f23e1a987d30f1f0d3a7e99f8e9e9b7b36f47c35017a02e3e1a929d2531f0d371699f92a8a1a7434c7c34e85a2ae3a12858d1572161409e8138f86a06f4cfc81b4f079e0e3e1a782d33f1e094bce0ee8f86a37305fc7c3511181de3e1a801c0e31f0d4c861eb8f869eaf07647c34fe383c63e1a7d3c3d31f0d3e3e0c08f86a2174cfc88551f987b63e1a93fc74f1fdd425684a8536a0d71bf43448feea397472c3f24fa58f9e4cfc7c38fa520d61f3493f8d8f030242dc3f2874123f219e43388f8f0fa2465c37f87de9f1f3e1c085818103b23e3c7d38fe3073a37643e4924b1ead3e967c3933f20d61f347d28181216e1f948b9cf87267e1f443a4818122e6465c8599321200644446c791b8a2e71bfc3ef4fa5a0d63e943e64cfb8e923fba835d33f20d633ec6c78f050fbe1f9437f91f922e63b3e3a48fee99f741ac67d87e523f245cc3a48fef0dfe1f7a8b9cf87267e1d043e881d91eea45cc09c93a4a3f31f7c37f90d499f74cfc7c390b703021f7c77086ff21a941ae99f8f8720d61a1c67d87e5216e06043ef814123f2407c3e451738fa21d047ba91730f9e04cc0ce80931d9d33ee8358cfb0dfe1f7a67dc7cf10b61f6c35b8cfb1a424bcc75387d1232e3714770506ba0d61bfc3ef51cba396355a7bfcf7f0f9d42ce3428feea35f46bc3b94fefa35e1dba917d1af0ee943568d7876c9e2f48ec78b4c7b997e31ea925cea72495348635b8d20a5874b0c3e753a7a74e1f7a9d0c6412741329e91d8ca699e733cc86a5115a22a48ba8b5d16b1fdd42968ab90a52165426e8ab909b216545fe8bf8d70a34346846b850a1a2ae4282a14d15728514ffe8ab93fea7ef455c9fb4e298e823b6a75cc7410f314cc699886c2a5df3fc43cd5327a5861f3a8cbd1af232d4e7e8d7939f0e864c9a817c11b205d3c0e08481871bf5)) (q (ReplayFast.packedGroup 6 0x1f7491283351d7e1f4c7d291fb07164bcc7d39067232e46bc7378fcf1e7606342879347220645728bbd3011b261a1c91292d90fba4d948fd8fa70fa64bcc7839177059e35fc91d9028994b4574a089346a4774b643ee87df0dfe48948f2923b0f9244940138211015632947649056a2ef1f7c37f9177208e34828a2d145193135d67f790d51aea50c2770cd8f244a1f348928fa51dc21f4c86a86710cfe498c6f387db27564c3a7abcf57276e415a912d2250d0a4bba912c7df0f32489439f8f1f27ce363c7128d4d201e3c846e487c8a7cf4f9c75887d0a7cf48943cc873d1e3e1d349f38d651b761cf48fd9213245a1f247c793ee9d631e6439f87411e3e47ec7f18dc90f923ac49908d6f0f9a41549774d6fa1f6407a6e4d2250f321cf43a08f1f264e1e6c6e48d6f1f9548967f786ff0fbd3c7e78f873f0f313c7e8fd87d30f321d0478f87cd244a41549774f1f8f321d048fd922525de41543cc8f1f260e44943e48d891c5147ee3f291fb0f9a372c7f8901727721e6475c877d0fa63b3c95486851e3e378c8928e50a02f1f946e587df0dfe405c3cb8fcb0f4a48ba80bd0171f4a47ec3e687df0dfe40946af8d6320ce1f448298dcb1fe247ec83e50679aca358c6af9066a04b372c3f290250f5a3f2a812d1fb0f9a1f9481286b7224a1abc97692d90fba19fc3ed93650d0e1f7c82991e51b9645746be91431b7e361470787c91b3a373c6538211004e042476480ab21ee36d46528c5f230d450e3f287450e2e450a80bc7e51b961df43e950538fca47ec82987cc9d9f3d5c76790171b963fc43cb92a8a02f372c7f891fb0fca479433a84950cfa123c24b87991dc214e43bc873d1cfe405c8a0924b0fa1372e6e587d31f7247ec3f290c30e7a1e8a7dcd1fb0f9a414c3f24f578dfe1f7a767d1fb0f9a1f9476787d11eae06147dc93cd2689372e6e587a30fca1f7c37f8ecf0fa247ec3a0919b203e1f226e5c7a30eca372c3e48741276647ec3e68fff23f61f9429f873d1a2233726e5d1fb0f9a1d047ff87cd2476383a8fdd1fb0fbe372c6de90511fe23cdc6e251fb8fca1f7c8fd87d11f0e372c37f87491fde1d0499387c9239617bc90686971f2e1c7c90a8d3d22e61e6a69ecd3d1ed644549528f210c9248a288ac6b720bd48366e587df0dfe47ec3e887e50e923fbc3388f870e824c9c3e48d092602472c2f8920d1f2e1c7c88a86b720bd44563e891151e4243b467e8d05269a375a906c6790ce21f443a486a30d5e1ac490691151e424d347e09038a39719e433887e50fa21d248e593811d3147ee6de8dcb20a247ec8708dbd190e1f7a8fdcdcb20a236f43ef91fb1fe2371479bc797190d47ee6de87df23f61cfc64351fb9b7a1f7c8fd8f3715461f4c87d8a130fca372c8288933255a45fc95b90c71c464f549ec8e191eb2281c8608a7521364ca45318a6f214e50a484f8741264e3a9c3ef8faf24162f1470d906f260236047408fdb2116452c3888f1314fa4fcc6f591831dc628047f993f727da43149658a6b217a42ec8ab90b921624fa46d2929f16962d3c7208c011b5e45ac8f98db11e46363c5958e3d1c7e277c742506fa6521d0499387c920de3cdc3e98d3b19c23cdc3e993290fca1d0499387c91a763a9c3ef86ff1b1e42147928e3d258a3f2c760921524b14ca63ef8c871b79455e8bf90c71eb228048ab93ed218a29ac85e90bb21724ca2846c35100ea394279bcdbd0fbe47ec79b50838cfe4c04841908d21594e063588f20a3f71cf46434f37830a1f947538dbd0fbe1bfc3cd8fa5242e37ec3e48f3723f64e049808d811d023f6c6cc87470e3e32647f48dd900ea43947128d8f210a4e9492c91f119de3b0477a9132a7033cdc8fd87e5030a1e6c6fd87c90fbe36f47d2906f1a761bfc90b938124963c8489990851d8249647e54f37830a1e6c6de83ad1e6d37ee03781151bf542b66c990bf27fe42b49f48a63231542b696590ad163e374494a4dbd9b96414497787df0dfe1f946de8f8f24a21f443a48f871fde1d043cb92c30f92490428d905f0d5e3e4c39e8f12a4a336f49288f071b0e4de43e98d3924be432c7e58dcb1b1e495c79290850f921f6c7538d092432477c869873d0f45477e3ee87df0fca477c7c786ff24b2392c8995257a0a201bc08a8dfb035e495c86587daa4bf49446c387d326f234e48078f070e7e434c3d15251a4a21f946e58ea724be4f4c36286710cf2409c8d487d2a04f372c338867924a21f7c92a87db1eae3c84813924aa7a736f492887e51b961f7c753925f21da3e3c82f934d1d821bfc352869d0d5e3f2c3d991df27a63e64866922f193249641f193271ad14c367ab8185261a3cd41679292a4a3372c3ef92550fb63a7492887dc9b7b36f481b87d09b7b1f946e5910f24a636f43ef86ff0e923e1c3a0879725864e5c74c8fdd0f9140de6e59051221e494c6de87df1d4e40dc3e98d391f463b143ee93a9197e1a1c92387c89d8b3e8c8879253206e1f4c69c8e9d1d4e342481b87d3221e36f48698ce10f454f4e9808d81245e1d0c92c4fa39b9636f43ef92550fb5491e0379247004e06bc0555051a3ca1a149dc87990e8241526e5d3b720bd4bbe9778dc4997f32fc68490eca72f042c9d98edb272e1f2282acf1f20aa372c24c92c320a136268f287df0f321cf48fd810f0dfe36229ead3d51f46) (ReplayFast.packedGroup 5 0x3c1c37f8c01178a24cc9f78d6523c245d48d78fef0e82298c3cb86710cfe19e49938a730fb650243e48ea9234249044e885230a42417c4f386410d5e281c3ee8b5717723bbc9b28a6f282e3b8c77990c721424fb453590bf22e24ffc9f492cb253e2c7c5a790ab1f5640c47898d7913f23f645a0917f1b5e45ac6d8912d24e242d28bac7d127de4b643e687df0dfe39bc8ba86450c821f6c3ee8e9d2482164c2c78f3b1f9545fe96c8a130fa23f0c71593d9244a4794499917f13a2279c5038eef14ea386453d8ea9214a1f3477993ed14e23b8c850909f0fbe3d5c32287db0c821f749b286490c7a2f148fd86870cf21abca04940b218e501c8ee90af218a29b498a90829e7735943ef91fb244a3e9c8188f3b1aee0e2c89e51dda44a47943ef86450fb619043ee936525da4b643e6806f1bf6009c10891dd01563b1c1678c6124f14fbe3ef92d90f9a1bfc9f78e7f0f92345c0378e2921aa19fc3ed8e9d24321f7296cd2d90fba1f7c86587db1e0a43ec80f87c9042248948f2802700de4d9437f905725da47ec7d38ee10fa24f7c78192331ffe45a476d811b19861a1c0558db5059e435a661c7df1e0a43ec80f87c90dfe3d5c912806f2466330c6c78edb02363eac8fd8dbb1dc21f4478192311fc64b643ee90cb0fb64d947d386c5267e1eec8749160a4673d5c91287df1986363c78290fb203e1f2403790cb0fb6009c96c87dd042248cc37f90570e820ed41d987a30b7e404a770c7df21961f6c37f90571e0a48947708e45076a0ecc93193929dc33c1487d87df0dfe3d5c66192d90fba3b846c7901f0f9201bc86587db004e0844919854b279e485c82b8fff1a463e2c8438d75240a1cf42f386af235e16646c64f059eae4b643ee87df0dfe48948f291fb1f4e1f4c979838b1e0a3e9478390cb0fb64d949808d9b1d4e1f449408fe50d0e485c8338fff1a4614dc77b8523224a3a3c914930f015648ec62e50678fbe1bfc7d592250fa63e9486587db26023a9c3e8906723f60e2c9798fa70e820d3c8cb91af1cde38047e78f3b25ee0cf40c6850f19494c068fd87d325e64b643ee87df0dfe48949b293011fca42dc8a28f7ea16f47ec91287d3216e4b643ee8fe50fa206149a3815d25e60e2c79993910fbe1bfc7d39119059e32cc7d5915d270a4fe48818cbb1cde408a7f2c7df0dfe47ec9128fa725e63c1c1c58fef1c8a3f947bf90e91c494c0691292d90fba4d943e98fa50fbe1bfc9808d9322ee3afc19a8fab270a40a43a08fff1a46508492153858fbe1bfc7d591fb244a1f4c1c592f31f4e1f4488c8185270a4e44799915d196650441b193f8a0531f7c37f8fab25b2))) (q (q (ReplayFast.packedGroup 4 0x4a240c39160a4ab3f0c64987d320be47ec9128fa71eae3c1c84692190fba1f7c92a87db25b21f3475f912d0d8a45146cc8c8b07120b3c75d90131e1a35349254d999f8647ec9128fa71e0e324c3e99365211a44b48a28d991afd45163ef86ff244a45149434d99a44a47ec7d38f071f863a9c64987d3211a366468491a8a5db4bb43ee87df1eae49543ed92252222400c96c87cd23f63e9c1a781171f2a083c94392dd013a027c76490ed1b9e31f48a391491afe316463f8fb0a11b1f7c7ab91fb244a3e9c78392550fb64b643e68e9d24321f729b2c7df1eae49543ed922526ca48643ee4c939f8648940c28c93211a4b643e69225030a37ec3e491fb07163e9c7838f21236e3ccc05d8ec3251146de8fd92251f4e3d5c78392d90f9a06146fd87c91e4246dc1c5910f23721f7c75f910b22221bfc9318c7727521afc91781d70fba39bc0ac930ca36f4b643e69225030a37ec3e491fb07163e9c8878f070e8246dc7ba8f2102ae4ae2649d2d90f9a48947e181851bf61f248fd838b0fbe3e9c78386ff24fe49042ce8c931fdd3f0e7e192d923f648947d387df1e0e1f3437f921921961f743ed8e9d0a263bec39e911d07e60fc4876527f8fbe1bfc338927e9f874b6450989df0fa23f0c71593d914f63d5c3e692250fbe47ec7d391e51d7e) (ReplayFast.packedGroup 3 0x1f6c91c87dd1d3a44b486a86b720bd48e63ef86ff247143563ef86ff21aa1cfc8fd8c931fc61f443ef86ff1fde1d3c97987d3201e4b643e692251c8a4c9c3e48fa721aa494c3cb8f211da23d246ec923e9927324c3e98fc31d4e47ec9128fa70fbe3d5c78386ff2502423475f927f248234242ce859b0b2a43b47f7905f1d824d3493186af1b8d3afe8fd92251f4e3c1c64987d325b21f343ef8ebf0dfe423490c87dd1f56322c6478389225a391475d4fab8fbe1bfc91291fb1f4e3eac8858f0725b21f3475f910f23723f0c9b2921920be4bb492a908d23f648947d38f571e0e1f7c33c8cf30d8a451487390e90f76)) (q (ReplayFast.packedGroup 2 0x47ec9128fa719263e3c9ef87d124fe3e943e9936f0672377c6f087c91b9e4b829d4d2d90f9a47ec9128fa719263e3c7d287d326de042c7ab87df0dfe4ea432093a10cf2498c361927b272e1d041a891af27064264737924d220a1f247d0806f074231ec890915499274b643e691fb19264bcc3e990d50cfe) (ReplayFast.packedGroup 1 0x3e791fb244a3e9c7ab87df0dfe4b643e68c9326de3e3c3ee864126624ea27c7d2d90f9a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x12200100210000000111102000000000000010000000000001100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12200100210000000111102000000000000010000000000001100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x12200100210000000111102000000000000010000000000001100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 60, 112, 169, 176, 180, 184, 188, 220, 225, 236, 249, 253, 256] 0x12200100210000000111102000000000000010000000000001100000002000000 hsat ?_ (by rfl)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
