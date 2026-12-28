import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xc257d23c)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x11f637270)) (leaf 0x20238468861))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x12b8a6)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x16c6d129c)) (leaf 0x2023e4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xd9dac248)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x13ae6e280)) (leaf 0x1e23bc68871))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x105603404)) (leaf 0x1e2384688c9)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x202384608a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xd0599244)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12ce52278)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xf8dea25a)) (leaf 0x360680c918c31044048)) (.fork (.fork (leaf 0x14224447889) (leaf 0x18c711620)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xe2dbe24e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x104a07) (leaf 0x1478de)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0xee15c29847) (leaf 0x110e1a268)) (leaf 0x1f636c698cb)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11b886))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 5 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 31 6 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(pinD h 18 1 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 53 6 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 39 5 (by decide))⟩,(up h 120 [119, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 24 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 9 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 20 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 46 1 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xc958b240)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x126e46274)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf45e13c0)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x1962ac4788b) (leaf 0x1538f6)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x12689c)) (leaf 0x16e2cc51833)) (.fork (.fork (leaf 0x10a177) (leaf 0x144858)) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x10ae0e264)) (leaf 0x1be35c69897)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xd55a3246)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13365f27c)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xfedf625e)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x16a2744a893) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1298a2)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1fe1fc3783f) (leaf 0x15e6b5294)) (leaf 0x1fe3dc778df))) (.fork (.fork (.fork (leaf 0xf61742d853) (leaf 0x11762726c)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 7 2 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 19 4 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 58 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(pinD h 43 0 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 37 4 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 63 [55, 31, 127] (by decide)),(inc h 49 6 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xc5d84306)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xc217428821) (leaf 0x122e3e272)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xf1ddc256)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x15222442809) (leaf 0x173ee02a0)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xdbdb035e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x141e7c284)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x108e0a264)) (leaf 0x1ba35469895)) (.fork (leaf 0x1b22844c895) (leaf 0x2023e4708d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xd2d9e33a)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12fe5827a)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xfbdf025c)) (leaf 0x1a2334658c5)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x2bd)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xe5dc4386)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x1576a7290)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0xf21642a849) (leaf 0x11462126a)) (leaf 0x1c23746689d)) (.fork (leaf 0x1422744681d) (leaf 0xba56d2d8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 6 2 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 32 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 18 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 41 5 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(start h 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 15 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(inc h 47 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0xccd92242)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x129e4c276)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x12d8aa)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x184f022aa)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe05b924c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x14ce9228a)) (leaf 0x1f23dc748d9))) (.fork (.fork (.fork (leaf 0xba15429845) (leaf 0x10d613266)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1b62744d88b) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xd7da8248)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x13f8ce)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1025fd260)) (leaf 0x1be33c6588f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x19231444885)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xec5d1254)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x1656c3298)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0xfa1842e855) (leaf 0x11b62f26e)) (leaf 0x1c237c688a1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 8 2 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 44 6 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 17 2 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 51 6 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 30 5 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xc3d802fe)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0x10aa13) (leaf 0x139842)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf0dda256)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x16fed829e)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xdadae24a)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13ee764ea)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0xb214424847) (leaf 0x107607262)) (leaf 0x1aa34c49853)) (.fork (leaf 0x13225c4a889) (leaf 0x1a2334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xd1d9c336)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x12de54278)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xfa5ed25c)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x1a626c4a893) (leaf 0x2b5)) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x128820)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x1546a128e)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0xf21642b849) (leaf 0x1358ba)) (leaf 0x1c23746d89d)) (.fork (leaf 0x13a26c4a81d) (leaf 0xb85692d0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 32 0 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 18 4 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 12 2 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 40 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 44] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 35 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 21 2 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 73 [74, 77, 105] (by decide)),(start h 2 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 46 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xcb58f240)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x128e4a276)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xf55e33c4)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1816fb2a8)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xdf5b724c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x149e8c288)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x1a615429813) (leaf 0x10c611266)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x13a26c4988b) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xd65a5246)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1346614c0)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x130830)) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xea5cd252)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x161ebc296)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13783e)) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x17e27c4d88f) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 19 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 59 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 13 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 43 7 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 10 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 37 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 50 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xc7d8830e)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x124e42274)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf35df258)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x152874)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xdcdb2362)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x1438d6)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0xe214426849) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1b22844c889) (leaf 0x119802))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xd45a1246)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x130e5a4b2)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x12f82e)) (leaf 0x1da344668c5)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x16a2cc1a833)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xe75c738c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1fe1fc3d86f) (leaf 0x15aeae55a)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0xf21842c819) (leaf 0x11562326a)) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xbb56f238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 19 2 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(prev h 36 6 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [61, 55, 127] (by decide)),(prev h 48 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xced96242)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13c848)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf7de825a)) (leaf 0x1d234464849)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x188f0a2ac)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x12781e)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x14fe9828c)) (leaf 0x2023e47a8d9))) (.fork (.fork (.fork (leaf 0xee1642b853) (leaf 0x10e615428)) (leaf 0x1f236464859)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xb5d642c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xd8daa248)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x13866927e)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x131832)) (leaf 0x1c2344668c9)) (.fork (leaf 0x16e2644b887) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xeddd4254)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x168eca29a)) (leaf 0x2023fc788c1))) (.fork (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1388c0)) (leaf 0x2023846c8d1)) (.fork (leaf 0x1822844e899) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 45 5 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 38 7 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(inc h 52 6 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xc357f2fc)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x11fe38270)) (leaf 0x20238450861))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xf05d9256)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x15222443885) (leaf 0x14f86e)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x12581a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x13be704de)) (leaf 0x1e23a468871))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x106605262)) (leaf 0x1ae35469853)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1fe3dc5f8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xd159b244)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x12d653278)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf95eb3d4)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x340580a012223044010) (leaf 0x18ff182b0)) (leaf 0x3205c0a813)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xe3dc024e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x153ea028e)) (leaf 0x2023e46c879))) (.fork (.fork (.fork (leaf 0xee15c29817) (leaf 0x111e1c268)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1422744d88d) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 18 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 39 7 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 9 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 20 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 46 6 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 27 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xca58d240)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13b8c6)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf4de23c2)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x17e6f52a6)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xdedb624c)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x148e8a288)) (leaf 0x2023e47b8f5))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x133836)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x17627c4e89b) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xd5da4246)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x133e604be)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xffdf825e)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x16a2744c895) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xe95cb252)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x14b866)) (leaf 0x1fe3bc6f87f))) (.fork (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11862926c)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1be2844f88f) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 19 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 58 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 43 5 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(prev h 37 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xc6d8630a)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x13a844)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xf25dd3b8)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1922a448889) (leaf 0x176ee62a2)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xdc5b1360)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x142e7e284)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0x10960b264)) (leaf 0x1aa34c62895)) (.fork (leaf 0x1b22644a889) (leaf 0x2023fc708df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x123896)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1306594b0)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xfc5f13e0)) (leaf 0x1da334658c5)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x63e)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xe6dc6250)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x157ea8290)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0xf21642a819) (leaf 0x114e2226a)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a2544681d) (leaf 0x11c888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 6 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 18 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 68 [72, 84, 100] (by decide)),(inc h 56 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 41 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 36 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(finish h)⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 47 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0xcdd94242)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x12a64d276)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf75e725a)) (leaf 0x1ce35c63887)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x1568fc)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe0dba24c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14685c)) (leaf 0x1f23dc6c879))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10de14266)) (leaf 0x1f23846c899)) (.fork (leaf 0x1762744d81b) (leaf 0xb4d622c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xd85a9248)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x13766727e)) (leaf 0x1fe3bc758cf))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1035ff260)) (leaf 0x1c2344678cd)) (.fork (leaf 0x16e2644b893) (leaf 0x19a31446885)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xecdd23a2)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x14d86a)) (leaf 0x2023fc7c8c1))) (.fork (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11c63126e)) (leaf 0x2023846f8a1)) (.fork (leaf 0x1c22844f899) (leaf 0xc057923a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [107, 115, 67] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 13 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 38 5 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(prev h 17 3 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xc4581300)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x121e3c272)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf15db256)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x15226444885) (leaf 0x1508f0)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xdb5af35c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x142854)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1328b4)) (leaf 0x1ae34c49853)) (.fork (leaf 0x13225c44819) (leaf 0x1f23a46c8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xd259d338)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x13d84a)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xfadee3da)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x2b9)) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xe55c3250)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x148860)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0xf21642b819) (leaf 0x113e2026a)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ba2844e895) (leaf 0xb956b2d4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 5 6 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 32 4 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 18 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 12 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 21 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(start h 4 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 15 2 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x121812)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12964b276)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xf5de43c6)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x15587a)) (leaf 0x3205404805)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xdfdb824c)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1458da)) (leaf 0x2023e47b8e9))) (.fork (.fork (.fork (leaf 0xba1642a853) (leaf 0x10ce12266)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13a26c4981b) (leaf 0x11a884))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x124898)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x134e624c2)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1015fb260)) (leaf 0x1be3446788f)) (.fork (leaf 0x1aa2744a885) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xeb5cf252)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x18a25444885) (leaf 0x14c868)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11a62d26e)) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x17e27c4b88f) (leaf 0xbe57523a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 19 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 13 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(prev h 37 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 23 2 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 66 [68, 74, 98] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 30 3 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x120810)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x125e44274)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf3de03be)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x17aeee2a4)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xdd5b3364)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x105177) (leaf 0x145e84286)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0xe214424811) (leaf 0x10a60d264)) (leaf 0x1be35c698c7)) (.fork (leaf 0x1b22844c819) (leaf 0xb0559232))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xd4da2246)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x13165b4b4)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xfddf425e)) (leaf 0x1da3446688d)) (.fork (leaf 0x16a2644a893) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xe7dc838e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x14a864)) (leaf 0x1fe3ec7b8df))) (.fork (.fork (.fork (leaf 0x1b216424819) (leaf 0x13683c)) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 19 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 57 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 42 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 56, 8] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 36 7 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 22 2 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x122814)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x12c651278)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xf85e925a)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x1422444788d) (leaf 0x1578fe)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xe1dbc24e)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x150e9a28c)) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0xee17c2b853) (leaf 0x10fe18268)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x17626c4981b) (leaf 0xb6d662ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xd95ab248)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x1408d0)) (leaf 0x1fe3bc6786f))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x104e02262)) (leaf 0x1c234466891)) (.fork (leaf 0x16e25c49817) (leaf 0x1422744c895)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x14e86c)) (leaf 0x2023e4788e1))) (.fork (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x11e635270)) (leaf 0x1c236468861)) (.fork (leaf 0x1c22844e891) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 35 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 20 5 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 72 [71, 70, 80] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 14 2 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 45 7 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 24 2 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xc2d7e23c)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x11f63746c)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0xefdd8256)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x18e29c47887) (leaf 0x16ced229c)) (leaf 0x2023c4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xd9dac356)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x13b66f280)) (leaf 0x1e23b468871))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x105e04262)) (leaf 0x1c234464851)) (.fork (leaf 0x16e25c43817) (leaf 0x17e2ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xd0d9a244)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12ce524a2)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xf8dea3d2)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x158880)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x15369f28e)) (leaf 0x2023e474879))) (.fork (.fork (.fork (leaf 0xae14c23817) (leaf 0x11161b268)) (leaf 0x1f636c6989b)) (.fork (leaf 0x1422744d895) (leaf 0xb7567236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 31 6 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(inc h 18 2 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 67 [71, 83, 99] (by decide)),(inc h 53 7 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 11 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 39 6 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 9 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 35 5 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 20 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(inc h 46 5 (by decide))⟩,(up h 124 [128, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xc9d8c240)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xda19431825) (leaf 0x13b846)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf4de2258)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x15a23445885) (leaf 0x17def42a6)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xde5b524c)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x1448d8)) (leaf 0x1181f7))) (.fork (.fork (.fork (leaf 0x104151) (leaf 0x10ae0e41a)) (leaf 0x1ee35c69897)) (.fork (leaf 0x13e2744d893) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xd55a3344)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x133e6027c)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x13a2644a885) (leaf 0xfa1b42e84d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xe8dca252)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x15eeb6294)) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (.fork (leaf 0xba16c2981b) (leaf 0x117e2826c)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 70 [69, 66, 86] (by decide)),(inc h 58 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 13 2 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 43 1 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩,⟨⟨⟨(bitC h 39 0 1 (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 10 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 37 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 16 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 49 7 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xc6585308)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xc216428821) (leaf 0x12363f272)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf1ddc3b6)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x15226448889) (leaf 0x151872)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xdc5b124a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x14267d284)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x108e0a412)) (leaf 0x1ea354698c5)) (.fork (leaf 0x1422644a819) (leaf 0x1c237c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x123816)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x13065927a)) (leaf 0x1f23a454869))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xfc5f125c)) (leaf 0x1a23346588d)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x2bf)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xe65c5250)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x1576a754c)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0xb215424819) (leaf 0x114621440)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11c808))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 6 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 18 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 56 0 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 25 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 21 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(start h 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(prev h 47 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0xcd593242)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x129e4c496)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf6de625a)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x1857032aa)) (leaf 0x6a0940a805)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xe05b9370)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x14d69328a)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0xba15429815) (leaf 0x10d613424)) (leaf 0x1c236464859)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xb45612c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xd7da834e)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xe21b434831) (leaf 0x136e6627e)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x102dfe260)) (leaf 0x1de37c6788f)) (.fork (leaf 0x1aa2d44a885) (leaf 0x13a25446885)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xecdd2254)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x165ec4298)) (leaf 0x2023fc7c8e1))) (.fork (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x11be3026e)) (leaf 0x1c237c68861)) (.fork (leaf 0x1c22844f89d) (leaf 0xbfd7823a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 34 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 20 2 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 44 7 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(prev h 11 3 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(inc h 38 4 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 51 7 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xc458123c)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x12163b272)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf0dda3b2)) (leaf 0x20230450841)) (.fork (.fork (leaf 0x15224444885) (leaf 0x1706d929e)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xdb5af24a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x13f6774ec)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x132834)) (leaf 0x1b635c69853)) (.fork (leaf 0x1422644b889) (leaf 0x1c2364688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xd259d244)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x12de544a6)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xfadee25c)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x2b7)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1288a0)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1546a1540)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0xb215c24819) (leaf 0x11361f26a)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1422744a88d) (leaf 0xb8d6a2d2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 5 6 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 32 3 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 18 4 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(up h 68 [66, 72, 84] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 40 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 9 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 35 7 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(start h 3 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 46 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xcbd90240)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x128e4a492)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xf5de4258)) (leaf 0x1ca35462885)) (.fork (.fork (leaf 0x19a24446885) (leaf 0x181efc2a8)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xdf5b736c)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x14585a)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10c611420)) (leaf 0x1c23646b899)) (.fork (leaf 0x1762744d893) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xd65a5348)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x134e6227c)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1308b0)) (leaf 0x1a233c6588f)) (.fork (leaf 0x16a2744a885) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xeadce252)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1626bd296)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1378be)) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 7 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 34 4 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨⟨(up h 70 [72, 66, 102] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 13 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 26 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 37 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 50 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xc8589310)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x125643274)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xf3de0258)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x17a6ed2a4)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xdd5b324a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x145683286)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0xe218428849) (leaf 0x109e0c416)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x14226444819) (leaf 0x119882))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xd45a1340)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x13165b27a)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x12f8ae)) (leaf 0x1a23346288d)) (.fork (leaf 0x13a2644a893) (leaf 0xa213424845)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xe7dc8250)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x15b6af55c)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0xf216424819) (leaf 0x115623444)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xbbd70238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(inc h 57 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 42 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 10 3 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(inc h 36 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(prev h 48 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xcf597242)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13c8c8)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf7de83ce)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x15787e)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x12789e)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x15069928c)) (leaf 0x2023e47a879))) (.fork (.fork (.fork (leaf 0xb215c29817) (leaf 0x134838)) (leaf 0x1be36c698cb)) (.fork (leaf 0x17627c4d81b) (leaf 0xb65652c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xd8daa352)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x140850)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x1318b2)) (leaf 0x1e2384688cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xee5d5254)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x1696cb29a)) (leaf 0x2023fc708c1))) (.fork (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11de34270)) (leaf 0x1c2364688a1)) (.fork (leaf 0x1c22844e899) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 8 7 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 20 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 45 6 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(prev h 11 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 52 7 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 31 3 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xc3d8023c)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11fe3846e)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf05d93b0)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x15226444887) (leaf 0x14f8ee)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x12589a)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x13e6754e8)) (leaf 0x1e23a458871))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x106e06262)) (leaf 0x1b635469853)) (.fork (leaf 0x1422644b895) (leaf 0x1fe3ec5f8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xd1d9c244)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x12d6534a4)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12e82c)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x2b3)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xe45c124e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x153ea053e)) (leaf 0x1f23a46c879))) (.fork (.fork (.fork (leaf 0xc21642b819) (leaf 0x13583a)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13a26c4a88d) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 5 5 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 31 7 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 18 3 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 40 5 (by decide))⟩,(up h 120 [116, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(prev h 35 6 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(start h 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 46 6 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xcad8e240)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x128649276)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xf55e3258)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x154878)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xdedb636a)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x14968b288)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1338b6)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1b627c4e89b) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xd5da4346)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x13466127c)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x1005f925e)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1aa2744c895) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xe9dcc252)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x14b8e6)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x118e2a26c)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x13e26c4b88f) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 59 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 13 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 43 6 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 37 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xc758730c)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x13a8c4)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12c828)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x1776e72a2)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xdcdb224a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x143856)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0xe214427849) (leaf 0x10960b414)) (leaf 0x1ea35469895)) (.fork (leaf 0x13225444819) (leaf 0x2023fc7c8f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xd3da0246)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x130e5a27a)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xfcdf225c)) (leaf 0x1da3346588d)) (.fork (leaf 0x1a62cc49883) (leaf 0x15229c14827)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xe75c7250)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x157ea854e)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0xc216424819) (leaf 0x114e22442)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1ba2744681d) (leaf 0xbad6e238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(inc h 56 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 10 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 36 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(prev h 47 7 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xce595242)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12a64d498)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf75e73cc)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x1887092ac)) (leaf 0xb21240c809)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xe0dba372)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1468dc)) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10de14426)) (leaf 0x1f23846c859)) (.fork (leaf 0x1b62744d81b) (leaf 0xb55632c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xd85a9350)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x137e6827e)) (leaf 0x1fe3bc758af))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x103e00260)) (leaf 0x1c2344678c9)) (.fork (leaf 0x16e27c4c897) (leaf 0x1d232454889)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xed5d3254)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x14d8ea)) (leaf 0x2023fc788e1))) (.fork (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x138840)) (leaf 0x1c237468861)) (.fork (leaf 0x1c23045089f) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 34 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 20 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 11 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 38 6 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xc4d82302)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x12263d272)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xf15db3b4)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x1736df2a0)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xdbdb024a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1428d4)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x108609264)) (leaf 0x1b634c49853)) (.fork (leaf 0x1422644a889) (leaf 0x1c2374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xd2d9e244)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x13d8ca)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xfb5ef25c)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x2bb)) (leaf 0x14226410819)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xe5dc4250)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x156ea6290)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0xc21642a819) (leaf 0x113e2043e)) (leaf 0x1c23746a89d)) (.fork (leaf 0x1422744a81d) (leaf 0xb9d6c2d6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 32 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 18 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 25 2 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 9 7 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(start h 5 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 47 5 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x121892)) (leaf 0x1622a453829)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12964b494)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x12d82a)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x1558fa)) (leaf 0x9211404805)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xdfdb836e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x14c69128a)) (leaf 0x2023e47b879))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x10ce12422)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1762744d88b) (leaf 0xb3d60234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xd75a7248)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x13f84e)) (leaf 0x1da3345686d))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x101dfc260)) (leaf 0x1de3446788f)) (.fork (leaf 0x13a25442815) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x12a8a4)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x14c8e8)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11ae2e26e)) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xbed7623a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 34 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 13 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 44 5 (by decide))⟩,(up h 124 [123, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 11 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 30 4 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x120890)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x126645274)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xf45e1258)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x153876)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x12681c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x106a0b) (leaf 0x146685286)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x1a21c428849) (leaf 0x10a60d418)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1b226444819) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xd4da2342)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13e84c)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x13a25449885) (leaf 0xe21a428849)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x129822)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x14a8e4)) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (.fork (leaf 0xbe1742d853) (leaf 0x116e2626c)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xbc571238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 58 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 42 7 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 56, 104] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 10 4 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x122894)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x12c6514a0)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xf85e93d0)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x1a22444788d) (leaf 0x18c7112ae)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xe25bd24e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x10317b) (leaf 0x14785e)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0xbe15c29817) (leaf 0x110619268)) (leaf 0x1be36c6989b)) (.fork (leaf 0x17626c4581b) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xd95ab354)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x13a66d280)) (leaf 0x1fe3bc5786f))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x105603262)) (leaf 0x1c234466851)) (.fork (leaf 0x16e27c4b817) (leaf 0x1c23745089d)))) (.fork (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x12b826)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x18e23c43883) (leaf 0x14e8ec)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x11ee36270)) (leaf 0x1c236450861)) (.fork (leaf 0x1c23045089d) (leaf 0xc1d7c23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 35 4 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 20 5 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 72 [71, 70, 104] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(pinD h 46 0 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(prev h 11 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 39 4 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x219c429884700ea20f2663ccc3198232cc65b8b5f197632c446d8ccd11ba231466588b1112e331c40188151992209441a8848999b232c464874f10d9332e46588c9113e1d4c4504cc9996632dc5af8cb11196232444b8899110a221c43c8863198e200c40a8825106a211441e883f01460f0c3834cc7910e221446588c90ff61ff405283c50e0d33066618cc1118d330e45c8c8b117533066608cbb197e22d445b889f1142330c423886716b6225c662c8850ea2221a5adcb5b10f9330e450889f107a1d2c41f4cbf997632fc4264cbb997632c441b4cbb99762d7c4134cbb996e32ec40b4cc19966330265bccb3196e2012659ccb3190e1fc2659ccb3197a32bc3ed87dd0fa61f543e287b10f561cc43d64cc1998232dc65d8cbf19622d7c44e8b5b10fa226c4438885100a205c4138837109a219c4238849107a20fc41a8825102a200c3fd87fd01520f1c3834b5b997e32cc6438cb719762d7c6588cb516b632e442587db10ca1fc443f880510c2205c4238827106d32fe65f8cb1107132fe65f8b5f105132fe65d8cbf103132ee65b8cbb101132de65b8c870fe532de6598cb70fc132ce65e8cb30f8d32f63df8c850f8132e665c886c998333046588b5f197e32ec6438cb71102220c4368cb510ca2d6c42588391052206440487f30fbe32e63e987390fa92d6e436883d0e9220fa65ac86d10a61d3442a4cc1998232ec65f8cb116be321c659886910d6214c42a8cb50fe6202440c88291072212c426883d106e209c40b88050fe22d6c3e387db00ee1f4a5adc7bf16b61f0265accb719661f7c3f087d50f8e2f3c3e04cc1998232c45af8cbf1976321c65b8cb3195e213c428883d107220a440c880710121fec3f987df0fc21f4c3e480130f561ec265dcc8719761fd2643c7e9190e1faa660ccb1198220ea658c82d192220ba660cb5f198220aa5afc81d1912207a660ccbf1982206a65fccbf1976202c40687fb0fea1fa45af87ea9983330465f880e9983330465887f89983330465a87e69983330465c87d09983330465e87bc99832d4c5a887a8997f32c465d87f6996332d465887e4996b32e465a87ce997332f465c87ba997b2d445a787a6997732c465b87e2996332d465887cc996b32e465a87b899732d3c5a687a4996f32c465987ca996332d465887b6996b2d345a587a2996732c465787b499632d2c5a487a0995f2d245a3879e995732ac58b4cad962a32ae38c8b12994332845094ca999422842653cca1141d32966508a0c9947282c650c7131411327e004876f00153276004876d0015326e004876b001532660028769000d325e0028767000d32560028765000d324e0048755001532460028747000d323e00087430005323600087410005322e000873f00053226000873d0005321e000873b0005321600087350005320e38d87150e51320638c87130e4d31fe38a871b0e4931f638987190e4531ee332800a98f3198c0054c778cc2002a63ac65f001531ce32e800a98e3196c0054c6f8cb2002a636c657001531ae32a800a98d318d40054c678c66002a632c6310015318e317800a98c318b40054c5f8c56002a62ec6290015316e313800a98b3188c0054c578c42002a62ac61f0015314e005861d00113146005861b0011313e00586190011313600586170011312e00586150011312600586130011311e2e18006988b17040034c438b7e001a620c5bd000d30fe2dd8006987b168c0034c3b8b42001a61cc59f000d30de2ce8006986b166c0034c338b2e001a618c595000d30be2c98006985b16440034c2b800e163c0024c29800e16340024c27800e162c0024c25800e16240024c23800e161c0024c21800e16140024c1f8ae6000a60ec5710005306e2b78002983315b40014c178ad6000a60ac4750005304e2398002982311c40014c0f88de000a606c4110015302e207800a981310340054c078816002a602c3ef0005300e1f6800298030fac0014bff87d2000a5fec3e700052fee1f2800297f30d5c0034bf786aa001a5fac353000d2fce1a8800697e30d3c0034bef869a001a5f6c34b000d2fae1a4800697d30d1c0034be78686000a5f2c34100052f8e19f800297c30cf40014bdf8642000a5eec31f00052f6e18e800297b30c6c0014bd78606000a5eac30100052f4e17f800297a30bf40014bcf85f6000a5e6c2f900052f2e12880089793093c0044bc7846200225e2c22f00112f0e1168008978308ac0044bbf845200225dec22700112eee111800897730024110800a976f002410f800a976b002410e800a9767002410d800a9763002410c800a975f07a40024bad83ce00125d5c1e500092ea60f18004974f07840024ba583be00125d1c1c500092e860e18004973f07040024b9d837e00125cdc1bd00092e660dd8004972f06e40024b95836e00125c9c1b300092e460d88004971f06bc0024b8d835a00125c5c0050356001a5c4c0050352001a5c3c005034e001a5c2c005034a001a5c1c19500012e0607e800096ff03ec0004b7d81b200225bdc0d700112de606a800896ef034c0044b75817e00025b9c0bd00012dc601f800496df00f40024b6d807600125b5c03900092da601b800496cf00d40004b65800200cc0014b63800200c40014b61800200bc0014b5f805600025aec02900012d6e00c800096b3005c0004b57802a) (q (ReplayFast.packedGroup 6 0x13842624e898e1e05145b881489d0f03ac0748c809cdf399404087451cdd3a16385810702453a0e2a2854b0e413a060ae84e90e1d39fe0ad815f0e2239f6276870c9cf7018c021808a9cf31c440aa816c9cef02746dd8c7c986b182c61a86069ceb1c3408c81389ce703c46404e7187c61c1a6cbc17d1b2d39be02b8c7c9cdb39b415d871c9cdb1b6c15c870e9cd702ec3834e6987fe1c1a733c70d1cc6125c08c870e9ccb020c39680869cc704dc3864b6b8e1a2dac5b481369cc311843844e5f8916124472ec1470e1d396e6648e169cb307f40fa857b0c0d395e186843a9cab1c7437a869509d61bb2729c1f50589394638e815505123522727c5ad0b4e31fa726c70707be1dcc1ee4e4b81621c1a724c051008231f2723cc51189209b471d871c9c8b1c3424584f50989390e0c587169c831c1c1ef877907c538fe3398671190538f630386090b9e177c63f4e3b8cf219ec6414e39874a0ebc3904e37829e05ca6b5c4171ad538d6192832d0e4138ce2c0858304f138c6388870309061432717c40307fe05c2716c6070f2a183a715ccd300aa12ca714c10508f605aa713c2af1c4b0b2c3b182c89c47053c0b84e218e1a057c7034d75820235d270fc70d0e1e122c6b6845509b938760ad814f1b92122c3874e1b86d612a270ccdcd04fd385e384866b0906118270ac0dd01ca3732709c5750bba183a708c71d029e0b2c0b9826f05c935b63868d6d0989383e384866908aa118a706c2ad0599382e2dc8e0983ba1c5a703c1350e1938163798ce49c07107423c84409c031c24322863d086e320c2308c6f08d537fe37986fd0e3a37341404dfd8e2e1474187864f0af214ea6fdc7070ba20ffc1ec4df19be22a6a6f7cdef15d137e66f88a9c9bef37c454f4df59bde2baa6f9c7070b920ecc1ee4df1952e325c54c4def95ca32745734ded8e1a055409a4deb856e0b226f4cdc718fe379e24784b29bcb1c2412b825b1902118c64e8d8988aa36226f1c1550e1a05540a7815b0e1e122c2614d9d9b3a2aba6f0cd9d1561377e6ce8ab29bbb2afc1018ac09bb72c141368b069bb307c40da4dd782361c2a6eac70707b20f746198beb18fd374e15682c69ba3325c63e4dcf993608926e6c26504ba32026e5c4e70a25372626d870e9b8f0d841b88c7e9b8b04ec3864dc3992a06d26e0c70908c211ac6378d889b7f046c3854dbd83221c5a6c8c71d05c636441328c809b770ed4050870e9b73096c1664db78cde36d615782c69b671c441ff87010a1936c6384846108d631bc3368c829b5f1c5c0c7875f032136b60c787169b57074c0e58c7c9b5313842894da7839e071c63e4da58e221bd427585129b471c745ca8b9705cd368623387089b3f1094077870c9b3b2aac64c8aac9b370c342214d99880e14326cbc243044936560aa81749b271c44067816a9b230b8c5e482e69b1f178463f4d8d8b96174c63f4d8b8dd61c726c4c44d1905361e24584b09b0b1b343cb86c89b07122c2584d818de616d43674d7f97260b126bec02306221c126b8c2451ae135ee0cf82789af330ec5f48c7e9aef1c3426284bf091e30ec63f4d75820a11026b9c5d718fd35c60cd827a9adf31fc2478375098535b66a38d6b8846320a6b4c63d0c8a320a6b3c44f08b2320a6b2c7110202033c0b54d638bae17243064d618d3e1a5c38682970e39357e0fe85790c0d3576027811a9ab7091c1248d59862e10ea6abc1f506721c1a6aac2b10db61c726a9c5b70b6a16c404080250e2d3546669804f0959353e174871c9a9b32746404d4b82421c2a6a4c2e70e39351e3868417091a13126a2c711018e14326a1c0c90196350628687109a7f064c38b4d3d8e2204040b94d3b968a2d52647cc8f14f134e66478a769a6f323c53a4d35991e29ca5adcb5b12cd34ce5ad89649a632d6c4b14d2f96b62582696cb5b12bd34ae5ad895c9983330447e4cc7998e23aa694ccc711d1349e66388e69a4b331c4724d23998e238a661ccc31189348666188c29a3f330c4604d1d998622fa68dccc3117932fe65f88b29a3332fc4584cbb9976225268bccbb112532de65b885e9a2b32dc42e4cd599aa210a689ccd5108132c665888329a2332c44184b5f96be208a687cb5f104132ce6598812999f333c4004d0d999e1ffa643cc870fdd342e64387ec997b32f43e24d09997a1f0a657ccaf0f65341e65787b09a0b2d1c3ce4d038e361a82680c719057933fe38c829a99fb1c6414c4c2d985a171c63f4cfb8c0e1824616879318fd33e6092870a99ef144c3884cf5891633c4679c2890e1933c6245849719df04e43864ced89521c2a675c14d027133a632286d099cf105420f8c8299cb1a543654ce382e21c42670c06b009e07340434cdf883610a46414cdd82f2062a66dc067003a023266cc26304d6320266bc70b009e0482647ca6f191e29c25adc959191a256a65fccbb113232fc5ad4cd180da01bc3868c7d070a325463f4cbb996e32ec6684cbf997632fc4334cb799aa32dc4224cbb996e32ec4244cd5907a20fc669c0530e0e0dbc02c870499a3218c43c887b196a217265bccb7196220d265bccb716be209265bccb3196e2052659cccf1966200a667c7fb0ffa3326664870706761c22664c02d0e0a0cdc3844cc1998e33044764cc791be324c4704cc1998232fc65d88db11923334663887d10ca) (ReplayFast.packedGroup 6 0x3ba619c8ee89cfb0ce473e4f37829e3cda77fceff0e153d4e18b8f529b2f326c6cb4e1b9c361c2a730c1051cc140c66d487109b3336643884dd9992a37626c1cd830e15346668c8706a05f388c388502d82961c3a815c1450e1d40a6099870ca04f0b8c38e502589be1c3a811c5110e2132366468476a04311a4384501f88ce1c2280ec4630e11406e2328708a033145438850178a1e1c42645cc8b07e1405626a870ea027135c387501189b21c3a807c18d0e2d4036373871ca0170f7c3835009897e1c32803c4dd0e1d4016263870ca0071314386500189821c327ffc4b10e153ff6257870a9ff70f6c3834cfd9ac233f267fcd6119fd3fe664c85c49fef327c3334ff59926104a7f9cc9106b133460328cd09fe3327431b4fef992e16927f6c53f0e2d3fae172871c9fd30bac38e4fe78a861c5a7f2cc9b0c493f8e17887049fc3047c3854d039ac2340a7efc16d0e213f760b987109fb705ac3884fd982e21c427ebc46b0e113f561ee87069fa70f643834fd187c21c1a7e7c2f70e093f3617a87049f9702d43834fc989561c2a7e3c4a90e153f1605b87069f8732540da4fc181661c1a644cc8906893efe2a087169f7b14f438b4fbb8a761c5a7d4cc751f513ee6086849f0e193ede02a8d5580420202736ce6d1aaa1c3a7dac6470c7e320a7d9cd7d061e39ec3824fb180c601ac63e4faf992a16627d6c71703b633760cc802119b93eae33f867d0e413ea66328f329f4f35ac2204fa5993a08ca7d1c4550cd211b27d0c48b1ccd32f665e87d89e273c4c4b64f9f9e2625ba7cecf1312e13e6e4dd89bc9f3326ec4df4f9793ba277a7cac9dd13c13c4678889ec9f273c444f74f0f9e1e2a42786cf0d15713c2e7858ae09e133c245784f079e0e2be27c8cb1916353c0e7818b229e0b3c145984f8f9e2625ca7c6cf1312e93e2e4dd89c09f1326ec4e14f87937627127c2c9dd13c53e0e4ee89e49f0327744f34f7f9e2227c27becf1113e53dee7878a929ef33c3c54a4f779e1a2aea7bacf0d15793dce7858ae29ee33c245794f6f9e0e2bea7b6cf1312ed3dae78889f49ed33c145994cc7998e23ea7b3cb1916393d967818b249983330448a4f638906121413c4f6188b611446414f5f81b6038c6404b9797462e5c0434f5d83f20abc1644f5b804e110a7acc5b50d9d3d5e74781469eab1c1c0f78097016d3d4e18783190e0a01340404f51891210ea7a7c6950da13d3638584b117da12a273ec70719920cd473e4f4b86260c1c3904f498d2a1c727a3ce1b0e153d166328c829e87055438e4f4180b631f2675cceb0e193cfe14582a89e7b182c79dc3d907ba310c6e34f398c96194c13c4eff81be3bfa79bc14d02a21c7438686950dd53cd621d84430c7a3cce6038c829e631af421d4f2f9ad6110a796c48d09653cae63a8c829e531c74793c2af0e1d3c965f68dc89e472fbc5f98dc89e431c3424e837509853c7e3848331195d3c76062804f010136fe6df8b7b1a953c6e24584b29e330eac1d98c7e9e2f0bcc3824f1582ae13f43864d19974e2ebc05c4cbf89661c2a683c70b096612a4246868d1c7d32be2308708999b1c24226846899870ffc201816a990f026c63e4ccf820e044c3868695199735ac2624cb9997221d2660ccc1198f331c6658cb719aa32c45af8cb3199e321c65e87d90fa6330c46b88c91a2a01e44294ccb999632ec66188d7199a21d2665ccc311b2348446b8ccb115932e665c8cb51a2a21da65cccb9197a1f646438ccf19662d7c6588cd5196a216265eccbd195e34143cd87991a0e1eac39587ac9987330c65f8d17110e221468c889f0ea22282789c70912d612044b44f119e221c3c789871113d605444f44f119e221c744f584f713d13c4e4f58e8113d13c464f58e7f13d13c3e5468c95151d3c367868707156a07f455b4f0d956e175455a4f0b95ba326c56f4f0995de3b3c5764f0795ea327c57b4f059e0a1c3c5978d5516593c165978e6d16593c0e58f8d6116413c0608381209d47193c7514eff821e047277ecdcd1a9d3bee763870e9df3358434a8d489def11ec7484ef3942a147c50b4e299c523bca77ac6950d9d3bce23d87109de3130c3864eef8e1e0ef424a8dc89dcb3b943844eed88c211ec2408eeb82de1c42774c70719920cd47258ee7809a1c12772c47b08c13b7638784e11db93b8e24881190e193b86259870a9dbf2cf459f4edd8916372276dc71d1caa3b1438884fd02dd3b662458e8a9daf05243874ed596e231f2762cec50e392ef613e8bbd04f13b4e47f842512013b4621087209d9f093432887169d9b158c3c485609d971c84210830708853b2617787049d8f053c0a681510e3a1c34762c6951d793b0e6b08ebc9a7f06343978d3e9d83321c6674ebf86f21c8275ec6ed0e393aee18682ee9d7328542948a169d6f288c5128181030e1c7a75ac51d0e093aae75585629d67041c0a54eb18e1e0444048814a9d5f0dd41bd8c7e9d5b1bbc38e4eab8eea159a754c71d0dd21e143774ea78dd21c7273ece4b00ba1c12740ce811cf93a960f582c49d470c3c21d4ea18ca6192c13f4e9f89ce13ac38781070e193a7612d833908c13a6e243848302e53a66262870c9d2f048c3854e959cde01ac0414e938e1601146a54e91862e193c21d4d5b848a356c38b4e8f8122025c63e4e8d8b6a35843674e8b8e1a))) (q (ReplayFast.packedGroup 6 0x38e2745c70d0e1e3d9c2458fa91d1539d6242870899e333c473a870e96e7139c74f870f02ba33ba5abcdcd19b23952675cceb1cc62d5c5b9871ea12b32bc6e086452127315c3644fc382ee3f0a848c5b51cb134fe69f8716a11f1a3c2e685251f5d42366b99064a1171c1c19883631fa540ee0fa81fd0b6a357c72c86070e2e15fc81d50899ae61832843c707064e3f441d483b118fd421661d8cfaa10724c47b0892ea1032da45d18c7ca0ff1c1c2e58c431fa13c1e2bd8f06a0fb25e4771897aa0f72c1c66c8b04a0d3293c52690690a8e1c82794c4e509e23ca283cc90101da23fa6b9c5df1ae539ce6cf8e72a0ef324c71d507597823202839c64f209a3ce281ed021199a40f2838c68d0c8a1b22837c63d0d96319c220506d8652359c80f506b910e02644425069949e153c5265067944a061451150658c1a1e3c3044f178e0a3c5c3ba8fcea0c71a5477850619cfa32ba82ec63b20b9417e31e844118ce1b3282ec6431905416e81c8cf6a0b3303464150578d1a190c28d8fe4a0ab08d411e8c80a0a72c1c71d8b049f6b3ed46ac50519906124c2269006a09f1b2462e86cea09b066c38b504b866a385a824c17d1c85411e0be8dcea08b094c5e48280a0871a4431d86caa08319a422a8da0a07f1a6c366503d88aa320a7b3c70f1cda40e47b34b8f971e31f2689ca33145e3354689503b849609e2689ca451482295c5298f7f1efa2a0c5408d131f1a2b44788503989c213ac794503785560ad4682c71d09ce1c3a659c4ef09c63ca27b3c48b200d32e638690052012122c34a8f289edf011c02f8c7c9e0f182461c8cfa9c6738cc7b8c19f0e2d3c2650c8a26994728645154f979f2e328a7ccc9911f313dde4c88f769e273c4c4bf4df5923624d26f7c91b12753dd647989049a4723cc4854d1b9a36348a687cd0f1eea37bc6fa8f091ee234966928f069e7b30d479e4d259a4a3dbc65c8f66997b32f46594f8f997a3e3a65bccbd196d32c665e8cb09a1f32f46874f75997a3dd26f7ccbd1bdd37d665e8df49e1332f47844f71997a3dc2783ccbd1e0d349665e8d249edf32f47b74f67997a3d9a760ccbd1d813c0e65e8f02997332f465c4d11997a344268accbd1a29342e28186a29a1b08240394b5f853e0a7265dc2c1057d32de65b8cba996332dc4474d11996e344268acd1519613e3e68a8f8e9d833b044454f039e06222a659ccb311153446760889099633c0c4484f8f9966224265cccb319713da67b48b3899572c2c6554f739ee62c0a788cf1116053de67bc8f8e9a273de45644c8f94ba323a7c9ca5d1f25335652d8f929a5728dc5244f9f946a29227c0ca37149532866508a209ed73dac5104f879f0e3e026fccf871bf13e764c489a09f2326244d14b5b928a2d6a660ccc112593486660892a9a2f345c6904cbb99763e42760cec110e132ce65988709e0732cc7814f6d96762cfa684c7ad1a113d963d68f649e173c2c5804f7b9ef63db27c7cf7b15953e367bd8ac49e1f3c3c5614f6d9e1e2b1a659ccb310b132de6598cb69d8332cc7604f6996563da2782cb291e0932ae5888caa995b2c3c6564f7395ae3dca788cad51ee53de65428f78991f29b46474f9394d6323a69cca691a713dfe5338d389a6f299469b4f7d94c634da69aca611a6932865038ca09ed728146504ca9940632a26f8ca011951329e4ff8ca6994b27f46524ca393f6328a7c0c9db1f0137e64ec8f809f07275c7c14df793aa3e0a7c2c9d31f0936764e88f849f2b273c7ca4de1939a3e527cbc9cb1f2d3e1e4dc8f869f1326dc7c44ddf936a3e227c5c9b31f153c364d88f8a9f3326bc7cc4f9b935a3e62687cd0f1f353dde4d48f9a9a1f26ac687898e9eeb264c687cd0f12f937be687898096b7255c5ad4d3392aa34ca696c9531a6534c64a88d309a5f253c6974df59bea34b2789c94b1a59343e6878f129beb2534687cd0f12653c2649b8d0f9a1e24627b8c91d1a1f343c4814f07920e343e68788f09a4b343c47a4d2991aa34a2693c8d31a4d3dbe7b78d249a47233c6924d0f9a1e348a7b7cd0f11a134864578d209f2322b46904d1f9156347a68ec8a91a3d3d9e7b38d1c9a37229468e4d0f9a1e346a7b3c8a71a1f343c4444cb99a1e223265bccb71971345668a8cb89a1f343c4374f0390e6343e68788569d83343c42d4cbd997a3b0269dcb431a7534263cc8d089ecb1e6c6844cab99563d92656ccad1e0532ae6558f66995b32b47c84f739ee63dba785cf0b1e0d3dce7b98f709e173c2c7844f739ee637d2785cf0b1bdd3dce56d8f729e172b647854f799ef23dd27bdcf7b1eed3c3e7878f0c9ef33de46ef4f7b9ef63782787cf0f1b393de67bc8aa89ef73dec5534f0f9e1e2a927bccf791bed3dee7bd8df89e1f3c3c6f84f7995163de27bdca891ef53c3e5438f0e9f033e047b54f839f063df27c2cf851efd3e567ca8f929f2f3e5c7884b5b96b63db2699cd331f1934c66988f8e9a5f34bc7ce4d2d9a5a3e7a789cf13129234aa691c8cd1a45346e4518d1a996732cc66a4d0f9a1e344a659ccb31961343e6878d10996732cc5af4d0f9a1e204468687d71a1534266848d050f5d40d618b831919a60202819cb41168634ea79ecf3d0e0d3bb677687089c2338443884de584a637926f4cde90e153d6e0128f5a9c7b358c71e4d5f83ea357a7d9c3171f65) (q (ReplayFast.packedGroup 6 0x1c24334877b1ad2324c88f8cea9b371c141868d9b18163f3285dcce3071642ea78bccd300ba1c141868d9b18163c5a675c7091b823f5c3878f61029a041c76b902d1fb2101c04a8517207233aa8c9c19b033e181a5aece4b16ba3f1288fc197223d46460fd82c4a24f314478a814d0e1e414422691271a95463e0318e62a31b03dc387518b9e2a0b5c7624e8b99b237345ab8ec51e2a338a86dc4e10a2d44568c4870902020414337866d0cd20b140f781f9222a013c6b4910ca2db02040458b991af72dbc63e5115858a07e40f782cb009e44343278717216a3ec43868d6b1eb602046d58b6f00ca352c85d8cb92072435a77ecefd0e392fc67e78ec917e230bc6b94bbd9bea3c4a688c05d1bad345668a8cb51a213b6e66f8440a127155c2aa8fcca3134624849825b0b6a3b6c7ed517d880e181a76dc2c5080e3962849d18904b6424c7298fdb058a101c2da8edb1abe45f2849c25b2312424c7ed903b858a101c81d50bb8e1a3c54802900909361a5485d5093a31216d4849825b0e12394c16282cb0cd23f6c23d84070c0e38cc6af857f0e2e2ef413e823f17923204649906f19053b6e2038e3299c309f43af827e9c6738cc13c517d848a1c5a62dcd8b18b635cc6c4901117ee401a5facbf517f2372286cc71d17e643628c4c7090cd6096c8c4917d048e09fc38481751e2a013c16282cb03de07e473682d717921c74336866919c21c3476d867b20ee038c6eb8127027e4142670cf15009e0534670911518fa41440858c9d1ebe049a8c4c7090cd61c240ba825b22fa3f6c027918921260b141658e5303de07e4334877b1af6365416b82ab0e1a09fc767824104721b2c640869b1926320a6bdce6d02ea3c5438e8d7b0a1245b46eb81270eb204fc803905121b61a447458ebca2db036c0718fd721b61c345ab916d1c09436e0a68fb121b61c3a8c4c04f1aa532ee65d81a2a30f324c6e651858e1e362480351839c1602028bfc6d10f1a1b3a886c441087635ac6be910d0e193a8608684a51a9545f63848e29009e096c0ba8f1522fa315431e8ea10cd21dec6b4917f0e1a35ac8c086950e3a0b5c16551818e1a351c80184a11a9545fe0a68dc10e1d45f63368e2922fa1c3422086691ad545f612d8e29009e10ec6be808b22e60b128bdc6cb0dc6183278ace7f1e29424e62a9092a2f335ac24d9002a2ef31bc6b54fbba16a022c38b8d7d0b023eea8bac30f1f7545ce0f781f91f6145c685a80870b6e37f28b7c1431f8935ee8628d530e2e38b41258d7aa2db3b3c13f516b9d9e3ce48398e339c66181a7f0c0df02123f828b4c69b0d95459e2bb85e30c21459622e8d8908a6112421f84270e41458e1988caea2c330e46f1515f98821b7436f8d76a2bb182c3c5860ca2b7043c06f8cf8a25344a422051598e3a0a240848efca2af3f4c5f58fd4a2ab1c1c1988e4d1fa6310c8664e4f9fa63f545f58c431c9d454e383833106d63f4a8a8c10f1d2d453e2938fe4a29b2c1c83b8b049f5b1c5c1228faca0ef41dc66c50b99c8a42e28a5ca250eba288a8a4cf191ff542866be830f214202028a3c711228b05547ec5143829a3f626ddccb1110e22141db8dbaa283221c1da8884a153378449c8f9b2152265289fc207040a31f289ec85300da215289dc51b0abd36ee4368f8f1b76214a89cca4f0ec2293289bc5e507e6182a668cd730c1536ee4368f8f196221544428dbb19a144d638580e11bad440619a91009b5b403c3ad8daca26735cc7278610a22f009488b4c6398c63a9a828d0510e1d318e6318d8aa263240466f88fea25f0554386512d8e2204147ed512b9f6e1c5a894c777088533461be8cd0a24f04348035125a1d632bc891c3d71c9544866a68f60a23f42dc140511d98fa446e0888d4aa2330c3c6be8717222f076c040511599c243fc63e511380ca31f2888cb911b5d443e6be843aa1fb16c487e510d9f62022a885cfb1010d442627986952005441e20c842719054416429837d10a937b67d88deca2071c347d88e63052a31f2880c579219143fe0858e92a1fb193c70250fb8d2a1b4287cccdf193e39ca87bcc7f19323ec287ac71102023f7285fd0cd06da42fa879cc9718fd43c664e8f5ea1df00946d58080a1db2afc2f38ac0a1d7332465750e989723ffa873c4411f524082872c06f18f9438e3838cd300aa3f4c1988704a1c318f436550df9b12126c80350dd9c16075c86886caa1b742d46c490430e2d43666b98d8aa1af1c440628ce2a1ab362480850d39ad61a6c80150d18c9e1c5a78acf150e39433e2f78d8a9a0735ac2204d0b8a02342c68150cd86be0db463f50c78e3a0eac8638f18a197431c63f50c98a3a157a863cd730d26362a862c5790b62181a861d08d0b5231fa860c5a90b5e3c6285fc5a9211142f608681071b9139c63838c7f1e320d7c73850bb8e3a42e60a7870ea16f099c12f8c80a16b021c39b808aa16701ac0e58086a16316a43658c390c193ff638587070b5e16a463f8dc71ffa42be5fb900aa15b0edc1d68c7ea1571c14383835f1fa22fd47e750a38746428a854cd2f13052fce8048bf32005429e38e85e30cea3ab2852c3a707621c82851c3a90e414136327904ca1371c2c2468ffe97db2fb484d50a180aa1c1284fcc4318fd3b4620e8ed0a13b30ec778509b97d23bc284ccecf1c663ce284bc41d0842) (ReplayFast.packedGroup 6 0xc5c85050e3809e438a887c025221d4426884870ca2330c3488c5163a2c61c22847c5af211d41068208708a097412c38451c9a3921c42875ce7521d5484615982cea41f3b8c76b520d8a463f92905c70f029e0abc76b5209974a0b1a903c57922653c2651e8a3f1e1228ea6c7c5db1b1d48161b583331fa5480e1fc83651fa548063278717209a067c8ffc3ff0ba2181a7b1c2791ec647fa73ace7523ff041438851fd8e0e0fec7e951fb8e22101c8fcc71109c2408a8fbc64f0d9147d638884071a8147ce38e8e7f1a9147c673a81011a8147be4bc8fb912f52e660408b99011534de6698fc69e4b358415286ce9e1328e48a58f089fdb3fb43c48fbc97d72fac7924c878126321a69ccd391f1a2a047be8d37227229428f6d06f207947ae14482a8a3d303842204d4d81ee35328f3c3350e0947966048c82a0c7418c38651e396da31f2785c1050a123f6a6eecfb11b56020a7b9c1ef1bd53de63838e4b1cd607e47474bab9afa020a6c8cd9117563bf28acc71d0512042c084915918fa2e546c84cd599aa295c7bf8a8314a63df45408f7914a234d453f8f7b1ee62b445698acd1bba3c3a6a6d083238a35325decde11f2a27247bb8f11177932b66568acf1e162c228d6c85300ca2152693cd272359478606280d11fa9437e86f870e974b2e9c5d28e50a3bf35f4040515982121c741449159175636428eec45d08813c464988457125d3e365418f791f1a3c42845c70707f6422a8edc36718fd437e86f8c82a3b3124c65f51d78b5216bc63f51498e0e43348a451d5818a44528e9c04b18f93c465688f10a3a30ffc7ef51cf8e16441c64151cd9c8e41428e5cd730e3947260aa90f4a0fb25e44bd907d092e1c3a8e3c48d1ffd4716498892f1d4f115c07c870ea20f124c7ff4bd98e1e1a7434d8f191b124042660c1011981401638690050f0a40028b2c70f087e339c8b28fd720262f6488387209e57318c7958ea69d0710742108e831ad5470e5868ddb19554706386848b200946fe25b870ca37b0414080843a97bf0ca42368bdf1d9946ee0a68174a3733324657507584ae094c83a51b79aae39f28daccd306ca352a8d9d1350e0946c627084e70e1a0a2438e4b7786721c2267cc70d021233e45bb8ceea35f096c13c50859b1a3f525f4cbe9210a1822738cdf30e0e433473885cf1fa546a67ea9157235134a629c819f1c852d6e01080889a2700847d8808c9d1701540464dbb9cfe05548115181a30236ea6cbcd971d16344a7bdce8b1ef5343e47791811a1d349647791811a4934866908b5a997b460465e4f8fa3023e3a760d1811d813c0e8c08f029a2b460468a4d2391de348a65bccb71a5132c68c08cb09ef33a2c7bc4f739b2e3dca7bac8ef1ee93c466cb8f109e17365c7854f8d9d163e32787ce8b1e1d46b647788f6a35723bc47c4cc7998e244a688cd110e1537f62d88dfca06f094c81b82caa353181c61a860b0b5e427a8d3c1052041469673682c8a34735cc63f86d91b1530f638686951a8d45d638b851d22e9391678a8e45200a372461e8f18a34313dc2738fdea33f15e4307519d88a611243904e339d9e1a14719519b846e32028ccc71d0d2a40328cbc66d1fc92dce67090471b99404638790110f06404a6e7d1010e094656132823904fd2f167578c7f0d3a378a822c17f0a3e1c5a893ca4f0a9a29327e6c235059642ee1558c809a2f1c440628fda9877183c2b18c3b187e31fa823c23f208d331612c81011983091c13c4fb982263ee43874d21998e348448b8cc111fe1d5c4804cb7a30232dc450889f198a345a89cd13914bd3a2e55085b71545365e57f825b15f9331e4778cc6a3031f548c0871706321f4a8c0c7d5004e1f4a660c9111981345e6588d16a25b11ec8964c5b8e1e1c7462d8ebca24733248914f17861a10ea88ac25b1b3607f4162518989ce145a7acc6951eb1366e6cd866b0e11463e085918e9b37096c6cd8ceb9cda0b2a6cdc25b1b3633ac62b870d231204043849115020a19a41658d6b08821a9c6b48f1723023c5481c8fd89b3733ac3869189020a040488a87091d221c5c12d85b50cda19a47298d6b0882110c767863d1ad20c346cd8c930e0a1c7434a86cf1b2e3a2c140819f22fa42ec7164d9b84b6462408287090ef60b2c1578dc10e1d33ae8c4810502021c2488a8ceb1ab63a4438b866f0cda19a43bd82cb1ca616d46cd844108763f3418686ab0e0a01748938fd922fa15fc14090451b2e2f1408480df024d449e78a8155224e3d1475e4d9ba3121c243378e53222a16d4165877b0cd219b4082810119d6356c74887171ad21acc6498f17224e3f648be85590afe366c1409045178a365e0738d969f9b1b542208c671906301c7eb4ceb99d64624384866f1ca644542da877b0cd219b408081051d2241bc38b8c831e2e3f347679195224e373a8cad1890202041488a87090cda19a43bd866f1ca616d47e686a71d9e3c5c64982cb232a3f648be857f050241145e2cdcd19b23a2c640871d1d7a2f045e28b72a32b449c3844fcd8882301c7eb4c0b942a05fc50b4ceba3121c243378e53222a16d43bd86690202041474686c9209e3b3c3278d690e2e3c5c6758c0b1b9f3f648be85591b3605f40738dce981719a4336912699d7462408291150e1219bc33680ff020633aa7abcf570e1d33ae32787171d9e)))) (q (q (ReplayFast.packedGroup 6 0x35f49178442a3c73ec48f19280a47f1c3c62e923f0e3a17f430086cb0d22364c73a85fd0c02033c38491b72129317638e86010c06033c2738c5d0a2d48fe38e923f09ce46963008603019e145c62ece290e1148fe2fe8601019e364c7ec8e751e2a48fc3678c5d1b26191473a80cf0bfa1804715870923da1dec84a523f8be618043538d8b247e46943848d57195d4a6694c871d0bfa381294cc5f30c02033c38e86950c7a19143848e2925321c3c94b91a5247e355c65752998e121c742798d891b16469491f8d57203d4a5e38e86951e6e362c2758fd8a52b180c2fb90e30e1149c63838fd324e23902949d1770a2d4a4673a84831fb54a3e6be843aa26b1c2c02a9134a51b2e4c63e528b94523df45218a52a5130abc16552878e0e01347255143a2861c42704c5b31c1142e60aa90b89e4f3ca48ce8f26a50b120c28b5081810242040414fc583de3f12854c70f138e3c4485452578e0e174492b5283892a31fa934c70f0e1a122c6b69268978b05545e2870c9adb1c346278d6ca4d31c3c6c4926923094a0615b8e5ca4ff37043bd903ca4f3380421b9278a4fb39b41578dc8a4f715ec3034f4f8de23d3a93ccc0d1fad49de379908ca4eb16c438b4f49829a053c7a4870ca4e716d43645183a42a0e646be918296db2db472e4bb98e3a2ee41558efca4e3174c78c526f8cda415a743c70d19de3a1c7398440a4db32bc6378fd6a4d7065c38f5269988e4092933d25303ea480a8f1cbad173a478a7b3cd891ecd489628b90231cea05d2913cfb1244e4892932c6950dea1b3a931c15d1cfe1c3427e871ca4c3007c040525f818a3512633cc67245d461e7678d69230e0a0292ecc49189a1c246ab8db0a4b70dac00f87049fdb3fb438b51eb83b247aa92cc47b19ed373e00f80251b9d495e19c8fd29b9f373c38b4f718b063dc25afc025010933f66e68efd17363faa5bac2df16ea33f40b08b5f02c549567188708a4a717540fe8706a4a33efc3bb8fe6a49f043c093524d9b1a3f4a925c7090672385a924c5790c0d305660a8720a48f355c0fa8fd2979740b45e58e5ca48b28ec8a58a38a4872dc4731519184b24642920c64b1f4d48fe12d8ceaa47b07cc162523ba34a1d8c6755239a42a141c91bcf151fb148d62418708a4673b3c123824508761c5c0ec90a0a2c72ea490c9163171a020275ac3351d6948c62948704a45f3f5c6038db0a0c335f45d5906116d202028e9c06123a548b638491b7195d48ae21d8e7509123f6a830cd7d175602045d18f40a2c748649105177a2ee1c44203921507fe458c16482cb20c2332412d8ee4a0c31c1c02787111cd6391612d81f903de4884772870908f60cd47224eb5804a3ad438b5163a2ee1c4420383ff0e0e1e0490a804f0e221c2423d8cf71a0a458c0fc82c504b641828b1c71119ee40e43868fb122e2022c722d0d10e0948a61578ec49adb1a6c6b6521da43a1c32682c2ad056e34126d3c0810116018c6d34eb59afa007c75a8ec8a43b0e147784c7198e2362a912cc7d1f6201bc8315177a2ee489435286b7243a034434684a524521c347228e2b1f4d39166b681051e2a3baa8bbd21d01a23f648bb80d11c8a31e478590209c8b3c5462792250d1a12943849185029e1bcc38e5177a44a1a9435b921d01a21a34252825b19d645dc6378fd91e2a401c0a786f30e3945de06892290e1a35b46b58f151aea3baa914c0d1228a1bcc38e5225a43a0344347868d094a489412d8ceb058a487c38392290e1a3f6478a9177205e3b1c79b871d18d6175c3708d6b1aed45de78a870d0e1e401c8bb8e44a4530344912825b058a487c3838ceb243a1a3c25291451fb23c540a6870f218e37227e1c1d300b607dc7e152238e1e362478c90250f0e404a705c5b11c161c5c012808297c3362480e4e2b82023f6a912d21d01a21a34912870d228a38ac5f092230d5217bc9148f15029a40343878fdb1aea31948b1522981a23f628b1c10520792f8634680d11c5645143558fd91fb63c540a6870f0e3a35d473091bd17a21c248d38be11f5240345fd85e3233938ae31e8e2aa447034490e92250e1a451438e86cb244a1c3490e80d10d1a1a44715cfd91fb60534082903d0e1d489690e80d1244a3c547ec5225a43a03447ec921d01a212947ed8105244a398483087091c56332419c83351cd61c1c9118704a19f1a548674efb87a2392a912c68d020a469c91284231ad63ea481e8c791df548960808d7508861a9c1c584c8a0c34184384521d880e142406884a5243a32bc6648e2b244a458c38290d101162e641ff8d18a44f01948314d198e0e392c7358d1903f2478a8b1c3350e1138ae0278e2b0e0e458c38252258a1248746578709244a0cd438252258a12101c90e8caf19921c2406882c906721c1c735922383f207bc868922181162e648f150d18042434490c521f83fa366a90ec50b01a244541ff8706a43731ac63a9020a433007c90bcd7d0875409e8138feb21770a4c85d512583fa4492719ce330c0d331e6638928a357331c4934cb7996e46aa90ac0c70e0e10040688710a17f0d7c85f51a3a3461c7267cccf90e15393e2f48e4ea07b40f4384506da0da1c22909cf1b0e1548169028706a407480c3834d37809e34da694cecf1a5135766ae870a9c47388c388504784ae411a7f0cfe10e15456e8ad870aa143) (q (ReplayFast.packedGroup 6 0x101c7f58d4f2576363c5cd8d611e12183c270848b0aea3bc474c83771da14b5693b8e50a59b4b2c06292cc96fb40ac5be8e5ca5a71bec8464e519ca2363c3809064a59b4b347ed52d185ae0b2a967c25714761c5c66d907b20ce32ac51492b1947a4ac2966c709080e4b2c23d92cd1e2a1c0428b52cd82ea4b2a779d2cb03ea032466983651c9633247798e6104b6394a779d2cb1de603247ed4ef399a60d940fa92cb0192392c95e825b1ca54b2e388840725963bcc6a052cb8e021c427cecca5258e28bc6514cd59a864082784c70f1d1e3c22779c47b0e11471e8e38c829a13095c38e8cdb05263bf27b2c7051eca3424006800f0e3d328e6518a431de6349e52c8d26a5374a6c3824d27991e34e2784cf5716fa40aa656cad11959350e3bd8fd6a13f3ed438b52a7a54e3b7a783cca7257d30b669792c89a9b24c46a6892ea5773bf41428c80a047329496352359ee2157a62ec0e718b942a60478e6aa5034a044424d979ad61112945c36519a64a2c6cb80c903ea392c3848cc90cd642a26cbcd970e221bfc3888e81246a33da945c6fd25153abe757860f188305543868c4318813abe63f8eaf0b56183a757c1550e1a31fc7579160a5174a2c66487090cd642a261fcc3f0ac542a68548708a51715ec6cb836506d20d74669928b0e3a39fc811814f02aa1c3c386848b257648541c883871c9639ac77892530c2230e463f83c11883310470e52bb829e1c3c0aa870d091639fc2bd836906ba4aec61685ab06f63c1a95dc1550e1a4aec3058c35213e3872811c711080e408a783cf071de1470621e83892381365e37e8d970e12350c7ec8cd306ca365c0fa87091a86396c72550a988fe118283ed07d21513bce7798f089817302c6934b8f971e33525ded07d1779343e83e8c0b1a1d34966058d249a37302c68d4ca19de63282651cef319453dae7798f6a9e2741f47894d219a4241f47ce4f91a0fa34847c852c9a0fa260a963cef314354b165c78a7e998f331c4a04cb7996e243a960ccc7128547ee83e8984a58741f44c352bf9de62872718cef3143d3a6e5c78a80a4ab2e3c54152b9996e24326a1c0c90e22120c6a1528b8af6334c94592b924a648547254d979b2e4954384866b19923a6c6575255a4aa1c426cbccd306ca365c72580c51c61370e0e88dc29c63485471887089b2f1bf46cb835d06d2494c2bd928b0e3a0abc38792bf0e1a4b0c06291faa57f4afc06292c0a587494c2bd8fd90b6a45f2960d2c10e063f62960d2530af60da41ae928b0e3a451c2da917ca57f494c2bd87110e0616d48be5281910e41ac94052a598824a926e1c17b1b854ae62bd92b919a14af66648ee4a57330b42d5908c9b2f365c92982c89b2f365c1b28cd325724af406481f51cb6392a95ecd970e0615ec2da917ca577182c61a8c4118fd4ae66cb84071c621c2292ac40724a9449673a9124a51735cc66883910c21365e38880c51fb1334637b8cd0a0b7416c3884f41808a3d027c6cb8f146628bc5238a571efe323c7c68d971502491494552b7848e040413f52b5851233ba8fbc5b123ed4ace0838cd6a5632b348768d39971e34e28ecd1d90e154abe84187089a73295469c4eb98e1e044438780911cb946ae3848dc10ef64082665cccb0e1936b66d68716a3df3624299919c9a43331c4a38d20998f32dc663890d23de1c348d59079122d47be65b8cc71da6243283ed07d23de1c2a779cef31d721c5a956c68d1f8d33ee2ef8cfa996f32dc605c8cb242a232275cceb918161c12955c4251f494aa690a83ff1dd54a9e8e18f68a54b30e463f52a39e2a13847754c7398ee31cc75e4f2d9e5a1c2a950c70f09163c646e4529f891a401294ec41d08f2110a94dcd0900223d9294bcabf1b1e2b02940c3c10e1d452e5198a45148e28e48a58a2ca12b193423f8d58a4cf355c9334cdb84a6095c6404b8f94fa3dc453d4b6b96d62e3a94ad26d1f4d30262208c091dc13f963468fe4a47f1c2491f9299019e38a46575299819e332419c83351aae4a1c382523f819e48fc38585790e2e075c30185f704b615747298fd30e0e454c66983651aaa1c1291fd23f03ae15e438b523fa47e4a6494a85fd0c02180c2fb8f7119b6478e2bc871699b7033c66d91e303ea1c248db8e291faa4a2438790951fae133483785171c55478e067825b0e1238a49164cdb8592033c10b820103fe0abc16d870f02ea3f6473a80ff02061c2486d870d19b61c7c5ae8e9d0589376612d8f629b373f642709224a47f1c243008603019e48fc0ba8fdb1e2a366a91fce75019e48fc91651a59ee2330291fc25b03b24a647b88683247e0aa414082d1059548fe12285790e2d4a662f98601019e4a640ec923f234a39d46ec8d8b1ac248cc1544dd9a406469473a80cf2459317606f8c80a407096c6754d9b88f6145a8d2c0cf247e46947ed523f819e3c540ba80cf0e3a3c5491f8e7525324a547ec8d4b09d61c3491681d9252a18042fb80cf04b6366c1628ea503e23ec42ae9203010d48fe74f8fd8a1ab1c3c63190c721a94a6694c870d252a17f430086030bee033c91f914318ba3dc46ec85790e2d3766067870d237639d4080810720de1c240a681d7236e37648f181f503d63ec468990b521161c128f1c709236e1c348f182169bb31c246ec817b1a961c14730911522a5478e08391e3011a) (ReplayFast.packedGroup 6 0x478e0ec91e2a15342a43835107a20e1c2a782d2ad0e153f167e287069adb31246b65259a4b21c42962d1450e2138ae71587109c9f17bc72751999ee20682928d2510e2d2e3e7158710a08f039c82350ffa1fe1c2a847c373211d376e92982c4a4ab0cac6444c45988a475a964c995123e4b227bfc2611901452e522914b147540ce8198440a22734bc8894e9b9ae631c2697c1cb1a5d335e3858e9f19ad3df65298f7d1d36295c7bf92551bb62c345c74c718e3a1a546389198a0d33ee40968ccaa1c31a448704f8da0a6320c7c68caa9be337c47184f75945e28a45188a471482349e51e8d269947101c89c50ef9ee2390a5c4c7091ace0c8c80f513989d6145a781d215080e3f6265ad2bd1be93b067608cb51e0532963849021207a3292762c71d09e63b125c3cb87004a2ef40208ddc991f01447d84f939f26323c89c8a56970f2e1c5c4805121dd4b1e8828c7f10a60e1442a4ca59ec23b5a964c939185934be03780889cab31ac6368e54a57f33247354ca78c7a4772895c5c70b9a31fa704ce090b6244aa891d25322453e368938f8c9a3b331c69692c3133a34846ef8f871ed64ae46588d1d18162424492893d1a6247ec4cc8f0d1b3a329c95f8a331f02247c49c8d2f259226547cd8de1194a4b1c5178f8d148e328c7cb8f771e2637d47ba8d1b197a214c42a837f070641a25c2cb8525893c3e32785b10da94ace959870aa3c738240ed91e30c213dee68d8ca51eea4b1c5e2cdf5145e2f1276fcd5323063cc2854c0c1215140ce7418eaa9a17342c27f518fa31e1c32962c1cd221534d62d59088a38734746054fbd8c7645a27f3cfe70ee23ef25c7cb8f14a2470c69a8f69258a40cc76f8f7b166e43b47874cad9c1216c46d64bc5978a328a849c57921253c3e7878cad1e092f165e28f969af735ec7ab52b18d261b2a5ded0b500c643ba6f7cdef1a5e4b244ca8f9b1f0a2ef465392b09f7f03143884c1d81ee32025edc5792515424e382925303f607bc0fc8d5f251644047d884090a3a022c2b28d7d21262f6c60e8fbf17a61c82945d25303ea18425dcc01b00ce022a67dccfb0c112ece5d98bb8a5a73ba46574bc59e263dda8d5d1ab0e114af668d8f74a4ff1a346c14c87a42a101c7ed50f3878243cc643520fa41e1c3a779c1831f492df6203847b23114b2e9658b7d1de648541c784071fb639d48de87090c8a18f493f52d1993639ca779d2cb1de62df43848d43089a11546b4839723793bce3848b7d25960d741b48ef325a21c7495e81550e1a122c5e285c7029e3c5496985b525163abc2bc85750afa1c5c934866d0d1a19148cb855b203a0b2422992a524fa092c1dc8ed123814af696580c502e946ae6c491aaa5a74b2c9698b7d0e12350c22a844d1ad20e5c8de52d386ba0da477992cb25a64b4438e8bc50b6a31048328701018a3f6a969d25306ba0da477992d325a22df42da8fdd0e0241948be8d8f0aea15f495e8e8d1cda0b0c719903b0d9242c438484a318fe11ec62185d90876404c183919c9d1b3f7438085b51a92358474686cb0d1a0b2c12d8db6a57b3f74380871d0b6a0abc6a48d611d1a1b2c34682cb04b636de384847b0c7a40f25bec3930e1e3bcc1b4835d25964b4438e814f0e122df46db80c506ca334c72592bd1fb12df696992cb06ba0da47798b7d0202494c0f781f9018a1c2473a870f25a21c74157814f0b6a3f643808d430a2e4194837907122fa3d846088c051b1e359c2ba857d1d123b2c6a48c7d052a1c325bec70f25a21c74157814f0b6a05d47ee870120ca363c7f5826505960b2466d80a716f9462637d9188a5a7334c96992cb1b460d94162825b21d603147254da3a59603146d152a585ae09ec2da8f711d5e171c5e252d18b6a49da6d1d2d319a60d947258fdb257a387612d82c4a59b41b476552d3a596031496952b1a57e329451692c7148228a452c92b09a871c2473a8d43234d447e94d911f1ec94aee38e825704a64aea969c35d06d23bcc96985b5072649dc38e52d3a5a64a2c96592cd1cea356c9298ef31c3a1c346d192d105c20a042da8f71254a38b2968cfd9080e1bec27592249b4716d4969928b25964b3473a8d5b24a63bcc1b4835d1b463f649528eaf1ee24b441404da39c3a1c3496992cb259a040473a8d5b0e12494c779836519a6101c0b38da319924af49368fd70cda3c9a6d1cda30e1e1c046cd4da3855e3de41438da3055138762da92cb259a040473a8d5b0e1207e40f78ef306ca0da41ae8cd31c3a02b48a3840702aa0a2415492d50e023bdc91287172072072463e8d19248538769658155228e4b4c96681011cea1c249298ef306ca334c7358cc9257a49b47eb866d1e4f101c16587011e6a48943038313060e15d479352d386ca334c96592cd0e12096c8758e6b1cc20cbc19491a7058609bc1298257020239d40fc92531de60da41ae85b525a6387438e8d7319161c3493b838f07ea46f42218ed10aea1b0c3084c8ba5963bcc92992cd04b6469c3848e6106520cbc1b28cd321d639ac1ae836903f2095c129826f05864b4c70e871d0b6a39d48a1870f199a115493b8d69071e46f270ecfd90b6a04043848e7506d20d748a2902f0e1a1c3c2248e1d254b0e3c1c391bd0d66378a70ecf151d5e15d476583bb06ee38746f192a519154b4e2da840702ce4b4c38e8e510e1a))) (q (q (ReplayFast.packedGroup 6 0xb141658ceb22d604fc5ab8ce2a24743c490b870b0e12335c8f4843b06263a4438b84411ab616d47ac804f1a9636ec90f8b7d195e3f646649123058a07bc0fa81f90c1a181c2ba8339065217947358ed116e21c3463e812b1d1947a638592170b6a43c46dd8cd70e123c5c382921f1eb2013c67286c90d961c346ed8dd723d2352c750843b020e0c1c189870f16fa32bc7ec8ceb1ca6332478a860d0c0e15d419c83290bca1b842a9919d1cd63d2c7fb901519ce0ef43458d7299af3d646dd871119ae405a7acd0f1242e1c2c90a8407080a0fd4388921f1b6e18f43228f590d663c0c91c8c2f029e450c38682cb19d604fc75e8d8b1a96307c02e8c0a985f1c4490f903d0e1d3d668788db70c7a191438490830c9e28ec3258b0d242a485c2038711243e0fec45089f907ea10146dd90ed122e34ec4c68d21164e3d647b68947198e2674617906b228632c438689a523863b4c6ef8d2312123e1c49e891f1ed634c449c8999185a3c344ca8f831f3637c47c28d2b1e0e2cd48c88ceb1ca63da452f8acd1d8a27246f090231f1a105c1cd84429d8b1c3434a84f322f23b148538677259930be6db8645242a485c2038711243e485c38790f10b6a47b2790c335195d3d669448dbb242a485c2038db70c9645143868f591bb61a5438486450c7a3b3c388921f07ea10142da870f09e63c848bc8d890dae46441658e5305b20a047b886110bc61b946b98ff7185e152c8048c8d1d7d36de90b90f11e4d3966382805d2472352c21d8fb90716418a8b5d2532122464c1404dbba4be1c746dd82af05953ede82387049b7736ec90b85b51f6e1c243878d99058a487c322863d1b12494c8d3916a9b771c746dd82af059536ee87892170e123c5c382870b0b6a3edc027871d1b32487c6dd8dd71b7e3a446578d5b01ce373438b912323260a0472c8e7c9b770b1487892170b6a1c743848fb70e1e1b2c6b0870b1bb6366490f8f170e0a013c84881f51abe181c38b8f710aea36ec8a2870d087611047018caf059612ec25c8cc9067239ac6db927c9b771c2c8238fb7009e1c7486d870d1b76375c5d980df19f2320411b82809f6f1c7490b9215080e3edc817870e9f6f0b141658ceb21e23edc3259215242e101c388921f0c7a1c243228ecf0e3a0fd420285b51b1248548a2870d20da435c1cd82d7253a110c1408ecb1d0635ac7b88ff7183e4a2a90fc70b243e0b127dbd0f1242e3c9e1cd843aa28b45143885217a42e03143888d4508f61c2290bd2170c9e1c5c3858f270e22345c8ea8e750e123edc7748cae9f6f1c2c02790b51a962dbc38481ef1b563edc3828335195d31d663c8c751d8d387673a871d1c4646ac3874f279e4e11ec3844f27a42e191431e870b009e3c9c66b87091c3a3ae48ea8d4b20363ee438792b30e1a1a548018ee9245d3ae67938cd719ed387690b870b1e4e335c3278717009e07bc0fc870b1a96387485a51798e1a45e46414f27a42e193c38b870b1e4e1c2475c90e523aa39f465750e5a42e18f432787171e4e191475c871d0e16013c6d98e4b1992370438782af05913ae6740870b009e07bc0fc8da30e1a40e42708eb918fa47cc85a4f278e3a485c322863d0e163c9c67b91d520361c3c15782c89e4f1c7490b864f0e2e191431e870b009e07bc0fc8f2723aa352c85a90e516de1c3c63e82af029e3522793d2170e16193c38b8da30e1a07e40f7871d009e40c438782af0596095c38e8dd71a9642d45bd8b6f19b6373463e8291173a3fa280dc7091b1239f480d4d49972e2e746a450e58e12362481051ad90a621548d690e49b47013c8b990b4a42f485c06287111b4611ec3844da3a4be485e90b8e290e11485e90b870b1b461c248ea8e7d195d485e385804f21e207bc0fc92169b471c446d1847b0e1138767dc92269b471c246d18ee91c3a32ba8f9cb9d174647ca6d1c1f903de1c2c02790f1242d30be3458c2f1d06159a90bcd4b242e45b26dbc3bb077e3d2a809c3d5195d2d6e5ad8716978335245e08feaa077494c0fd85629d1b0724154505b8e120cd49488caea4b3350428b8f15254935763848335195d43c687880c50e2248548e08708a1e338ac38590f11aba0384382870923aa0cd47148caea1e31c2c6ae80e10e0a1c2419a90f104b638a465750f18e1211ec87892590e1a416c1655259a5661c3a878d0f10e22031471550f18e1643c40628d5d01c21c14384833523aa38a465750f18e12470438490f10e3a139c92c50f1a42a1c24714870b1aba1c240708705066a3f5c8788cae9ba707bc6e950f184b61c2c38482cb0cda0aac8788d88a38311ec6a051efa3de14b46c452a7a54e1c7267cc70b1b9a013c67c525586164952952c0c502e93abe6b5844097a713ec27c8f4aa2d318f48b44c0b8e0a2e261868b891da2110a8fdcf71042a181a961cecf0c9e0a048c987169a5b37346968c809eff15e48ba50b7a16e1c7c1348f7e9a5b08dc13d4d338a921582960d2c11a65331e6638d2c9c634b046964cb7996e2492691ccb712454ae695c89229a37346c6914ca9995238c2699cd33258534b669692c29a6334c48fd4d1f9a3e302a8b2d1650e1147b68f68708a44b48947ec4edfa42a3b7a813d0270e393f3611e8fcc96eb2e6c5ba4cfd99fa1c72705c5b51c153c2e90a8f0a9eaf3c6c3854ca38df6328a704c5b51c11) (ReplayFast.packedGroup 6 0x3f0678d848b19cb45dc25a5109866a1c128cdc28f055148a673692289d8324e495e89209b87017c6e14cd599aa1c2269cc4072072145a60ecea7183947a676691e90ac149ae0ce926a9a2b38ec8064d5583b6355294dc70d1f6231f4733918f1ffd3e7e669804f1f8d493e06f924ea0cf35cc7f74d99a2ce1c828f4c17f0e2d3aee75d8704a55715d4305522d9cea48b265acf5308753e667cd8f99134e3c4c7698cb49bcf2fb46f34ef389263b82885ce49221537fe6648cae9a23025c7e54ed99db21c326b7cd6f0e193f9e7f38716a32b1c1473591631c9535ee771870ea3e747cc6bd509ba13635a25cac02501012e76325910ea1930cd48644d3b98f6401a916c25b24594a9e9538d3a9edb3db469d4fe99e2a31c281fc63d207d447e8b18e6aa1e343c488f86f30e394b0649e92c096e3242465b511f8e1643c40278d4b1bae2dec88f8bbb0e12096c38086f30e22031466d8dcd1c523c84657870516e239f4868829105863fa45ce8b951d1545e6356863d0c8a45e270ec1ef22eb0ab41644fe18e020404388511fa1e2447c379871ca23f447c87887010e2203147ed511f8e16447c7f0871122ea39d487882c50596374c0fc82ab1c3a2c9c3618245087611048ca8e570e0a01748238d1101be352c6ff8c811b9a0a1477982a90e1a062495551958e16013c0628d7d22da352a70ecfe10e221c2487892891ca62b3438582cb05560b140fc8dd3166a1bcc37e911f128e040c07f89f922ea39d448b8d3b131a4a9c70e8e911476465476991e91b321c1468880df1902419c86b89c71a421c3c7888cc7133a37e47b58f9f257224f469889991f1237dc6f88a31148a3e4c0ac815505b64a6c4d28abf1a2a3c346ce8f07145a290452c8d39147a28a4811907d123e24248e18d1f1142450476051958e221c340aa90d69c3b1c2c3888e75009e03146a5916d1afa387421d4fe18e0243c28bace750e2e447c38590f10e021e4432782c51ba607e42bc91750e0a01743888d4b018a193c21d8e911afa45b288fc70b21e20b1416582ab223e3f848ca8f5f0e02466a7f0d0f102021c04388511f8dfa43c28cdcb8f015e375a67ecc7d021e33f2869c70d189e434a94dd29b2336447a684c6690cda35aa70ec63d0c8a38728e2c931125e471460e51fb8b6e47ea83acf6320ea09ea6ccc7091cae0c347908c551b3147a6384870b1936411c382830d1e42366622186691ad5484612a92109f7f4a442418fbe9e4f2ebc7938fca9dab392c73581ef03f23b5266bd253058943c68788e750e1211ec68b52178cda19a464150f1a1e2485c2da870b19ae094c3848d9923d2013c6848fe11e021c3434a91091b7e352c66d90551d223ee438b8f3f19ca0cbc1948b71019241942f185e51da23f047654ce599ae096c6574fc189f2400a884cd99018a335c38491090672228487892170b6a096c6848fe10e16013c7808fc10e1a339432290e10c9e192c7678b271cfa3d546519082a213335c12d8cae9f831c34672864523d93f8668492170e1643c42da91e9009e366466b870904a6096c3878fe11b7e352c66d90551d2232bc7dc871719920cbc19c83291e7e2dc406490650bc617947e08ef30e1a3b448844ef39e7e042c1468c7d03a20aa27e0c1ef05922ebc7e04b719cfa07e45b84fe19b32031466b825b0e1e485c87885b51fc219148f64fe199ae1c2c384825b195e39f40fc921721e23a4438b8f210e0a34245be85b5009e094c12b8e050d9611043868d611ce63f846a58fdb19b62dc4139826f1de5342666b8d990e16013c68480c50e3a053c12b825b0e3a0abc3848f21195e1c1466483391dfe33f47bc4b718672332473e8e6b03de3b52684cd99018a335c384825b0e1e32bc19c8cc9242e3c84382871d0e1616d48f4804f1b3239f48db8e6b03de07e416190651a121c3486d8d1704de375c6a58b7b16e2336c63e913f05223fa2684c71d02aa3f8468451e99b32335c12d90f1242e1c2c90a8407080a0fd48f48db722863c5c31e86451e0648e4817906d20d2013c6a550698e1a1a547dc90691d3231c42f18ed0a1072cd451d89f90e16450c4d2898d128e245c8358cb12386348c3868ed31212247c49f8d3113323c343849083127230b44ca8f9b1f0a3c1c4e48de1204628bc520825b20da38c44ce8ddf1f0637c45198a451a423e1c7b58d2b1a7607d40fc8d4b159a29647c98a3b0e2e2c3412c8a5f04ae043c0888cdb259e31f48338f69030628a47b68a3d1b9a0a447be8fa5149e293489384250a8e333c5e984429e2f1c2c78b8e589b6f36dc31e86451a9d3cfe0e48f3e9a9f46ac38751e9a42e0fec20392151b32335c12d870b0e3a47a40a782af1ee63d74775826f1a9e3fac5cd8c7d00923de4793ccc9195d47a690b840719ae43c490a871d228a1c341fd85b523d245a4793864523561c3a8f4c70b04b61c24790870500ba3f6c6df8d4b04e6336c7488caf050a1c5c6648e7d055239ac0f781f903923b52793d21721e23c9a6cccd99242d335e66b80c523d2191432592170e1616d47ac804f1b76487c6ed92c322460b2c6a5813f1fb1448e780870d0d2a1c2c275928919d6352c75e8679199d3c06780870aa43f47a4322863d19ae1c3c90f903ca3d3485c38590f10b6a3d640278f170e0a47a46eb8d4b1b7e3a446ad80e70e2e448c38781070e1a)) (q (ReplayFast.packedGroup 6 0x30fc0628d5124c238ac8fc921f0e1147e606284071f3e445a6a8d0f122be30fc062870d0e3a1a547878717187a35446388d690daa3e7c6a94c3f8e1a1c746d28708a2bf1c743868ef522bd354638690f10bbe175c6b98d6f091e354488b515f8e3a30f438686950da235a421a8c7122be43626d2c71108f63692674c68d19d144ae8958c7f187e182a951d2a3242a1c3438780c523f134ee66483391cd5370e0fc8dc298ef31dc69d523799a6013c77052a3a54648dc384866b2522408291bc70d21e24a8c387848b246e2d5c3848d891dc23d5c34d863920b61bfc76c847b0cd63ea42bd8688a0b7334c384866b1f7e3f6c82d8caf21d646525abd2370e1a4a8c38787090cd611546c4869b0c722d5c9488e2b25263574382529380ba43c427086ff21a24a4c86d8ce30da948de38690f125461c3c24586410d1a48dc37f8d870e1212d47fb804f21b619ac23d83cf1aba32bc3828cc9223e3bea91bd0f10d1a190424587090cd612d47fb8cd31f7e3f6c82d8caf21d61c141ea911f250d4a8e386870f25461c442708e9919ee11ec3844fc18e123354226845522154a8e9518fc1186643c49658cd30e1a1c3c24592371dba3c8467582c51b9207e41e490f31cd633249698709195e3134820866d0c7a3e9a969ce290e113b767158edd08f61c2276ecedd058a1c2412d92d29dbb38ac8788fc1259636ec386870f246e4a8c8c88c3319a6122c0fa81f903de3b7495f8ceb059637241e48e6b202a1c5c5e4868d0e02354c7b38708a02b040480a52bf84b63e5495f8cae9dbb07bc0fc92531c561c3c87890f324423b749018dcf0e114a8e8788fc12596334c38792a31e431c2412d8e291d3a37fc8108f21199a39ac72584550e0a35a48b14bc9a56e330416b8bc917062d9c68052a3a1e23f04669870d0e1e122c9518e750e1248dc1628ceb1ada07e46e49185189a0f24322866d241a33248798e6aa5471c3c38692a321e23f049658cd3091635b47ed8d87058a33ac16581750e0207e40f79115202a1c5c82b91850e11405667090b505ae489c38e4fc19f821c24878870d0e1e122c5c784b5202a096c7ed8e291a86333422a910aa02b43c4386870f091612d46758b8f21e21c34387848b246e38a48038455089a442a672cce51dc13f06878870d0e1e3f04380870d0e1e436c3844ff7a59612d27abd2cb1ead46561ea9194a3f33a648fc4c499892313c8984db7945e36da91bc4e1246d2fd61b08bf49b97372c3884f1b9e361c2a940cc2325012e1638884071a81477e1ca85b719a6477a722c0ab1c8947be22a91ee9e4f2e9c79351c7a38e1c2a5facc2517e9461e32591869edf3dbc38351558bd6455276aced50e0d344668887069deb1bcc77a50dd83b24372779cef30e15372e23d8dcaa42307b490850d39892434a790cf210e11436e23d90da9aa3354487850f3877a43ca8e0d1c10e213bee90a8efa9bff096c6ff514f8cda453a5c5cb8b1709361e6c3870a9e4b16dc7924d459d323512940cc27250136a66d487109d430cd47734d1183de3442746cf1509ce3f72671d2150b6e0e740405281a5023c0c3834b5788fe3e9a965c36525961c1a8b5c683235d3b067868f8b134e26547698ec118593dbe7bc805f1ede3a3c0f78fca9f3301346aa52ab8bc64aaa964cd1b25923e62891c71102aa3f72961c70b06ca3bca5b6cb6f16d9487e23d921f0e02145a90fce8124ae11ec6dd8e991a8136ee08092a49eb3358c6e34b9b8e0e0ce46a7c7070ba246a2926c7070672493272cc25705952f4e348863b0da9333e63f91279886311c6c54ef58d1e16bc77a4de78e1a379c3854fa58e0e38d47e94f7da4a60b12967ce870212415274cc7010e2145262d485af2291432e865871ca2ab177c2f891549fc73b245e68fe297c32f84384515f9dea16bc8af5069892a32fa781c887215a221278bc711019e388a693ca31145229146934db7948629049228a28a27f1c1c2e8857906723cf27f9c1ed059d3c8e19c8c4c97eb1c3c5fa8f231e323fca7f3cb35254d417638091c90e193e767dc8e969ef7271c65891c31a464b0449e8d31133e242448f8939185a266c7c48df71be23e446fc8f6b132a3e2c6ce8f0714663e048a5870d134e44f483e8cbd1ef53e5674e8708989b46ac6268db09f2f3e5c7ca8f9c9d4f15ec8ff51db86b6476a77cc20b1df144e637a9138a31b46347535085a10a1c1a900d2011e71421678c908498ab31846578fd724da31547994cfd8e66352a890c0cf02e93a9e7539120a31b115c8c6514b9466452a95ad2b50e193a263878ed71d1233f26f5c1eb1bd53cfe11d8f3ea33316d48274cbb89ce0ffc28b5261a1e2334c965837324c21c12731c48b0e1a055467a4ec389961344761510b8d1a35a47d351f5a3ea11ec38451f58e0247d46d98cf71a82497c74083f7058a0b2c0f781f922e640e46598709221616dc0ed82a5039a1c5c7318e491daa022c66490d12125442e88582a89f5f14ac7d74ff3892a3fca680cd0119764662885c28f221547be226871723de41747f35103808201448814cf183a61cdc0e58fb119e140a676d902899e339240455019a06213843c090189b971bec6e54e739ce633c2647c081191e020a65ac47b0c9e32d27b3c70f1f7a3d9a8e6c71d1d8619e48e64efb99923bea77fc68f1ae5420e19985d10abd) (ReplayFast.packedGroup 6 0x2e9c9464ea38e1616dc83790711d4644a422084430e2e35f40e98ca5195e3f5c93c8dc104b63d84770870f0596334c15b922122da40b2652c1cb0b6e41bc6524ea38b6e41c48378f331d461c5c0e58737194b32947938f9507fe0cc416292250e0a2e9c81c8dab1cf61c32793ccc90e0e1dec8f68f270e1e39247bc4ca599920b2c12d8e9d066a32943838705009a3b52751c64f1d461c1419c916399921c1c943804d22c634ea799cfd724da3cca6abc70123ee04040b381691cea355c76782731ab6091421d84410e2e35f4187870519763d4c02682c503aa022c8b181ef1f6234ec3868cf5884648ba65dc2450e2e3b3c21d84410e1632ec38e82cb25120aac38790551b3e33d477082a7206932ee38382450e2e0c3c3828d5b1afa0b141658ba707fe32ec912870f206e13ac82a870d1b3e045474a82a319dd355e73a816902ce04048fb87011aae1c7438590db2322350c7a691ff05521afc65a868d0876110438b8fa91d86442488c8ca316fa1c14386870f1b863dcc6894ec39afa013491b80510e0a3b0c186870f1ee642028ffce7502d2059c08091f70e02355c38e90db03b61c5c8ff804d0e0a0cd41878ecaa3ff39d40b48167020247dc3808d570e3a436c8c885b703b2076c38b857923fe350c8948c0f180e07540e6912523c638b45fd840922ce324463e81ef1f8a2ebc1644f4d9cea3f1c8fc8fff1e9a34dc60691090b6e07640ed8717225215e46078cfb07ee10248b39125a24a096c66b516783b2076c38b85790b6e478c8b38d730a3249446348bd7242e2f7c39050db8e161c1c7ca82c524a6436c7e391f91e9a334c1b891090b6e07641ff9088a1b71c1c7ca82c524a6436c154868f0d7e1b0421d844117a249841ff92250c1a422460984f10bc60d847d252618d7e10ec6be84411f2a0b141658ba7253249840f88d7f18a942be38383ff215e422286dc70703b2076c38b83ff227d355e6ab870f0e0247dc080816702d239d486d92a30512350c154844d08aa35440ed909ea1b71c3c38587071f2a436c7e391f91ffe3d3470d8d8719a60dc4382870d1aaa47ac14487170552399c1ff8f7d1e1e07548ae8c3921ed436e3838d5d0e1e376c1ff922522a6436c8d884e70e0a1c3415486bf2412076c0ea90d108762dac38b8fb1062e022a6abc1691cea35741578d570e0e38747ae8e8f2512392495f4d579f2a0b2a6aec1cd050e0aa2930d2671f2a0b12850d0a1087547de080816702d239d48fb9261080e357438390f1009e350c6ab825b1bfe095c95f8caf1c962ea40fc82c30e0248948db85b50d1a41bc8f68e9e9aaf1c046ae8707009e05a473a810124c23df46ab83350e0a1dec16281ef0596350c878840723ee059c69c91b70e1a16d48b98e910d1a4344837871723da02347b08eb11b553a7e7b08ca51d3e3a226aed2611cea3e540b48f7d02020ce46abccaf1aae3b2a930d1f7020205a473a92610e0e3e541ff8f7d21c6442419c8ecb1fa635f425382c50596352c5c68ba722d9498638091f702d239d40279261222a35748758caf0e0a0ce48688b5698ab32bc9368c5518ae4432734c04f1cd147de8fb810102ce05a473a8c11195e3f5c12d8f7d1d96479c38280551afa355c6aa80810e2e16dc0ec9129062a0c246078701222a1c1c1ff92250c0e3f545ff857717ba1c826abc407072e3f4c3809114a3cf446469b8e699cd2438a765c43b18aa110a608c70123ee05a473a91b707fe101c383804f1a763bec19a8ba903f21c148689220a36f04040b381691cea48946a191b71cfa0ce41978329066a30443838705009e38240fc81ef24a641943038d5f180a306438b81db1aaa344c765870ca3ef040438091f70e2e03fc0b381691cea350c8f38ecf0c8a18f47b08d890e1e355c8758caf06720cd43838d110e0a013c69d8eb121a23dbc85480951b563a2c0348ba124d634fa6abce7502d2040438091e70c8a350c31e8d890e1e355c0b3825b24063df416282cb24e642ca8f3c6c918ce38248f350b3974e47dc38b82af0e3a42cc93291392072433a859c70d1b461c1c1ff90e322123c0485981d31e4a4a6a939cd4302ce05a473a84071a7249cc2da9199244a419432286cf1b123ca465986e31872342a6abc1010e02059c0b48e75245a3df472982c505961c1c1078d571a860ffc6fd8fd5244a334c26690392212492c387523d84b248f26dac70f0e3a0abc6da902b17523a22633c44118ce1b42884c0811afa4344884843a9ce739cc38651e58876110c63091e496af2e647bc4d7f9d4a35fc84052919aaa1c5a925c70d020e46d270bd04b1c2e492c3828cc9250d47e638592cb1f8d305660d8c14a4131c741569208a4c31c3c6a8871d09ce031473a90f10d1a350c8d5863d0d2235d46328ebd19d6134491b8f209ba735f407a922a9aa31c3c0628e7502021c246a88d371e42374c93085b70b62020438b8d7d21a2443c884c4430e0a0cd462a52618e1e39d48789261209e41c48d552618e1e03149518709187e39d414492610c9e18f432287171b823e648845261818a34dc5c590f10daa35d48de84bd1afa4a6c0ea8c8e9aa31c240808c3f254603143878e7521e21a3470e8d431f8246ac22a8f350c7a3b6c6be8c8f0b6e41bc14492b5039a07545b5916c987f05540a792a2a2bf1c34878871d0d2a3c3c38b915f03b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c746cb87171c521c3485a910f010216dc0ed8e04a16b37745be904b22b230fc38e8d970e2e42d478a8705202607e40f790f10de61c74386908f187a489c6b4848f1d35365e714870d202607ec382925322020c3c334866d0c9e365a5bed0130e0a0cd46ee870f254645cc8ac8e29187e1c745be8e2b1fb62ed431e8f7f1cae42d27bfc7171efe35642db808696fb1c145be91709bbb1c1438483351bb938ee71d8ce09bbb377438e8c3f1aad37763828cd31bba3b2429285271f9e415c82591591c521c3c78a8c3f1f46404c0f78e49192e013c66992371de62fe46418c7f1ae61bcc36c8c62a0af1c346ee90571c523b947158ecaa0af342482b8669009e334c7968d68a0af38a42224ee99c7e1a226eed01303de3924187871703960c346be804103f243c48ac8ddd17563c5461f870d00de1c7434a908f20c64024379848f1a1235cc7108c711ad5404e80982c51dd237fa710c6950de643c434686451c4233a48a790570e0a3e6438b4ee99dd238a43844ee9858a404c6648ee9018a1c427b2c44b088e35a2774c25b1dc9404e162825b0592404c38887010e1211ec92f8ee9195d404e0629012996f331c7c88cb12386348c49e8d31133e37e47b58cbd1a36247c49c8c2d13363e246fb8df11a5632dc9648ec11eca37846ce8b6320463c1c75b8f749e9f3abc3468f4ea0270b1438482c91cda096c8788d571c52404c78a8c3f0e3a1bcc74e8fcb02861c3c6668caf1cfa3c148108eef1f8e3bfc795501399a6404c7254c878b6e36ac6489276a09705346ab5285a4da426a69dcc6b203d46ee06291ba9f7f3efc3844ea19d4234ea7dfc66b018a3efc7ed9285009a412c3825285a2b23c5461f871d018a3efc7ed86f9250a321c8c88e1724a63d440458ce322e63a9c9514f519afa373c3258f509c2f03147df8e171fb53efe7df8dd30e0a19ac19a8cae9ba709d4162804d0202374c7df9159187e1c7406281fb03de07e42bd90ef0c9619ac37b870f25461a246668fb11c7e425438b81db1a25425684a851b1cca16dc7dd4dd384ea0b2a877d159187e1c740a6870d04ee1bdc384866b020203148788e750af60adc0a190ef24a607e432586891ba619c4920908103b6073438b8e490a3634ec2af50818552388484050ef84ea0b12753d159187e3a9c0fa80c51c2e3f6a753c0c51fb6456438e8ea721de396c12d87091f7e32bc82587051f32458c32487169cb71c748ac80c51fb643bc753814d0e1a3c5437b857b1efa0b2c71681430a121c243358e5b0e0a0cd48648eab08da157c38b8c7b0a4e4904914911719a639a46834e5b809a396c73550ef829a1c3465187089c4316d47104e5f829e0abc72f51e98ac647a48774db79b6e414c7c68cab18be28946934e218d2a1bcc34686450da932262be832f080a11f4644529f8e1a105c94f4e879cea040489450f9928e34c27f9c2b704b23fca6a8c71d0bc6318a742c70b1d0a1ccc7804e19a24e432a6c8c711029e3f72679c2af059544767a0911c9f433e842458cf29f9312547e44f238af217447164c57995e315c6e04c3b9cea11ec7ef4ca388f6328a5d8cf73056e1c1c74e82caa3674b2c878870719a60d8c8d94ded9bda1c328acc0c51aad3a9e3818ea6976f2edc8ac4bb59cea31325dbc71d050a2edc5da905505522ec43878265193a30ec61f80c51aad30ee2db825904b61c243838b771d3a2f8480e8e7508f63c2c13d8fdb22463f747b882131cfe353c36186af0d76495c2e8920d17da3f5461d84cf1de12ec638e8bb71762053c1578efca4ff49fc38551598e3a2edc5da9055050a0aa45d8871d176e45641428f231dfa364473682af0e161c243878f2317622edc5da90551c32099495b8e75050a32746a890f91af63a1c32291aaa1f31c343858285176232747ff86bf0d1a11048c290f903aa3ec47104d518e161c243878e751b06122c7ab86bf0d761a3465f8d51088236247998707078e4042791c70b0e12327473f814f02aa1c3c3868d83091633ac3469184a2b31c745d88bb7176a415470c8e750e120a1464e82a925120b143879253171a45649518f230e0d456638e8285176e2ed482a82a91762099495b82811c3247dc73a8155258a456490a91fb0d861104743842500f604f265bccc71962470c65e8d1b196e24f4698899f1a4a248449c8c2d13363e246fb8df11f2237e47b58df51e26265c7c58d9d1e0e28cc7c0914b25923e5c6928df51e263ddc6878ed3134d355e6ab8174a41f3dc490a8ddb058a08443035225987e3f62751c3170875448689080cf1aaf47dc7ec5247a4a6491a8fbd1f70e1135ee24b8d7aa3ef059c0b48e75020247dc3808d570e163a8c8fc92cb080e1a347709225241e0b141658ddb24ce32cc79485b520de45f43068c191e963f5c93690589e972f8c1948f4b0e42110c5ea83a0a41f096c12b8caf2042463477484cb241d3a8e751910919a63b84782928d17260b2c74e83351dce1c1a5c9cea32212334c7708f05251a4a6477482c5174e2e4a774c2c31dd12e4e385910919a63b84782928d1f8e1a3c1628ddb17262da479891e50ef6334c81091ed08b61c3c9448ee30e3a40b405590ae96d3334c7e3870b17562da47d88c7d0e1a01bc81c8f1b1e5a32e4387910b08624a249148e5521cd4a366578ecb24f24a5412d8bab0e1a0b141658b6900d6) (q (ReplayFast.packedGroup 6 0x456478a92650d1a1a3c1658ceb058a07bc37990d91b1604047ed8cf723762e1c2f78f670e2d49960628b7d1efe1c740808fdb24ca34dc6a94ca384b62df47bf871d1bb6394c2da86f3194638147158101242a38ca849c01f21252d765ae8e4b16ce1c7a67bcb7d1efe1c7408080c51fb61bec23d925896fb3dfc38e86f316fa1c4467b847b0e1133de67b898b16fa3dfc38e87091abe47046d28b8520261c5c90a8da30e1933de48b8b7d0e2236cc4508cf70e1e41ac65891c31a4627246478acd19e23dfc38e90ed13ee3db459a8d21189624bc960893d133a37e47b5926f1abe28ec3848947244a47046d28b851a62404c74092150e1a269c66a886d133207ec0f781f922e644f46ef8cbd1e1a297c6fb92c91b3a37c46f08f071a56408c91780ab01223a3c6d58b8b01122c9c6be8b9d221e3da42218b0d0c8a301c6db522fa02607bc87887090e1e3a84816922f1af6045c7ad92371dcd49be38b8d5f96fa1c4432785b11abe10241fb8c8f19e243c47bf871d0e124894937843b202613bc66a830924a6359c6cc4c4b99e243c462587170e1249bc7b08cd498972df46788c4a9abf357c80952558afa4952625ccf70e1e43c438491c1170a404c90a8cd503de11447b08db10d1a19147508d37221e0244773cdab010133de3888f7f0e3a139c67b4cf196fa33c48e08708991f07d48094cf1a0262df43888407242a3dfc38e863d19e21414275843b0e1a35f46474cf1a44a1c22647c1ef22e6323c0458cf11dcd3886384919d19a942467688d0920d94a963228f651ace1c828f4c5b70b6a0202766cecd23d12df680981fb24a603147bf871d21e237743848b7d254a1c349518695212244b48ac9263187a38846258c4f0cd231c4639906d0bca178c68b8ed1088644a4804838d2521345e2be832f0ac538867bf871d1ad211047d38d091c41424638490911cea11ec68b5091818a42443848b7d254a1c348098f7f0e3a43c487e8717004228ec59a8f6d164e3da434a8ce91dea37745868d81253e46b436785b7010146b64a389170e1a3b4c95c8e31254641ac65881ef03f246b44368cbd1a3e242448f893f21f2267c7c889a51bbe3e1c62792af127230b44cd8f0d1f06328462990f11efe1c740fa90ed03f6297c5668f1d131626547cd8e9b1f0a27e46548f071a563e348118de11f82272274dc71d0e1a1a542758de71d353c760f781f51efe1c748788f1d22ee321a94fd2a50e1a404c0f781f91b0203143848b7d03ea3dfc38e90f121fa1c5c010869519d23bd46ee92531f4e3cbc31e8d69253e351c5e791131a5e300c78a84eb09f22d6c0448c7d1dd6321c6488be51ae618442ba87211ace350a6c0d2a50e1a3dfc38e90f10d2a3bd43848ca31b0235bc78a90d69adf3dfc38e870d0d2a43c461e910b18e2177c2eb8d6ea54b03143848b7d1bba43c48098f7f0e3a412c8b98e290e1e2d6c66a92a5089a11540458fb50e2e322483890e1190542468789013018a3dfc38e8fbf0af6192c384847f087619ac8488d7d0d1237743388f4f0e1a45cc04550918c96404c0629091073648aa773cdfd1dcd2e565ca87169eff3dfc15791f1187e3c8495180c525893b6e6b48edaa3e31c247bf82af0e1e47c438890f11f4640c474c847b1a8a47d482f907123553e8e8f88f7f21e23a648188711055e1c3c3468fa30e1211ec5c491f58e2248947408e9908f62e1487890131efe0abc951917305861c3c8fa82a71f4248dc0434fa39d3248548e08708a0631c248f890130b621c5c2da85b71efe0abc951871122e63a64387847b244a40c46a28e8116b6368c38283351f463e7c044910f1afa1af432291e51ffd3e7e8f890131efe0abc951917321e20ab46698f9f1c9248dc95686bd052a35ec81451f19efe0abc95182ad23921c2423d91f11d3235145c28d95170e49d28f8cc3f1b7536567bf82af25464724384847b0e1e0ab4380925f1b2a47dc8f88b8508120fdc5c390130e2e11ec87891730af2489c9378705066a47bc7eb4d959efe0abc38792a3239243c4384847b0e02497c15692591b2a101c5c3840907ee1c5c6d491730af2489c9378cd523de1c126d4cf7f055e4a8c8e487090e1e43c423d870124be36549128e811b520ab48be91031af648da8bec47b1b66497c7258dff058939fe12391f4a44b3a649124f7f9efe30fc38887011efe30fc73f8709244b1c4423d8cf69eff3dfc38880c51efe48943884b89a0de46aa952d0d116f93dfe7bf91f725493dfe3848f7f17121c14026917d211d3dfe74c8f7f0e1e2e24382804d0e1211ec6d98d4519ee3d5480981f922e647cc6d2870c9eff3dfc3848f2108f64064386917320253dfe7908b891efd3c868fb92a49eff3dfc382517d88f643427bfd01303ea494c74c804d1efe008438b8579218a45f490a8f2105953dfe8478708a44f013400f8709211f3a6423d8b851a8a022a85ac02101092e261658da184b61c2423d8da0a07739d43438ce09b430cd46574c8983b602325adc04d16b537f66fe871696b716dc2d885b516b537760268ddc9d7733ac79b517d8b6a45f26cbc71d0de63a6a5bed0f116fa412c38690130e0a0cd48ac8e291e2a30fc38e8d9725960c3475d8ca31912149c7158f2f18a6313c3348da118f231ec81d8575171217941fa83771e5617e41d04d979bba2df48259159187e) (ReplayFast.packedGroup 6 0x3b446b58c590abe305c2b050b583b642d2636cc6d20793efe7df870123514b3e92f8c4c97673b3c3868bb3047a4b3a6a0c4cd1fa93efe380870908f6335c7df85171d022e1a850c64f214146a666b91a923ef39d48fb8d40a3531c2466b91b924be46a438b915d0af2393c30351a999ae46e4384847b048a46a47b8916b195d372e38b83090a623fb28bbc70922ee129c92b519d82023f72911c6910d26488a5ffc70f087611045e88bff233a401a927c2b5249e320265bc71108f635025ffcbff18261c825e2d2870e093e762528f9d1f7233f2811d023178948969128cb69e473c8c6e55083a106372a878d0f124994b0e9618dca9eb33d646e55155a1e245527d2d0f11f493b069128ec0a29343c48a44b9ba1e22e6a6a7d0f11a9d42b68568dcaa3b7476c6e54b7796ee372a8eac3391b952fd65fa8dcaa10b43c48424f7ba44a3dea781cf031b9544fe878913e9b6736cc6e552bda44a4af268dd2251a35470e91291c29a3b489468e52a9a552372a950d2a11b95495e8789256a1ab43546e5525ba4b6372a938d0f124e147f687891fca447488c6e55205a1e24812661ccc31b9546a687891a8a11743c484551b5a36a372a5eccbd91b9539c68788e709b0f330c6e54fd3a1e23f4a85fd0bf1b9544de89b8dcaa30346046e55141a282372a727d0f11c9d455e8789156a2a743c48a950a5a14a372a83fd0f120fd421e8789086a18f431c6e550aba1e242aa866d0cd1b95425e84b8dcaa147428c6e550c1a182372a7fed0f11ff93c7e78f8dca9e7b43c479e4f479e8e372a78ccf191b9546966618dca9cef39dc6e54e4da1e2393274ece9d1b9538f671e8dca9c5f38bc6e54e41a1e2390271cce391b9538d671a8dca9be743c46f94fbf9b66372a6ead0f11ba9371e6e38dcaa22b0c946e5500ba1e2402a6e2c3a71b9536366c68dca9ff743c47fd4ca387fa372a92fc3391b95358e6b18dca9bbb173c6e551b98ba2372a943c3311b9539161e98dcaa57f0d9c6e54dff86e2372a750c3f31b9548863bf8dcaa2030fec6e54cd787fe372a75ac3cb1b9532461e68dca99931df46e54b5786c2372a5ccc36d1b95373e1b18dcaa5170dac6e5516f875e372a7b9c3a51b954a8e1e28dca9df70edc6e54cf78786372a8c8c3b31b9536861d58dca9fab43c47ea4dbba1e23f4a7e8d0f11fa145468a8870a9a6b372c1b3835b1a6a476a7cecf9d0e1547466e5921523a1487e878915296fb372c384866b067232ba79dd0f11e76372a8b9cfb922e548069008dcaa0c707c41624bef97ee2fbc8314b87819e355a66eccdd0e2d404e0678d56a2e7122c6a54d459b9635cc2e8860a970b0abc1654de99b9630a46158de89eff364438e5225a1e2227a6e5c70721e31c24878871108f6372c9128705066a32ba912d0f1244a1c447bf871d09d61c3437d847b170a35140269173202543c68788b8725962df408080c51fb6101c90f4b87970e1c5c5be81011b963dfc38e80c51b763f6c6d08cd3232216c437d8cf707fe15e477d92a31ee645bc92981f92516373c5cc8b5718fa3324648855f186235ca8b7d16f05913bee6d08cd316fa04040628fdb08f6372c67b91731df632ba8b9cdcb16fa494c0fd91731b9e022a6d0cb7d1b42007c75a87049b432e1c38b919116fa04040628fdb08f6372c6d082c519ae07bc0fc91010e0a01349108ea1195d36865be8101018a3f6c90f83ff08f63684382804d1bfe4afc7229286970f2e1c87892cb16fa04040628fdb080e487a5c3cb7d020203147ed8cf707fe11ec0128dcb202607bc5c392a3237237745ab4da5a3b2320a6e5cdcb1b4a1c44380847b24bd36960628dcb84b62df47bf871d21e2372c38686951b4a328c6e284eb222a3efc8d28d8723aa1a3c6ed86c11ca6381c30851159efe1c746e5870d21e236946e284eb0d2a328c12d911524ca1a3c6758d8b1c0f379c6b94dc59c562df2651cf7f0de61c726e5cdcb20961c443808dcb16fa328c076825b1efe1c748788711244a11ec74084eb170a0b2c16282b703f245cc6e28e071af6045c63e9237172d372e7bf871d0e1e372c5be8cc11c55328e12d8b7d1efe1c748788ca30e224894380847b1b6613ac27784f1170a497c3868e7f1a6e1a3c16582c50ef634148b98b871c161c5c8218bdb242e35cc24c92372126022a69bcf7f0e3a139c38784eb0e1a1c0423d925f16fa34dc7aa8d53177a1b3c38b86e317b60b12651cca30e1a03146608e2b16f9330666091f70e0211ec06291592096496488a8f1520a234dc827870f0cda19a48e7504f96fa3dfc38e904f0d2216dc1ce917f1729414612d8b7d1efe1c74878868d0d1e33ac162866920a245cc3488e0b18b61b2a660c25b16fa3dfc38e90f11f7e4adc6608101170646ec3878e8d241e1c0423d80c522b2475492c8b8102a647e434686ab19d619a475e8e4720a147e65be8f7f0e3a43c469b8fff23f23f1c5dc8493222e0f3c38b8b5d22e6382c336866917a6320a907cb7d018a38aa651cb7d1efe1c740808ca31e2a13ac7ee4ca384b6328c90780c51b0f2df40808f7f1fb61c048ea8d870e1e412c8af520f96fa3efc0808cc1256e46947bf871d0d2a43c434686bb0d1e376c36082cb19d6394c308920f1c5a175c6b98d571fb6141c6bb848f231646ec723918499473dfc38e869504b62df48788ca3018a))) (q (ReplayFast.packedGroup 6 0x310c6238c2318564a2438e86f324ee1ad43638ead1f5247725e5d1910e1e05346138c2b1b1a308c8568c63242a3264382921f0e16041c5e5902d1d2e352c5bc90551e8201fc8cd519f8e1e05348094c638e1e05346ab5079923e248448b907925793eb66a0925f1846309c6158fad210a48548a28c1b984630ac38e8d730db235043888c1b176a48e43798c629f5b350492f8c27185636343878fad242a3f52895d25f1846309c615866b0af61bf48954fad8e2205347ec4cc9a4be309c6158d8d184642146648ffa990b122c6429212998735047ee4e2d9c5a091438b85b11a821c448dc8cc321c6448c38691731c5a091438b8fdd1b263eb46df9177096a467c620cdff188235e48b08dc69f5b08d482a8cdb05560b2a716cd410e2246e466190e31fba364c8aa8e2d0e3a448c38691731f5a15e43078c391b7e49227d6cd410e2246e466190e322aa38b438e91230e1a45cc6c88fdd1e2a1c5c0ed82a91ac20a1416e8fad0e0a454c6df8cdb04fe0a0c37e91929f5b1c5c0ed870d21c63eb401090031de2497c684911b257e31846f98ecd010a31dc1c28ccb1baa483478c5155a182446a716cd410e2246e466190e31b2638b47b885790e2e076c37982a90c1a177c8aa87050af634fc13c8bc724be336c79d8dbea49335043888cc31b2646e42bc85b11c5a1c746a087112372330c87191230e1a45cc2bc8fdd1b2649243078c390dfa44ea61ccf1522ee310425a8dc71872427289dc579227609fc3858d410e2246e46c98fdd19863c548718d4b1f72050470f871d05ae0b2a70fcceb1c5a43046e4513b84b246e45bb825b22763792636c68d1a821bcc35287110e3a41740808fdd1e2a053c0aa90b9084610bc6b58c6d1c3d39069458cbea5871c440808d929fdb1c2c96591d924be0c5c65f8e0f1fda125464192c30a5e36326c2c98d22ee262a95fc37b06ea49c495f9084a14b110c630843aa45b35040678d930e1245dc8ea8e6124c648b25c2cc610885488e48f893e9bb324f4698522d8e1e48b476787090c7a192c82686451b123762916cd4124594a6612d901c9ec31c2474e8fd7058a133c7b0522d819e1c3c95287091b2648b494c8e29058a46f47eb92531afa49147fd84cf096943a68748d74a5874b2c9618ffb190614bc78c52838d264a0c91152a5a54a083c1624eed9cea040494a52a5a54a2ddc12d8e611a823bb43878b8509161c3485290770e3942962db81d9214a3bb43878b8516ee096c80e84cf1b0a128c72092211ff52e162db81d9170a1c3c5bb825b1ffe1a345f08d6d0de643826b6c5b703b24a946a08b850e121c3c7ff868d16ee075c12d8be10e2e398480e871d20ee1c346b68fbd099a181488d4eed9dda076438e92a503ae033c825871721fa1c32776d2a516ee096c157814f059208347764b858e124a946a091d5170a096c7308d92970b07642db90a522ee361438e870923aa35041628b85041a1c3c8a2870d207e2ed46c9507d938e269c4a3870922ee41744c5891720fa408a952cd410e21429632781d70e2d376692f8fd71bb24072642d17709693d869298ffaa4c734ac8258d570e1a498c0a7871d1a8205ac6848e2b1aea110c92f8c3d1c01472e695925f195d491666992cb010134ae73a847b02d53df61c28d7d1ef93e067c08d2b248a28c2918c155202541de38880cf1cf14526860914923c2382438252c7a58e44f43865085a4be421279cc64b0c8a3b3c9008f15029e3ce413d871d201a095c83b51c19d9e47043258d410d62191431e8e351cea38a47ee91af16ee3c545f091e122ae1c3c8eb814f224d3d66306870b0bbe3d647e38ee120161a3c5fb9088a08b41149184bf39e2a053c0a68bf3239536c68d28e2f240339d490081011b613d9638486450c7a497c6e04db18e123184221925f1d03191431e8dc124da49e47404c4d8e12497c62652019a821c4288dd25f23723f5271ace9d1c6a46e4630911b1a82191431e925f2402110c93691ab1fae36c493c870f1eca3d8464991f71fb238bc7ee8d4f22ae3f540818f710afa15d40618c85214a4a948eb917a990b3b3c32582810e1e193c38b8c85179e0c143829047230e42dc38e809f1d6640128bdcc0120c938d6630911b1a82497c90084430c8a49b493c863d23561c3c8fb8b86a403192c767810120e604049008c1ba42a3f6a740c70f23ef3c547a4814d199536ce78a8f3721a9446e6a08710a3a731f48e9911a9a773ea469d4c618c8a3184216925f1e6546a690a904a9eaf3d5c3854e379c6e1c427beccd3259602228aed1271ff52fae3878f1918fe2fac7fd4cad978e32b26a0c7091a821c048ae825b08f63df438b824b19ae46a46d991f71d022e1c335920184f23dc45cd4f7d8e121c0423d8cd7235236cc8dc8e81170e4312727ce4f0e1546263368669238d393e9458fc69a831c24380847b1b6646a474090131a82335c38091f722ba096c384847b1f7e393a6a0c70908f636cc3808cd71a82462438791a909de13c4740915d04b64a247df920320263df490085a90d7a1aa4798844118362f4471a8b9b1faa37542be90a4a40347dc900917a9c9f1c2492f8c6721322e6a6a0c71d0e021c248d4847b19ae457412d92890e1e497c8dc8d4119a94576384847b24be32ba8d4c47b19ae145a60dc71d0bc6182c60d8eaca147449c85191d6982f) (q (ReplayFast.packedGroup 6 0x1bcc38e8ced0e16393c382924521a2360c8978c3a9f673504388870b0e120a940e681d51f661aec3798d830e3a1c340aa8c3b25363a747064fb38e163ecc0ed87171a821c440ea907f0b6e38f4386848b1b0649fc35586bf23c632447228eed1fbe15e478a8be91de1478e3858fb30b6e076c38b8dff16ae41fc8f18d730af218428f1c70b1f6616dc0ea81db0e2e38f43868d830d7e49fc38e8d410e221c248f1925f18823bb47ef4e3d8e121c2c6a0871125964a2c3828dff16ae334c83f8cc91c7a371c73a8e871d3a4344630808b237a01b47d891b91c1a44ce8998d730d2614dc7f74fb38e1641fc3848d4119da484c77086bb0d7e1a3c38684951f66076c38b4fb3999231fc64b85b70e22075471e8e75237a3a747d98c7d1c1a46e49034e0d8e3a2e947064e3d99921c447ef857902aa1c7471e9221226541fe384907f0e1635043888fd11b2644840678b8f24023c545bf8e7503b2428421d92330e2e2eac6be82a9033604c48079061178e07ac10b8deb16e93f468808fd0a3671c447ee91231e2a3bc27e8cfd11cea369a7e8d07f1fa2373c8d987051d22076438b925f0336418c38692631c4e1c3a831d07f0e163a748314fd19fa2306a831ccc920c60b147529247236a476c0858dd09af7091415452638e1637ac38b8245055233f469f8111021e2e7c5e38c7d19b6418a60dd12d248e306a67ec70b19fa3a5a7e8cd41019e1c4283fcfbf0e22033c83f92cb1fa23efc38891770d761a34931870f03b232fc6bd871d1a2a308c08082471d3a46841548cd516fa13448e6827e9a2b35ec38e8fd10d1e41fc8bb92630e1e4b2c65f849523b21b0435f86ab0d761a3473a847f234234547f687169a2b1c746b98d151ae1308e6bd871d24c61c3c7e8917720fe4b2c65f849523b23efc38886bf0d561aec347868d088235cc6118f151b16403436b8f4498473f4434792630e1e45dc83f92cb197e12546bd871d1ae647647df87110d761a347ef8d43184613447954d7b9fa245dc83f92cb197e35ec931870f1eae1c340ec91d91f7e1c4435f868d1cf2055495a82891cea03cc76d82a91d46110464f8717048639ca774c66b1dd1498e7df871102d6498c8ea8e60a0ff3efc38880cf20fe1c3c93191caa0ff3f448bb907f1f7e1c4406781d90d7e42b473a843b1afa491465f8bab08821b04355868f242612543868cc900da31fc967842918d2398c7f78d730e3942b67df8d92986f1c742978c3719061b5c6c5507f9f7e1c440808fbf0e22033c0b54fd19fa2033c0ec922d1c9e3f1c38292451a5643427e8cd410e2139de245870f1cee397a713cecb195e3f5c684844d1c021102895d2871d95306e74e82c49aaf3d246ab51fda59647f2878cc27184230a467590caa5632d5c6e391d72561369e6a08d929ce34a1c7385271a4be49c2611c4cb197d3c0690a85b119ad307660e91a69d0b3a145e291431e0248546698dbaa34f35048d387109b1b16d48808cd69f5b1c2c6a58e9719a61ccc5e28ffa99af1bcc6b14cc98e1233243888cd70e0232da664d25f19923eb46138c2b1b1a308c6d3870b1a8243c460d814d2286041c8d4908522562c347138fd120fe421c59a90ad1b8a3974157871d1eda1bcc93b90c50c1616dc7b8857d1a9601f402a8bcb164e3da46558b07160a09c47d58e43208a3f8a713cda70e16306c0838cd31a9544ae6648c1b235205348958cd11c4d306e6a0925f184e30ac611870f210a48548a28c1aa1e3308c6138c2b24b646948784da7984e30ac6118d411b4e4a9c3879085242a3f6a953cda71a8205347ee4da79b4e2c9c92f8fad184e30ac6c68c231cea412c335866d0cd22cd458692a702021bcc6a18f35240a1c3c84290bd1b12334c8c190e0a40b33243798b352096096c73a8fad184e30ac6c68c23251246a47b6920524ee3cf48628f690e0a16dc7b8871719564344582914d04e241226d3d25f1992308c6138c2b1b4e421488d870f24b6412c12d810123b9412e73a8cae9b4f497c6d38e75195e369c73a9101242a497c6138c2b1b1a326433686690202350c8258f350e1e35f485e8d89248a334c31e81d52219369e6648c27185636346118da724b6474438e870f1e2a35cc37991910db2468c86a8ff90d661ad43368fe50aa2184292dcd41029a3f726d3cd411846309c61581551b224744878d0850e1d33266a08711184e30ac6c6870924be332485e870f21e2485482550bda3223fea664cd410e223324387814d202533266698d410e221c246118c27185646448429215258a48e438e86d919921c2c85e8d4a99931c246a08c271856308c84292151992364c73a8c9919a6369c6be925f24b63b2a8eed1dd1a85389e6138c2b1c5e308c71390850e11389e38e8e270e1d33268c88cc89f5b3eb43844cd1984e30ac6c68c230af633427d6cfad1a821c427d6cfad2322318c8168fad23221c3c3858107242a352c6699256a05b40b46138c2b1b1a3eb48c88c2318c648546a089f90e1e05344e48c4324be251c94b9281193243c490f919f19a64b2c3828acd10da44f406180cd1fba39d408080ff1cc23a7448b866d21a24a2438e86f324ee44fc30585b70e2e28ec7b880851f6205ec7218d29047e319c6a68d85244940b67d6919118c648546a0870f029a497c69e8fdd1cea398474e8cd5233e477633691910e1e) (ReplayFast.packedGroup 6 0x390c5e3817b19b6320463e82b30595363670c87051cee46e48c78cd30e1241fc6bd86f320c2485464c8d8d1e02358c2eb87170b6e182c0108245216a3dc472182a922aa2e8c0bd91d30e1d38668c78cd320fe35ec3798dbf23721c248309215217e3c046b185d70e2e16dc30582451ee20aa470c8dcf1cea41d26e7ce7720fe35ec3798fbf0e22463c6698d4b20c2485438491b9217e309c738870f022232646df8dcf1e02358c2db85d70c163dc470c8f3f18fa1b04662914f0e2e091468180251a7a390c5c882c89a0733243869287088210ec6818d0905da34ca79fc717048a0aa479f8b9f1746336c8078b5f1ec64a3a662c717048a0aa412c8fc3198a3d8c88e843b173e35f46d64e19a0fe418490a8cd09cef1c2483f8d7b0de6418490a91b9231e1c2c6ff8b5721121b048eb8cc90e1a4a2c3828d730c164b2c2d887170042360c3878fff1f7e1c4466990b51ee21ad42db82451c8634fc92f911b02f605fc5d08c47232e39dc7768e18a2a31c4473a842b1fba3c548014f5f9ebe454269ec2b50e163efc69e813f1d2e352c7af8f3f1e813ebe2d78ddd0d163eba863c70f218e372270cc7110de63f7492d8f1517de38628c7d061242a495c3844d7b8e1246e438e9061242a35ec385918f0d821b147fe8fff196e33243868d830e1e397c77d911aa31f35ec385871d231e1abc35d87011ffe1c446798155217246fc6f14cf3a31e35ec385871d0e021c447ee8e751d3a1b0c6ba86bb1ffe4184679870f1b06398c7d0870d1b3e01ec1448fcd055133ce679871ca31f35ec385871d20c2485483f860d1f7e463c6ff8b571b1e310438782af1c2131066bd870b0e3a418490a8cb720fe18347df8c411fba463c6ff8b571b1e2edc1578feb04de0b2a5dbc71d1af61c2c8309215196e3efc83f860d18823f7473a8607176e306492f8fd51fae3b2c600916f09a611342678be71c022ffa8c7d061242a495a620c70b029e0554620870f24261c325dbd061242a34f45bb8c411b7535ee6bd8fbf0e221bf45db871d231e38b4387920b055e4a246c88e5904b63072716d061242a38b48718e75024e352c74e921f05961c141558c5ca31f35ec361918f0e3a4aec3878e2d1cea3f842208423259d4aee7df87110e3a0abc944814f021e4aea8c7cfbf0e221c74386815522460a2473a918f17660aa46ae81d518fa2e948ba4d7b8e3a3efc6bd8d911c5a1c3a6bdcfbf0e221c7492f8d7b04b639826bdcfbf0e22040473a9061242a41fc6758cf30e1e313488d8b9b0c7a3dcc8b785750afa350c2678bfea0c33efc5c790611f7e1c246bd86f30e3a38a471191450e1e1c342208423189935ee38490611f7e1c4483f8d7b0e1e34ac8a18e231fb21c74893912f23723aec92f8ffa9d773d2478a8bed186635cc74e8ebaa25f41fc8978fbf0e2241846bd870f0e1234ac8a18e231fb2449c7a486d51c121c148dc92872256477c7fd4d3b9a7635aa893c70d1e923c5438e912717de475c36a91471d8e3cdc8658c1f0bca177c34591b90e122f8c951844108463cca5f1c6071baa2f8c88a8ed10881451e6758e9d0e1135ee8978d7b1f7e1c448a38fd91e2a1c248968cc920c23ecc74e90f1200e476c94d50078e123efc3889143225a3f6478a8e9d19d6401c87f91b91f5a372478c8c951f6204ac094925f192a0b141658ba718fa07345c58e6517560aa466987051d92091429087169f6344b46a582c505962e9c7a08fb1039a2eac21d4fad9f72133c7d650078e12401c7eb8fb9250e2ec26bdd0611af6110489687089af71c24896870d08463132830cfbf1fb648047ec4bb199fa1c127d9cfbf1f663f6c9008fd89f6744bc7df871122ee3ecc711816b1fb21c7473a81010e123d24379843b0daa3c3c2db85b50e2e2ec48308d7a9f6744bc7df871122ee1c3c7d9921d1fb63f6473a91bd0e123c5474e8d7d25421c34664914521e233ac5fa8c7f1b8e325425a8709058a0b2c7b08ba7250e3ec4382805501154a863878c851bfe477c36a869d19d64a8290ec70f1f6644bc7df87110d5e1bcc38e8709228a38b47ec870d1cea46f478a848b190a3a746be8cd31bfe33ac045921d25413ece8dc91fd24be1c22897cd41225e1c3c7d986f3205e1c727d9cfb31f8e1c2c3848fb31c9e1c146a08711225e1c3c7ec8f1522861c34817871d1a56355c66992cb16ae37fc6aa8d9721a21c5c8f48bd30daa190c8e34fb39a821c44385912f0e1e3f6478a902f0e3a1c2469591431aae1a343478fb316ae128c6b99003201a3cdc7d4920320413ece385868f1a821c44897870f1fb23c548a1870d205e1c246958ee11bd212346cb8e2b221544be8978d410e221c2c7d98709251649143828d2b21a13c166648c7ea25f3504388870b225e3c148ec8ced0d561afc34792131dc21c3424a8cc9192e46f47ef8f1502aa432c38e84d10dae35cc641900d1c7e391c632843d256e096c5bb901c992f1c2c3848fb31a821c448978ced0d821a3c770849524261c346648c7f192e1afc35591d91e0a35f494d8bab00da3fbc15482450e2e0c3c3828e6f1c1a3f7c78a8155186e419c38e4e0d848a1c5c24a868f199231fc360907f04e638346ed91329fdf332463f8d410e221c24144871d1ae604c461d8fdf1fde35d46348c83207a1b5c6358eaca537440492b512f9f66350438887090d76)))) (q (q (ReplayFast.packedGroup 6 0x3af474e90e11bb633548398bf71e921b2a6edcc6f19d61c74720868f0d1a45dc6ed91a919ca1c34246848f0d2a320c6b9921b1d593af675e870e97ef35047ee4ebd9a8231bc35486bd0e3a3904347868d22ee16a48dc8e9d19d63af45fb8db31fba04046ba90e718ca31ac6418fa7244630225fbc5ef1ae62d5c5fb8cbe9d7b3504637871d1d8e3af47568fdd180a17bc6b985e31aea46f45ab8bd118263e92720ce410e1e1bcc38e8e9d251139068a186b90d1a41fc6c291411e2239044a38fe70de62b3438e8e9d25123d6467291010bea122c4368ac120ba245c7bd8c49226219a481e4f598d723d62720c6050d723d6634692572356128c92e4ddba512376c38e86f31eb149766379177197e4b2c436925d1c821c1483f863d1d6a33246e386990d9644f406792a5243144f68a18d85128e312489e8f8f23862dc4718899d1212313c628907f1a422b347f386f30e3a3a4c38789c722823c446fc8cbd127a3dac68d92bd1a6226647c48ec11bee36746f88f071f02452c83e8c6d22153ad66a08c6f0c7a313c346870d21a635ac78a8d751fb933966a092150d1a339475a8dcd1e6a1bcc35b871d252a4b143864f3598de1a343478ddb19d641fc6728eb51fae49b490a8dcd1e6a2d5c6518ea120de3ccc62b8d6708821c3c3538e81251246a466592a90e3a1c34802922d1ae63aa45e78c150c2137366a08e2aa1f741fc87d4bc598de488490a8e09178a4522863cc6f020e1c3c78a86f302aa39d40b290c7189a41fc87050c79f7216bc70490c70e0a480c78f502798de1c247a0902704b62ddc74e901d1e16115422691b921c637346b48d610e09409e6a082c524a61c247a082cb05aa3f6490a90e31fba39d47b28dcd0e0a358683f8d61204e375c8bb86d10f221b326e6cf411b9a39c42d4928722a6352c6eb8b7b21163504322864f1eca379438b8e7520760b747ee508b9ac241fc36686cb22ee1bcc384871d237237348718d4b1bae2dec8454dcd98de38bc78582d51d3a0b2a845cc6f228641fc6b086cd0d9646e438486f30e3a3d04845886d1d263c448a089471fce45dc6c28d4b1bae37345dd80e30596245c16982d51bb22afc5c3870d159a04bc47f8f7a9b9b41fc6b086cd0d961c2437e86f30e3a3d0494391b91b9a1c3483c8dd9059637f412d82531bca412c62c92351a59409e02a80df01ce409c90880210e2e16c483c8dcd0e19409e6a08c6f01c21c2407380df00aa358483f91b924be409c386907b0d9a38147ce871d1bb23d04165825b1c1e3a74825901d08fa38a48a891b308a6478421e8bfd182d41ee637870900aa409c3868e0324be46e448b89471ac241fc2db85b10b6a1e4470487170da241ec90a80211b0a45dc7ce80851a962dbc7c18df322913e0e6378f8322861c3476992b91c6226747c885b52302470c6918f871ed626946ef8df11f02242448f893f1a62266478689c91b3a3c1c8a58f930e1e01542db85b10e2e00840428ba31c12033c56680cd0186485443685af0b523c0c3c891b914be41fc59a8f410e3a3db467f90ed1ed20a84686910523ae35cc64c8cd10c1631f45868f710afa05ec6558dbd1a3a2f1c8e25105a28626943868ed3257224fc69889991e1a28ec38b925f237244141be8cbd200a01c495e8d0916ca2d845ac8eb71b5e37bc0bf8cab0abe15ec5865027a4be46e46648dcd1c12475c90a91569b9b358483f86cd0d9645dc3798d4b0e3a04ac6e68293204e336c16982caa423358483f92110d9641e4379870d1c4a42ec38e52119ac241fc2db85b10b6a1e4438b80850da22e8c8bb921119022efc6565079a0fe381438e8e251bb3350415782d50e1e43d47ee8e751eca11042118c4c9d2735049448d911cea3a727a0cd4118de1c3c6c8928916ee096c73052119f86484463e8f411d262dbc0424f83a0fe2c9a6efce31133a377c6fb8f8313923c347888dd91331346e68d9078a28735044fc4c6f9a821c4292ecdff16ae4a5a5fbcbf72015486666992190101488e3868cc91b8d3f9e59386fd0de63f9a858ce3321613c16782870c9a47348c718899d1bbe3e244d389991da634c4484922299ab1c2473a8e9d19aa49741624cd58e12335492f8e6099ab39d466a870908be31bc916ce7502021c3c952922d1a82033c8a1870d1e5e3bb46be924524f23b8283fd07f20c248543848f3b0e0a4a1c8dc8dbaa0ff3cec382907f1af61bcc83092151f7e1b1c6b191b9217d3cee7df86c720fe35ec3799061242a3cec385918f1bfe2d5c8464f3ba0fe35ec3799061242a46e4862871703b63efc83092150e1241fc8dc925f1af61bcc36390650bbe3cec02a863d1b7e33f43038f7124f6431476782a91a7e2f1c5cf8cdb02223d8c626870e973f41fc6bd86f31f7e3b3c15486c720c248548dc86071ee2431469f8b9f178e1c2492f90650bbe3cec93d8717208e36fc66d8f6321a23c027dfc70920fe35ec3798fbf0e22418490a918f19a646e473b8d8d1bfe4b2c9458b570e0a35148448d731ee216dc2d891d70e2e326412290b50042411c1548d3f22aa2e8c721911b178e1c3c0bd8c47249e31f479b8b6c9b1b41fc6bd9061242a36342d88f229b1b46e46bd918f20fe1bcc83092151b1a34d46698e771c321c146eb80e71b7e352c3848717048a42d40ed802105522dbc5d18f011ee22e6a780c7171a7e) (q (ReplayFast.packedGroup 6 0x37348d28f151e9231646b485ed21463cdc91d900b0ac22fb46224de997da402a730cc6f1d12497c3368e609d1341a4742870d24be3a2434a8de91a9e43ec6b48ebd226e17ec2f691511a1235ac7f48e75234e34ec63c8f411d593fa66a08c6f1b223fa47ee51519a8231bc6b28e8520d235a42d485af2372110421e8e7522a236447ee8fb91e2a352c5f78cd3201544de6a08c6f1aca3a1438690690d2a35a42d791b9226e110473a8f0b17e63f7289bcd4118de41a48dc91371d0a1c3434a8d690b5216bc7988e751e1611f47ee92ab0c163c547688d7317da421a798cd651d0a1c346b584231a12108483491b9226e1a546b485b521f637a47018ebd0b621c5c2db925f1e6235f464f870524aa40cc7418ff31f8606642b4911d208a36f45d08083242a4aac8484c9f993e16c438b85b71d7a46e492f805522b63b7c836901f19024aac3908c7b046e337468b4ee988fe15ec22084171dd1353e6378e850e1a41a474486952372497c6d88d4f19ae41947d785df1ba9353e6378e850e1a41a47448de91b6246e492f8d4f1ee247026f4c6952372497c3858ebd1bd23d1c87d8faf1e1e1c14767863d213616dc8eb8717004233748c485491d993a266a08c6f20d23a14386871d029e3a24717870b1d7a3f74874907e9c5f38bc6378d410e3a053c7ee4e2f98de41a48dc871d029e38bc8628e8918de39d438e82af029e3594742870d170a11046be8d091ad6469c64f918d1dae40ac0878efd19020b245e38b8c9d1335046378e850e1a41a438e814f1fba39d492f8e35250b1c2c75e9284a05731bc38e82af029e3b5c8158e891b6a043c5d68bc119b541a637990690e392e365c691109c5f38bc6374b85970a10ea742cd4123723a146a08c6f029a332492f9013237246a46dd91571bfe475c93b8fdd0e3a412c157825b059542ae34c8de6a027404c6374d659a8235948554bef97de1c72855d0ab0e1137366378d4120fe3d247ee50aba15648546e64fe18d2a35a2855cd4118de42ac7f0925f237241940808d911fba496c38e8f151e92335c79c8ebd1ad244d463084390e0a402485f8bf09e7335046378f391fba3d247d74f39820231ba855cd4118de42ac38e814f21e942ae6a08c6f2156053c87a50aba1561e2c38b80250bda1e442db8f711e72403a91dcd4118de3f7491d8f36a01f350463787171ee204041258fdd24b6403c78a8f491e6e1c3480690fb0d023af4675827b0e16094c12b8bc31ebe336279ccc6f1a821ac479c919ca157350485592151c5542ae7f090ab2372181a855cd4118de1e442d790ab18c21ac408091a51fba46e45f9cbf30c1542ae6a08c6f21561c740a790f4a157350463785af0f2204048d2925b1fba1c347a490fb1d7a46e489a860b24be2fcc6b9843321552fbe5f78cce9fc335047f086f31efd41fe83f86d09ad341fc3654d97a0fe1b4a61ed07f0d91379e83f86cc9f5f41fc3675091a1221c2288ed11d0e154956651925497332e647d750699a821c249448d9104b639d492f8cae9bd330946f44ebd98de350475e8e7520d2379c38e814f1fb9379e6a08ebd1cea3f7463786f320d246e4347868d20fe45dc78a814d029e3d246f38c3d0e1a365c6b491f71c0a128c5bb915d23ad41a663791770e121c3c8348ebd1cea1a3c346925f1c1e42148dc8fdf0b523fc435b863d1ad236245f0849323b2096c7198cf7204a3c548e84fdf98de497c3878f1918fe47847ef4ff198de1c2492f908523721c3c75e8e750d1e1a3483f8c271fe22f8412d91430d4a4a0c34e90b10e3a1c340aa91d0a287450c346870f0e12497c7078ff11906324c5f0825b1b12271c6c289471e22331c4ce91411962470c8988b71127a34c44cc8f891bee37c44849085237247f4436868f184e4b1c65e8ec11b3a3c1c8a592bd124245dc75e8e7524264a2c38284a3159a34846fc8f6b1f0241a494b847d08fe11e483f86cb1fce1bcc38e907d1ad63fd485c911b1c2638e46e58bcd19c22dcc70a843ca17331bc379871d0d1a1c3c384925f1c1e35ac85c8ebd1cea47427f8cc6f2286271c6c289470e121c3c7888cc7133a450465891c30d1a497c707913116e224f469889991f1237dc6f88909210a46e48fe886d0d1e309c9638cbd1d823674783914b257a24848bb8ebd1cea484c2518acd1a4237e47b58f8120d24a5c23e847f08f241fc34c86cb1fce1bcc38e907d1ad642e48e891b90e12497c88d8e131c72372c29a83811fe2132472384cd25323382909cc6f24be46e4834907f23b2484c92b90bd19061c3463f86990d9647443798f42a10b31bc842868d1d7a39d4384847f0e1e497c8268e0f22ee41a4347907f0c0a17fc36592c318fe3324934870d1e2a45a45ec8be11cda3be46dc52c38d1a45dc34c92c31b493f7e6a08c6f199249a478a8fdea10b1a3475e8e750e1211fc387925f209a383c347917720d2421438492c324ad4136767863d209a46bc5f052c39a82309c75e8e7520fe4b0c83b871d0de64ac2961cc6f1a82128c06792a50d1a1c346b5869d258610f47be90009d7b1c2475e91771c82497475e8cc90e1a321466991911c823b7c88d4e419d7a390434691aaa0d32d5c834525d8b52475c6e390689c8318f475e8e410d1e41fc365925d22d21a6424a8f049d7b1c3c75e928904b6497c6574ebd98de1c3c720907f0e3a) (ReplayFast.packedGroup 5 0x1c24387920120d238cc73a8e349b2f362c5e292211b2e1c3c3848e710e0a015438e86f3178a45dc6a5871d0e1e1c246c48fb9230a350c7464d978e121c74379863d0d223f846cb870d2372332492f8dd4a4431c246c58da1178a1c74379870f242a48847508ca31e162e3c6d892391fc21c346648c7f218e1c1494390cd1e3e2e649368dc11fae3fec6a884491c72133c1829164a18f362c38e86f3178a36c48bb92151fb63f647f0870d218e01546a54da19b4248846c58c2518561c2491c925f17d536866c5870f1b42446c3844bc58e121c3c860911b0e121c7490a8bc51c123324382870d09e62fba900cd872402364a6c5cd650e112fbe2d785a90e3a1c3434a86f317de362c2f785e91c9945de8bb8c3ca13342645cd8708974f0b2c5d382c4995f096c5bb8caea40348047ec506984b6191431e8d8916ee4072742cd650e11329e73a8b8524be32bc6a18c4d1d12329a6b2cd651d0a41a46618ced1b0e355c67a92011e2a39d48de8d09073e395c1c68de70e0a3e747784d09a0d23c5c38e86f319863594742870d20d233b46c38d571cea33d490084411a12469c8de8d7d21ba41fc63a80811d5e015491f923d18b2420c3824ced9b0e39d43858ced254a429466992cb1afa020291fd23f18dd36c66d88c6ea29345246374d579aae31ba918d23118dd35066a08e369fbb35047ee4ded9bda31ba891cd4122453c5e6a08f169d1b3a3463751459a8245126a1cd4318dd38ae6a08e2a971f35045c75239a47231ba8ded1bd18dd388e6a08e22a39335048e451e1a3c231ba785cf0b18dd3c5678a8c6e9fb335047ec50f59a8243d26c9cd411b253f6e6a08fda9b0f033c6374c9b82aa31ba67acd411fb13a2692f8d09085632ba676c70b1d7a33b2661cda720d131d663a8c6ea0d331bc8348cc31d12095c67a8c9b2132361c5cd4c9b9a8231bc67a8d6519863a2412b8c9b20d246e4742870d1b9a3af4675870b1b0e431438b8fdd1b223d24763871d22a23ba420b8e3a99eb330c74482571d0a1c3467a869525121c7267ace7520d23a14386925f19ea41fc71a928499eb35948348e850e1a3af43858e751c6a39d492f8cf50881330e8348d651d0a1c3492f8cc31cea2ed431e84230881330e63791b924be330c0a78f49234a1c746f98fd322ae475c8618c331f5d3a26744866d24be39848258d4118de191483491b91d0a36447ee8dcd234a182c61a871d1e2a3d243458d7317de37a2730cd4118de359474486451d0a3984220843d1cea3f747018f151e922f3c8044e619d123a1438684211cc2380e6a08c6f0aea15f46b28e850e1a1914701866d20d246e492f8d911fba))) (q (q (ReplayFast.packedGroup 4 0x497c7079179213132be3848b77195e39d46a0870f1fba3c54891870d1e1649c46f391b921c645cc8018b77237239d4891870d1a821c3c384847d1e1643046d3925f223637cc6ea8e13212d49c63848b77195e39d46a0870f1fba3c54891870d1e161a6c34e91b924be49c488d8e0f1be6375478c8c31232e437c9018be0a1832ddc73a8d410e1e1c2478590c12235379e6f3879120fd32be3848caf1fb648545bb8f41058a494c8719027239243d43868f1522e6434c626502796ee1c2465782c51fb63d0416582ab204e2e9c5c284411d12497c5bb870d193633245e89253242a369c8f0926d22923dcc9688ded19de32540848f191c2631347108c9d062a49546408fb70e2d4b469688cde9d131c242208e8917093f6e5bb8fdb1c464514715870f0e1a329c3844da796ee369c90092311e2e361c73a870d0e1e38ac220842318992dde5bb91b91b163a147858caf19d53a16742871d0de6362c3848d6919d61b74657860d1b0e38a2742cd8b0e1233ac8348e850e1d2dde6c5871d23722ddc742870f0db245226c5cd8b178a1c7437992211852308461386930bbe432c78a8d691fb2480490a91b90c1948866c58bc50e3a1bcc9108da10e1a3f848dc8e329b43362c5e28da124421c743798cc918fe37747198d970d1630f2719c71d0de6) (ReplayFast.packedGroup 2 0x19b480e50ab8c7a42aa657ccaf24ba369a75ecebd1b4d3f1e6578fc696ef32bc7e35107995e441a6e3cdc71b4d3f262458da69fff32bc7ff4dff9bfe369a5abcda7195e2d5c7e44d83995e360a6d3c70b195f32bc6d38b771eca1c3a5bbcd650e11369e6d38b771b621c2473a8d4122463f743878f1520d2)) (q (ReplayFast.packedGroup 1 0x32bc3498fae9bff3af46ff8fc699373af464d870d1f923ffa64dcc9b19922d5c3848b7723ae371c8838fff215646e4626925f1876383c8f08c83099e) (ReplayFast.packedGroup 0 0xe1235943878dff19361c7475e8b571b061c346648c7f0de6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1200000200002000110002100000000120120000000000001100100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1200000200002000110002100000000120120000000000001100100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1200000200002000110002100000000120120000000000001100100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 56, 60, 113, 116, 125, 128, 164, 169, 184, 188, 205, 225, 249, 252] 0x1200000200002000110002100000000120120000000000001100100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j1.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 82 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 17) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 17 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
