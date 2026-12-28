import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a432849) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be35c698c7)) (.fork (leaf 0x10ea1b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x5d03a)) (.fork (leaf 0x1762dc59833) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2b452825) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1be35c4f85f)) (.fork (leaf 0x10e195) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10d1ef)) (.fork (leaf 0x1c22844f891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f636c6589b)) (.fork (leaf 0x10d18f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2f45682d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2744d81b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1be36c6b8d3)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b435865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23a472869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646b899)) (.fork (leaf 0x13a2444688b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e234467891)) (.fork (leaf 0xf21dc39867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x117197) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc31833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc59873)) (.fork (leaf 0x15629c51883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a625449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xde19c27847)) (.fork (leaf 0x1f22e45b899) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021f43685d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2023fc78881)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xb5d64234)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e324638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d439855) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce39471863)) (.fork (leaf 0x16e27c4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762cc5583b) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3346588d)) (.fork (leaf 0x1021c436831) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1f61ec3986b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1822c4568a9) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17627c4d893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb1d5c2b6)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a232462889)) (.fork (leaf 0x10a16d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4e891) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x15a2744680d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xde13c1780f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622b4558a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1722844c889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1be35c678c7)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3446784f)) (.fork (leaf 0x1e61dc39833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xf61cc35863)) (.fork (leaf 0x1722d44c839) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x20220438841) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7)) (.fork (leaf 0x1762d459893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2844e81d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xb9d6c236)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 2 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1b43584b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x103133) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4b88f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x15226444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7506a)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x10813d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2644b893) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x14224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xda19416825)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b62744d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1ea3cc728e3)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19231c62889)) (.fork (leaf 0x1da1b435865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2e45b897) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc39837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea394718c5)) (.fork (leaf 0x1b22644b889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61dc39833) (leaf 0x124818))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c62cc51883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10115f) (leaf 0x20238440861)) (.fork (leaf 0x1822e45a839) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021fc3785f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e460881)) (.fork (leaf 0x16e2d459893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2844e895) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xb7d68236)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13e25c4781f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19623c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11620c05803)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d439855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62ec5583b) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3446688d)) (.fork (leaf 0xee1d439863) (leaf 0x123816))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1121a1) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a22c448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822e45b8a9) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1aa34c62895)) (.fork (leaf 0x102a03) (leaf 0xeadce252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c456831) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x138840))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11a804)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844f899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6989b)) (.fork (leaf 0x19e27c4888f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2dc53837) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e43b859) (leaf 0x128820))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x112a23)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2744d893) (leaf 0x115623444))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ba36c668cb)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61ec39833) (leaf 0x12589a))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16a2744a815) (leaf 0x133836))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2ec5589b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x18622c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x5602c)) (.fork (leaf 0x1e62d459893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xbcd722e2)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1b435863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae34c63897)) (.fork (leaf 0x15224444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x72064)) (.fork (leaf 0x1e62dc59893) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x10213d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023846e8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1181ef)) (.fork (leaf 0x1822844f821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x11718f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1422741081d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1b62744d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b435865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2744688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x15222414809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc33837) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722c454889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1422644b889) (leaf 0x13583a))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61d439833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c59873)) (.fork (leaf 0x1662ac51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a625c49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45a8a9) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021fc3d877) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f478881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422744d895) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xb6d66234)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d239c64869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13623c45883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1a233c66891)) (.fork (leaf 0xea1cc32855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1131a7) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a23346288d)) (.fork (leaf 0x1021c434831) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844e821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16228448889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x109145) (leaf 0x10ea1b)) (.fork (leaf 0x1622b454831) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3a473867)) (.fork (leaf 0x17627c4d88b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3582f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be3746d89b)) (.fork (leaf 0x19a2b44680d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba15422815) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2dc53897) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x106a0b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622b45582d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61cc29833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x2023e440879)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x12622c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x4e01c)) (.fork (leaf 0x1762d459833) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744681d) (leaf 0x13a844))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xbbd702de)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa33462845)) (.fork (leaf 0xf61b43584b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23a473869)) (.fork (leaf 0x17e2844f88f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1922a444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12681c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe619431843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1021c437869) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844e891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1762744d81b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0x120810))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2b44888d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2e45b837) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1722644a889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1da394668c5)) (.fork (leaf 0x1822f45d8ad) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c6384f)) (.fork (leaf 0xee1cc29833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2744a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10aa13) (leaf 0xde1ac33863)) (.fork (leaf 0x1722d454839) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12b826))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5)) (.fork (leaf 0x16e2d459833) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xb8d6a236)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f80e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23a472869)) (.fork (leaf 0x17e27c4781f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x1962ac45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe214427811) (leaf 0x14620c11803)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d432855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e639c71863)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3346288d)) (.fork (leaf 0xf61d439833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15629451883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23746689d)) (.fork (leaf 0x12e25449883) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x20230440841)) (.fork (leaf 0x1822e45b839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x10c17b) (leaf 0x12a824))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622b448831) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c71867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xb4d62234)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4c821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f636c698cb)) (.fork (leaf 0x19e27c4780f) (leaf 0x130830))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635469893)) (.fork (leaf 0x1021e434859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2b45582d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1b235c6a8d3)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61cc31833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c6785f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be3646b897)) (.fork (leaf 0x18624c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x10714b) (leaf 0x5a034)) (.fork (leaf 0x1762dc59893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125643484))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xbdd742e6)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a432829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13224444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x6a054)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ca2d452825) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1fe37c6789f)) (.fork (leaf 0x111195) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2ec5983b) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc3582f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x114a27)) (.fork (leaf 0x14227c48821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x11218f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1762744d893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae31c61847)) (.fork (leaf 0xe21b43582d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239464869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2444688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a233c48851)) (.fork (leaf 0xf21dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d2394718c5)) (.fork (leaf 0x13225c4a889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1cc29833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x1c629c51883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1fa3746689d)) (.fork (leaf 0x13625c49883) (leaf 0x132834))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f22e45b839) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b235462855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc60881)) (.fork (leaf 0x10e1b1) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xb6565234)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae324638c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23a473869)) (.fork (leaf 0x17e2844f81f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1d439855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1111a7) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1021c434851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1822844e821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc5a899) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e636c69893)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x102145) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b232462889)) (.fork (leaf 0x10c16d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da3945686d)) (.fork (leaf 0x1822844f89d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1181d9)) (.fork (leaf 0x19a2744680d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc59897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b45588d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22844c889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de39c678c7)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c6b85f)) (.fork (leaf 0x16a2744c895) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45a839) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x20220430841) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x87)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xba56d236)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 2 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1ac3184b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e2844f897) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x79072)) (.fork (leaf 0x1e62ec59893) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e639c728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1b633c6588b)) (.fork (leaf 0x108a0f) (leaf 0x122894))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422744c821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x15a29416825)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1ee3cc738e3)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2744888d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1c234466891)) (.fork (leaf 0xee1cc33837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea39471865)) (.fork (leaf 0x1422644a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x124898))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10615f) (leaf 0xda1ac32863)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc2f83f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c460881)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c53867)) (.fork (leaf 0x1422744a81d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xb8569236)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 2 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x15626c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21d432855) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722a453889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da374668c5)) (.fork (leaf 0xf61d439853) (leaf 0x123896))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x340580a012223846010) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45b899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea35469855)) (.fork (leaf 0x104a07) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c456891) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c718a7)) (.fork (leaf 0x17627c4d81b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xb4561234)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 1 2 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3382f) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63746d89b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43a869) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15a2ac4682d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1be36c678cb)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19e31c4784f)) (.fork (leaf 0xe618c29833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b235c69897)) (.fork (leaf 0x14624c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x5702e)) (.fork (leaf 0x1762dc598a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xbd5732e4)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca334648c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d897) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c63897)) (.fork (leaf 0x19224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x73066)) (.fork (leaf 0x1e62dc59833) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x10613d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023846c8d1)) (.fork (leaf 0x16e2644b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd619431843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x12223c46889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1762744d88b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1d239c728e3)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae33c63847)) (.fork (leaf 0xda1ac3282d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb215429845) (leaf 0x19222424809)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22c454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1da39471865)) (.fork (leaf 0x1722644b889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61dc39853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45a899) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021fc3d85f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e478881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x17a2744d895) (leaf 0x139842))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11b806)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15623c45883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2d452895) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c66851)) (.fork (leaf 0x1ea1d439865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15229c52889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639471863)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619430))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da374688cd)) (.fork (leaf 0xf61dc3a873) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0x105603262))) (.fork (.fork (leaf 0x102159) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722dc5a839) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea354698c5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822c456891) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb355f2bc)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3345686d)) (.fork (leaf 0x14227c4e821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43b869) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11562326a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61ec39853) (leaf 0x12581a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2f45d83b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x14622c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x4f01e)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xbc5712e0)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca33462845)) (.fork (leaf 0xde1ac3184b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4781f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2e45a895) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21d439865) (leaf 0x12689c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3945a875)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134838))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c436869) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xde19c17827)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e635c69853)) (.fork (leaf 0xf61cc3583b) (leaf 0x129822))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62744d81b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb155b2b4)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d232463889)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e899) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc53897) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233448851)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762b45588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b22644a889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1ea3946a8c5)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61dc39853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45a899) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd214424809) (leaf 0x85)) (.fork (leaf 0x1762d4598a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee39c53867)) (.fork (leaf 0x1422744681d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xb956b236)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x18620c21803)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d432855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a452889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce38c51863)) (.fork (leaf 0x114197) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c629451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba3546689d)) (.fork (leaf 0x16625449883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xea1942a845)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021f43d83d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c456831) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xb5563234)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 1 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1822844f891) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f636c6989b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e29c4b837) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635469853)) (.fork (leaf 0x1021e434839) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622b44682d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1ba36c6a8d3)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235c63897)) (.fork (leaf 0x18628c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x5b036)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11d80a)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eec4a445a992da250a2d3c63f0b4b190458b45a3960a201c50289bc8b3f047457b457d9bce00046f4457999ba1a0466f45698e9e1d443a987550a1222ac4568b168acb074457d455f85322bea2abc08d011115466248c4b0a9f15e457e454b999e143c668454799da33bc0bfcafb02fd149666e8b4b19bd148667d851319f903562e680d51601041e65d8cb9191a2d1464740f9994603e4652400b801632d46518ca50a3a002c2ac855d196a041c6318c73190a002c2ae854d196a041c65b8c9b193a32346478c8118e21594630451d98ee2d0c63c4107994a328c62c8b3918b5002e2b481070aba31d42ac8c670aae315c2a98c470a4a14842a3854b0a9e14740058fab1f522f5a005c00b17c9147628e8bf28a9f153c5fe454b8a96302a2a3c547183514862908c2a8a4b154461c41078aba15642a685530aaa32246458c7718f231cc6318c6518b2316c6298c411866041c2a48525182630546078c03054a3002083cc23183a307c083855e8ad315742ac854d193e32846468c8f0ac632146398c650acb31446248b351895158e6478c8d18ee2cfc63c45618ac22ffc2858c008ac31494601455f8c2a2bda2aecc690a2231aa2acc54d0aae31522a6c5590aba15342a48525184a309c60f8c13182a303c601828f180115762aa8c348ab3154c62145578aae15542a88c368aaf154c6224555985a000c61745539876143461e45518a42153461445218a8e148460c45478a96151c604454b8a9e152c5fd454f8a9e15447d48fa717a915460058be28a9f14745f8454d8a42152460b45218a8e148460345478a96151c5fc454b8a9615347d38fa517a515360058be08a9714745f745498a42149460245218a8e14845fb45478a8e15247d28fa317a115260058bde8a8f14745f645258a422fd429285471f423e7c5e6454780162f6a292c51d17d1148629085251f463e845e7452580162f72290cbeb0a3b2bc45f3400b95da2f62004c00916f2002a28dc00916ee002a28cc00916ea002a28bc00916e6002a28ac00916d2002a003c00916ba002a002c005164e001a289c005164a001a288c0051646001a001c0051642001a000c001163e000a287c001163a000a286c0011636000a285c0011632000a284caf315de2c4a283caf115da2c42282caef15e62c3a281caed15e22c32280c00b15d6002227fc00b15d2002227ec00b15ce002227dc00b15ca002227cc00b15c6002227bc00b15c2002227acadd001513ce56b800a89e32afc00544ef957a002a275cabb001513a6526800a89cf292c00544e59492002a270c9870015137e4c2800a89b720ec00344cb9072001a260c837000d12fe41a8006897b20cc00344bb9062001a25cc82f000d12de4168006893320ac00344699052001a22ec7f5000511563f8800288a71fbc00144518fda000a227c7e9000511363f2800a885b1f8c005441f8fc2002a207c7df0015102e3ee800a88131aa400344058d4e001a1ffc6a5000d0fe63518006878f1a8400343c58d3e001a1dec69d000d0dee34d800686f31a6400343778d2e001a1bac66900050dce333800286e3198c001436f8cc2000a1b4c65f00050d9e32d800286af16d400343558b66001a19bc5b1000d0cb62d78006864b16b400343178b56001a188c5a9000d0c1e2d3800685e3169400342ef8b46001a176c56300050bae2ac800685d3155c00342e78aaa001a172c553000d0b0e2a880068583153c00342bf8a9a001a15ec54b000d0aee2a480068573151c00342b78a36000a15ac51700050ace28a80028563144c00142a58a22000a147c50f000509d6003850b000909be0038509000909660038507000908fe0038505000908ce0038503000908be00184ff000108b600184fd000108a600184fb0001088e00184f90001087600184f70001086600184f50001085e00484f30015085600484f10015084e00484ef0015083e2758008841b13a4004420989ce0022103c4e50011081626f800883e7130400441d3897a00220e0c4bb0011067625b800883371154004419988a600220cbc45100110656227800883271134004419186f200220c7c377001106361b8800883170dbc004418985e200120c3c2ed00090616175800483070ba4002418185ce00120bec2e50009059e161800082c70b04000414f857e00020a6c2bd0001052e15d800082930ae40004115856e0022088c2b500110436159800881c30ac400440bf833a001205ec19b000902ee0cc80048173065c00240b7832a001205ac193000902ce0c880048163063c00240af831a0012056c18b000902a60a78000814b052c00040a38292000204ac0bf0009024e05e8004810f02ec002408581720012041c0b70009020605a800480ff02cc002407d8162001203dc0af000901e6056800480eb021c0004073810a0002038c083000101be040800080db01f4000406b80f20002034c0750009019e0398004809b01c4002404780de0012021c06d000900d60358004806701a4002403180ce0012017c035000100b60198000805700bc0004029805a0002013c02b000100960028029000d008e0028027000d00860028025000d007e0028023000d00760028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x12da45bc8a115fe1bfc01c8af500762be43db8afb0556011c013802915ee048c1548299044d22d657f8af91052083c3a448b38d5a22c633a866a88272c242098b6b082d1fd658484390fe922b62098b0885df0bbc18b86268a2f3d5428b8f56855b256415648ab96aa09923bfc77f16111dce1888772914301340138882913f2c0414987dc913b0e14245489b9082252a44ccf251e4e285450b8508906720cc584488395f605ec0eb843b161121fe57b88778542048a43ac12315ed16662df8af6823b2bdc59b811c813b02742cc8af6907739ec748470592da1c12415cee90a2a3baa087cf77021d0aae1558b088e972bdc14c811c85570aac585803915ea1d2c26884cf160225642e5884112da251a3a5c02b15f60aac585843b0722104a1b5cb6709110d963a58afe86c70e1424142ab8052009c01c804d008e00ec00d82ab06c62bec14e8afb03b61a345a7436386c600a401c801b004e011c01d897b05550d8e58480390a16000c0148027009a011c01d801b05562bec2cc870510660a4c43a42ad8b7e21044a542ab95f62be457a8af7023a2cdc14c82a915fe2c0437f87b7044f2c042e58acd0f4508362e58acd1082251a089c82b1f01043e4158f7e814f13542df8948814320ec581401b821e08340268027003221dc58581130b32003405080a700360ab41b58b0915f608244c08113099e2c041b183651072110410b87d503ae089c15548799406280458b429d8faa0a7458048779612043c106803915ea0134013881510e921c624a848a90bf12fc265885e8fe30b343f8480f8bce17a431347f586fa104a3f8c80f16090f1657c86c7078a1b123f0c87115f108361068b088eef0cb43bb420f87fe0f1c361420d805600ec57c8027009a00e457a810f0226003400c85990142029c00d836b0fe22c2c3f0895913022bec01e820d10f20a743fa8877021e044c2cc8981041a003400c80a1014e006c1b5820f06c51dde3bb850890f326040898599160216f43ea862110ee083c1b1487790f221cc431482990522be2106c027009a043c089800d0032166405080a700360dac4c0868d107208341b147f18a16260457d8599106621d4149829d0fe205fc0eb843a90eb16644198afb16021f5438081d7087520c655288308b7316e42b34871880a0fe436142cf96be2c1440782ce821f2bdc087804d004e2bec0ed868d169d1dde3bb84c110bd21ae2e58acd129120ee19f8b5f06811dde196877690732bec220868c906f3c941f18f26906b3dac24f8f6c90672bec346843a90632094485482f90c22edc42f482d92522c5a415cf7b0a323df23c8c8450ff61fe2382caff15521e4448884b70e091a963528af48feb1fd457b47f195fe2aa43f8482986ee0de4361481589aa256442087e4901319e436183ff0e451ff638587090a091fde4498a2b10c51fd63108b8d0c451fce5518b168e0b1c0c34d874706f60d5c28447038e0a1c0c28247d38fa62bd23f8c74112161c14381881d0a091c060bf82270e011fbe420870c8fdb209444547eb92da244a3eecb0103f2098a1b3c3670d891a964ac87dd0f6e1a920edc1db15f51fa657f874b174e1d0a3f2c5bf0fc725dc4a347e1945e28dc582838508291f7e4488893162d1f765808af504ce167c3e287d38bf62e342fc4791903a242a3c7c3550a111c063808afe8f070edc5af83b88eff28dc3518b6d08291dde25e85088ee7136c284476982f610ec0ee476591062edc440476395ea1edc35246a3945e28dc3518b048ebb2be4361886307fe193a39cc80b14f626e2399c26716011cb6400886084c7098c58047178e0a17142b3470d92da25322cdcaff0dfe2a9c3a044c38a32130a04ec09d0b362bfa135cb01053209aa380c6ff0d351ac61358b008d53121458546a78a320d4426146a595ea25642e585fa813f2bfc2cd809e8d470df420c46a18a12193c40b88888af702442bd8b028d3f2c141d983bb01720f7c283469d95f605ec21d8564896f242c25b89108d372bfc55487408d3305ec1e646979042242a34ac26b16b2099a348c913176a2442347ca3d0d1b075457d466f958629e451a8ad88cd300245638a3b153e2b7a333cb0b14ee2a4c32d466595fa2244449871b0e4629e453b8b170ece198e3b2864e8cc31eec3df8b168cbf22145d988888cbb29fc541833a8cb72c2c53546519332266c282464f912a223c284464b9602133c10082628c9314b444a88648c8f12ac24044af895e2adc57f46459232246c28444ad895612b43a346418af615dc57a80f30c7f049c094850687170e2c4cb8b048c3b026c30ccaa915fd185e19183210a0518567ce8fac8afb15f46f946138afa37c2308c57d1bdd183e2be8dec8c1b15f46f545218a42341a305c5211a0918262908d028c0b148468046038a4233fa2a3c54719f117fe2a38cf68bef151c67a45f58a8e33ca2f9c54719e1152e2a58cda8be3152c66c45ef8a96335a2f6c54b19a917562a58cd28b9b002c66545c78aba31ca2e1c55d18e116ee2ae8c6e8b6b157463645b38a9a31422a9c553188116c62a98c3e8aab155461945618aaa30c22a4cc230ac2152460a45af8ac230422d6caf30d1d1676579859c8aff2bbc2bf453f95e614fa170caf105c10b3e57682ce82cb2bb40b2416195da0582050caf10141027e578809e80932bb402445ab928a)) (q (ReplayFast.packedGroup 6 0x1d0457f464795ea03ac59d80e88c0f17643ce45e5909a250a29ec17b07a90196032853d15ed17361ae85aa8b87193c475850883b3076457d45b3852e1f3457d8af7088e018c2b2456382ee2bea2aeca7914ee2c5a2acc64716150aa657f85970d350a7e2948860852f0a5c14f82a915f50a7e3ea8af6852f2c0414b829f15fe1f6457b454d960209cc132454b8406080428145478b2e1882292c34d123a2c0a28fc50b0a3d02a6584841b082e00b4054452195fa1c8c5cc871e863f0f541e68183104e0b8207ccafd14fa19dc38d40a98152058c28140f595fe1a243a8874481af395c18f8e588017149449e85210a8e154c675854b0b8616cc005854d0ab215746658cb9199a31dc2b180f518f231dc65d8cb91892312c06b85e515e903d66288c6501f231e463b8cbb1972316462d80f50c0e2bda07ccc7318c231c46438c9b01f232c22d9c5b3190217340838c968b87173408385c3193632cc0058ccc927b342468945259a4e349449e8d150a4a345a49ec55319ce17fc30585f19a1234422a9c5f1127a16ec65985530b86327249eccc90b7632b46518ca5198e32ec5a38cb88b77154c64c8c970ac615562a48c7c8aa715242d98c828a9316ec49e893f0aa6155449c8548927f1544627493d91f2317a49cc93915ee307429e8c1e927330740328c1e926f37640038dda925f384c0028e14923f38844268e2292333b7c4b98edc8eef1ddc5828f4314623d023bbcf4108523d0a24bc4971eda23447b54497960a1ddc7b684971ed51dde3bb8b0a921b3e3428d8f8e8b8f3e540048f968b8716cc64385c711f2156463145b38b8624342a885b2921b23e4630455198922bf462585510af62bd2483ce05104e381a11ac23515fd241628288491285240e57e8a7d0cfe1c6a480c17303be076247dcafb03c6015c34648f998b2027462d48f59ca239947338e571cb2392c5b28e4283ab211c4ac852710c1074657d81d1015e0752417c52f12b220ba479c5110a0d23b658284b908d226da475c80510d1238643188690a5a11a428448dd892e294424548db8ea61d4432748d995fa19fc57e8a7d0f821c8246bc5730e4923563908afc91a719fc390473f82fe027439f82348edf3c941f48f268ecf1dac3b387de8e331c6457e476b8ed61dbc3274497892e23445824487890e2c2a363c6c715f123465478afc919f209448a46018c022bd2032c06515f523365828427070e0eca465cb0507020ed4464c3df07c2141a463c0cb019a140a45fc39f073a140a457c42308562c52441c8a9115e142243fc8ed160520d64dc8b048ee724543b9890a902b3c945048f26901f252c5ca894c859b127c16689b5076910a62148b088fd305743c142f985f210623e8cb0908362d8c20a46fd960a0f840ae83b888c72c0414c869488b7118c22d82628daf0f5c5a783d08cab25a44ba8b168ca7048c28480050c7d134656685df12850e2e1c588ac89372c0c1a8849b059a0ce2155ce7f11c23a02023c6530caa2c5a01ec6db0dae2c5a01dc6d90dbe2c5a01ccb010d5a1c243cf402995521a7457f401b807200f400d802916161fa4584402995ee006c585803d00762be401c8af5008e009c014850b15f60aac43f88b70242048c57f8b010fa21edc5848b0109a225642e589730f461bf44a347e995ea13444ac85bf12ee21044a346fd8dfa1bec3e2c8450a091dfe422894480372c2400d803d00722bd440a8b010b7a2b444ac85aa8eef3dac7b6883515022c0a3b0c75f0eb22c5a00dc029004e011c00d82ab0241006e01e803915ea2c2400d8981014e009c026803915ea00ec57c801b16021edc2de803d15a21c1457f88828e0b2c043e686ff0f45006e0148027008e00e457a803b15f2006c57d8af7024621fc45b82a915fe2c0437f87b7044d1a963db879e8bcf24b44938508814f2564053444395f61a3c221829d969a075a133c761162d00f6015803d16162bec46041179a86356201ec03b15f200ac3bf804d0076011c014802700722bd401e82ab022e1ddc4418aff02420a742cb8266853b00f40148039022e013401d8047004e0aac4418aff02422be435287d90e09099e57f8afb15f2099c414820f0fd20a7441942678f6e1f14580826705321f642f347778052009c02382ab022e048401c8af500762be4026803d0006220c57f87770f6e1f1458082670fb21c122f4c58b0e8d179e2f485e7101e1f4e5c0862a8e0b2bfc0148027008e0aac08b81210006142c2cb87048eef2bd44ac87d30eee165c554897b122104860908af6822f045c0158b0b15f62c2445f48c596120e4421c88ac918723d4581487186fe21c2460cb09117f0e4445ec43b115922ee48a8b8b122522e63fd85090b1e242a450c5c512951fce54b87f28e0f2bd419b83250bf108364ac820c84cb0994580411780762be4015877f1142013401d80470052009c01c803d05562bec001850b022e2c0438388b690672bec0ed8b4f0d191c1e57c8af50e0e1ef457e470795fe165c5548afb106620a410787e90e8a0a74383826290672604419420f841e2be2419caff0b2e20cc3ec88b886cf0dbc1b348b995fe2aa425b89111216142440e83570e061d1a45bcaf70532048a08bc8a115fe1bfc01c8af500762be43db804d007a000c0138aa9116e26042de87cd0b2e22d43a0817f03b6045c313862f0a12) (q (ReplayFast.packedGroup 6 0x28a67298e6a944f39547354a1f8c1238fa2becdb70af928666dc857c942f36346d04a159b163682509cd8d1b45283e6b08d748017002c6a84a0d8016353a505cca90be51526505854918fd282e63d8c948b8f3e142e3460b9f06171a2ffcf851f1117c67c18f888a3b147469c45af8a3a34da005c51d001634ea2a9c5af1a3d147650585f10c1617fc28e855319d1282e2d78d22941316bc69045c79f0e171a089cf790225125e7b4849694073d9c24b497f9eca25fa500cf6312fd145e79f851693fb3cf428b49399e7624e248ccf39127123e679b88f88c273b6c30946119db21842415ced710562464771482b90563bba4fdcead13f33a5c4fbce8313eb39c44f9ce5b126f3914497c9071c61182670186088c0b380430245f79bfe17da48fcdfb0be9241e306891f125e37e44838e08925f24bc70b491f923e38922becdc90af917b66e385ec8b6b37142da48eb9b8216c2306c9f10c1a24dc6df88eb1b9d24de49b8ddc93e336a44f3cd9313c335f44eccd6713af355c4e9cd41138f34b4301c5d51a3117ce65f85608bab24344e386030be6338465e85d4938f3424685490d994e1dde63d8c908aa3303c2a84615981a15422e3c6150b8e24347c945c78b8e3e6a30ac6150eee24347c847778b8e3e6228bc5171ea61ddc7a445178a2e3d7249cc9391ea21ddc7a349398a2e3d6a47cc8f91e9e1ddc7a248f98a2e3d62309c61312323b9a309c82b1de5184630889191dc918464158ef08c1f183c48c8ee08c1f20ac77646098c12183c4838e108c1f24bc70f4609923e38b2302c6050c12241c7074609925e3872302c91f1c5517de2fb8605120e3832302c92f1c3517de48f8e288beb17d42fb89071c1517de4978e188beb247c713457d8afa17d44758dd68beb24dc6f245ed8c2617b44758dd48bdb24dc6f145b58c2216d44758dd28b6b24dc6f045b18c1e16c44758dd08b6324dc6ef45af8b5e182428e8ce50bed16be6848d0e8ac3158430285f50bda338a2b0cd091a1915462da88f90aa216c42b085af12711a0e3418afc8a6314c40228af491733d2c21e8f4c8ca7165c57b809d0b1e194a227c44f11710546287817502a11fe60008849103e1fe21c1c50f0706055c0a840898a1a030c04d8088913b2c2c24a889c9163143c45847e9960a0f843f4479180021e4242fcaa515522aac34c8afe8e2f143438b4723961629f44c98a688a6b12fc265853510bd048e57b8067006a048a390c94517262532245cafd0e462e14390419f8a260f840b981df02ba067a242cb0b09162d64242436786ce2be208ec11d02410bbe1778af68f071e0c58240c18a220302244c489161512062408b0a938b122c58547498e922bfa3a2c74515fd1c7e38f8afc8e3b1c7457e47e78e462bf23a3c74715fd1d0e3a18afe800f001c3f346cd8d9a2be219dc33b160526ee00087f892eb26ec58245198a322b0241ec0051079138e28d84e281df03bc57a45fb8bf62bd22fcc5f915e917f62fe8af48f471e8c580479f8f3e2c022dbc5110b6d23be4778b028cd325d4334459d813a16722d6c17f0b590b1600082c491e323c4581455b8006156a4c4c51513110ece1d98b049383143c0a8433986722c0a19ec33d16050cfe19f8b0286870d0c581434186822c0a355c5130d5526fe286808881d303a457a40f381e62bd2075c0eb15e903b60768af481e303c457a40378a1600da0ebc1d715f50bce00282f287770eec58243b7876e2c121dac3b516090ee61dc8b048393072457c41c383862be24dec00300ed07160e28af8838f071c57c441b88362c2220ac4151611106620c8b08882f105c584466b8a1e19aa11cc23915fd08ee11d8afe846f08dc57f423d847a2bfa20ec41d161126e64de8b04936f26fc58246c98d922be2361c6c315f11b2e3658af88d8b1b1457c49b393822c124d8c51b15b1267e5358b0a933b002456f499794ce2c2a3d2c7a516011c6e38d8afc932326dc582497394e22c2a3d3ca6d16151e865348b0a8237046c57b411982322bda241c483161509a61348b008d2b1a5458046278c4e2bda2b3c50d0acd18ae3158af68c43188457b46298c522bda311c62315ed1e763d38b008c4b189457b45ef8f422c022aac79d160113b600484ec87cb0f941f58b148a6b2ee44324045808a14d457c451d8bde14746618cc5197632e408389730a3a330c0838cb91976331431b8af7194a32a4649855518ee035463c497395ea04bc57b8ca31952324c2aa85bb98ee177463c451d92e616ec6528ca30a3a16ec651899712e626442aa8c9518f616d447c85510b62158449c85af181a2cac60749978b76328c4b98af5191e324c4c885548a3b3234649851d0aa9264663b80c918f1261e75485e71d5500e658087b70071261617a82f70a05260e57d81750ac926064a18bb912911796584841b08322b4c2f247398e722c123b4c97710822222034c3890a05010e03480430ed1047e08f8af6927324e461045bb8b7632b224bc4971ee125fe24b8f6e92e716ec65745518aa2313247cc8f918b925a657e857512cf2bf43a9871e92c7363c3ab8d9092ab2bf43a886790e45250657e8aff0ea21c8c1bb8748923b3aa448e8eaa8eff25643bf8945108e141249fc84d128924f6002850691d7373414b8dca8fb336746cf8d8f1b22360c5ad8d7a8fab395c44b8e588e83) (ReplayFast.packedGroup 6 0x28de44a8a3686330c642834bfb895612325fcc42116292fde580829304c52d8e4858b63122a0c442844bf595522fce2cb890a97e33c7c5358b4117df3cb441b4bed9e323ca25f5cd3d03e234fa5f4c17f0e912f9e6958906972f05cc1ea45e995fa1d4c2ba856195fa1c745cb871e8a932bfc32788db0bd1041e2a481070ac12df61398b7d15f92f9630a80450aa12f8e71b8e4a97c334f436a8d3e97bf3c945128f2697bb34f40f38d3e83932be42838a810082072259ccb3915fd26264c48b1697b7142c2814b6187a22d841ea4bd995f219e436a86ca97af246c2c6891095db3c1c78c42d19606203457682d097ab17c43054bd39aca35b25e8c12915ed2f3e14c8732979b1d1c1bd8740978b2bf433c87bb11a921fe461832d10fd2f0e3ff89ba978307d40fb8502910b22145d88886946f14b451b8b24977f2c041398732977b2bf43a88b78976f3c5441b8a631e3a3cb45a04bb59bea1fc46fb4bb39da225847694baf9bea20346fb4b398b1e24441ab874687bb0f7459c4ba7922a0c444854ba19016270a5cdcd8f0eda36425c9c27704e22c52336c66d0cd52dce3a78b72900b201443484c111852e365bf8866970b19f450389908eb32bfc3a8875896fb19fc57c4b7b84e62be413c88d315f92de657e827904e6235433c8af8828732ec65c813d0286141a5bbc66b0a090fe61fc88d496eb2bdc14c811896e71d5458b49bf9d423ada045c08b137d2db675b8ec896d716542824b6996020a6413142df85be0b125b3c2c10572188a5b1c817122a13044454b4f969e19144884b5f852a1f720c9c19316292d763278509102e222a5a7cb8b0b1e2c4a5a6c80710c92d2e36282c30d952d1e7858b459e3a3cb25a1c5250a0d2d065368919022628042f8810f0c152cfe1f2850688c7118c5804b3987b62c52174c2bf05d2188a231c27308c52cd63a98508965735b46c14b278dba1b0a592c86317562192591cb09087622b2590c4db12251e3e57b8597122212dc3c78626892312444e24b1f8ea61d1a58ec57511ed2c6e33c871a886f0f6c21b83d496331d4c2c7874696271914284881712292c462b68566961f20d41fc89b28a47148c28f462b88120ef43a446258c562e243124b0d95f219e42458751113e2bfa583c80b05cb2184172886895e714ac318860095e32c2421387d095df2b9c5844aeb8a5e28bc4304ae98b26159a2fdcaf512be14bc57a85770f7a17ea573c44111592a4628484cb0976264224fca91093e2c0a35ecb030aea1af2572c71b064a2352571cb0515462b0255ccab915fd086e10d821f0ac92b863d78ad70f512b7e21e844111012b7617386c2847708e45a6823a8ebf19f451289908eb31a243a441c995f2070c5a481c8828f193c3af8758828b051c0a28b1495b715545ce87a295b3230457d4ad78d5e1ab42824ad58a52147a568c17713810cde5818571151a1af2183c307066e189a564cb05151a202c4ba48b18d5a22c235ecb0310161af240cc5090c9e20644454ac1960a26cc4db88070cfa142225fc9b7097e20d255fc67d0e3915fe58180910afd2af64c6898f0a092aee40089ba9573162c3a98ab586ca2e6c3a34387931a0e1a556c49f092a1e9a555c04d00ce03c2551ca05140e142254fc39706fa0e445828a7d0f410246048854f8a9e2bd2401c29705261e8a14ecafb053a1a321c3c8030ff101a61c3806890e321c45854a9b82ba071a54bc1ff03fa140a549c7c90f561e8a547c27304fe1e8a541c17513810e661cd83990a052a060ef81e30a0d29c624a848c91a30a4c139826c893f234424f8b048ba317442b3496186ba25845814a6f9326265428247bf8dd62bf23acc7df0eb2193a360c993103a26ea35ecb0312a621fa337c6c10d7a1e9228dc9570a361efc3374a0b95ea03cc59980ec93f7023c07749f99e0a3c6a4fbcf051e2d183e77c8ed50c1d27d67578ec093e73a1474f49f19d0a3a624f3ce5d1ce516c62d88e4693c338cc723491f9c663932475c8eb123d27666ca8daa93af36546d849d38c0635fa4e3cd691afd24de6b48d8486070c0c6ac45d58baa34d2497cd1b1a6924362ea8d2e920f346c69748b38fb627ec76147db8eee27e475847778e0227dc74d47018e0227d474347018c1a27cc73a460d8bea24dc72f45f58b6224bc72445b18e0216c42fa860d1bf91c064838e348b631b8c2d889f11b851b8e35189e71b591a8e34989e11b2d1a4e30189d91b01180e30189d71ad5180e18189d31ab50c0e2f989c71a8901de00e801f00062bdc31f805902420c0c03b45f38baa180c69845578a1a004c30b85568bab145c2ea8d1c8b731a8c58445a18ada143437c85930b71160e28789950e1222ca2c0c09d052e1c022a2c7db0b4113663ed8544896b2ae4349444b9572160a1b6cad50dc50abe56a858082db0abc0b6404f855e013a16ac36d05a902ae1b680aa82d7112c0b542fd88960bf20b4c4b502d10b4e26c82d2850b1364142404b89b2012a2a4c549141515862a48ca90ac2243466045178a9217cc3bb8caa892f145c24b49fd93fa125a501c517140529b64fe8a0294d73c8c7994a699e423cca533cf231e61298e7908f3094c33bfc7884a5f9dfe3c3a52ccecd0c25294e7538ebc949f3a9475e4a4d9d4e3aea525cea51d75292673d8e92948f39f47484a439ca639a251ace551cd1)))) (q (q (ReplayFast.packedGroup 6 0x322c14b823d046a1dc404e8c9087a325b458088410006143c4c084d1101e178428283d1103a202448a8a57078e179a404cafd15f220744dd891510ba20242f34c7d920631f44818b0515fa05540518681074a141c38d83d5069a29444b688ce98fb27041da818918f9324e3d885e3033632120acc09102b2270457d81769923206c4874c8b96021e8c2ec8afb15ee322602b8c8785421592640cad70f4931f6059850698ab176457b40e1866602442678b0115a6117c239846b08f231fc62a847301c2133c5808ad318fe0cc41998091098a132422f847308f221342088afd19022bd42d485e30bb217842ef8af70252321463e8903160a0ecc1dd80a302ae0164026803103ad038620c80e098ab321c5808c7f18aa2bf2643caf9141a240c58283b307760554632476395ea14bc3b14c5582a62f464e0817715f50f465548c5482a7054c05181570a0e2c140c0818914fa0f44408c98b05fb2a9453942fb8f460a5c0ed419b8b9617645e88af4833320443c840e195f610ea02cc1d315ea2bdc094884d002e003c0098a0b0336038414182fb0512066402c42fb909a005c0078283162a0a240c7805881c303840ec405985fa26f402c82fa8337074c01a819b02222c54141818b0516047409080ab013d31f657e833301222be40ac83b314fa29bc5398aa918ab315457f415995fa05640ab8c7c990b2bd43d787b515f201040764c8395f21e8c57d829703c6071405181d899032c042e58959128931fe3798afc98fb1c6c53e8b0498f72be40af81c498eb1ebc3da81c28d0706040c483bb13160f5a03dc59f00f604620afc15f0d062c12064c0c90bba2bda639caa514e531c63ea8e6085cb21a417284c10a112ba62e98ae898df12cc3d343eb8c7e0fac6334c6d8dda07ec57f4c6b954e265a040c0eb010203b2634c84112b2251a633c12b025a2c52632c1890a0d0d8e585849506c5318e26a84cf0f410d761ae8841101d318608385171836328a62fc9770bb2250a62ec95b12fa25325f8c11101c21a3259fcafb02e6077c0eb40af879a0f5c0578b3e976f1e945ca879c968329bc55d48438fe2210c4dd4551968215445f84b41960a154478f8a6b187e2d022a9c5791a562bec57c8d1717ba154c6998d4694b315445db49fd8aa22d024b2c55113f918564b28a588c1f18544b2860e91f3154447c482b92ca20aa504c579141123ae5d788ea8bef2ebc2fb46a38af214cc3518db08c0b2ebc3024a1f975e287a2d7c5790b5d316e2bc85528bab14cc2bc85d48a3b15e428e47018a662ebc2bc87011d3117d62bc8baf0a6617d22d8c5330af22ebc2d849d38af214cc4e946938af214cc34947778a662ebc2bc87768c1b14cc2bc8baf0c1a39ca486c5330af22432371c5790a661b8a62cc5330af21a8c6d543038af214cc18145f38af214cc2f945178af214cc28b41078af214cc08346038af214cc3018d84941f002c5074a6d8aa229b224bc551092d280e2a88a029273154449c49198aa22462530c61514c1297e30a8a5e8c232594308461392ca3b3c3094c578c2a3bea406c6151df91fc640687f1160531560bc89c098a7174c4a14c51960a141c46482cb0769313e0bd823c989b1f646b18d6c8ee31dc43b6850898972bf43728bc38ea6148251eca3d11592eae0788b2901dd23c640f8bc291df23bc5d588f0989310ec0bb8564988f2c2422088ac8af715ec57e4c4596161bfc554899698871bfc57f4637997618dc65c4c4196020a4c1344c3f9e5a3cbc40a8f151e3130f67928a251e4d30ee29985791a560c0a61ccb0104e61ac24a7c96d129d30de4238953128930d657d8293186705ec0ec4c318dd61bcc57f81fb185f0a4c3584c2d9c9638bc71b4c2b9a7a2f7436c8af89853154478f8bef14d6280c48c8c2582262f96500810f184d2ed63a18b9f0e81210e41f88430a091bb63768afc97671d4c2c58744941b1ebc57e400b8af228345d98d29117230940054bb38b5e002a45ccbdd1a2918565848ef5072e3bda2bcccdd0c2a337466f88b90af22bf245cc15f15f11856582868319bd154645c8b088a6715445f28af50a6618525d7cbaf176a2c0a4b2ced31da22ecc4b28af4984f3e2c2e34c258aa614722c8c5d30b22159a611cb01018e0a645df4c2188720f32489c27916fa1c6a24cc4990982244a02ac055003600da512ca251446142260fc35906b62c5254dc1df153530764ad872088c72c0406384628ebf1d7c5824c1b997604bc65c4c1995ea0f841ef88c90c7e006c5054c1780ba25dc57b4c15900220d2609c5d30bae1412402c8051605304606e80d906752c6658c8afe80bf017c5904469897a11a448a4c0f95522adc4e24b838982126448a4b21807e00da173c2bd05ce188a58fc95b12952bce33986c48577189c15d8620897312e459044cb960a14245608807099621a2318caf50c6214ac57985fd970617f231acaff0b162c7a319c6330c6a2c5a579caf315e930366058b83157d014e00d8053006d2afe57e8751157d302e57e87510cfa2352518ca3108522c12604c2c9180512ee43184bb10c1301e57d806115f6111c0bd8564980b1f0c39943c78e360f1c38f4b1b95fa1ef458d4c0385ba0b12600c18906a6141a31dc7570ac118e631d8639162d2ffe58082730e652d363278b4d0a112ff63278509100e21a25c6cb8d10d1) (ReplayFast.packedGroup 6 0x13540d34619920225b44a6895b0102208c30c8afc90472bd457d85071502010441188328103256c4a98080904700cc076408196062bd4040808f007e2eac0498823014124064808afa8c332c141ef86191969208e0a780750a0509ae5378b0516120e5c57d8b0103460dc41ba843b084e106c26a8419104629bc5828b09072e2c0412d8273187209ac14b829305522bda411caf5109a069a12dcb090876109c20d84d5083221340dc8af50192031c4a181cb92ee2bda0dcc5cf1045069e2d48b8f0e19068e5848b010ca22bec21d839714de2c14213841b09aa106442685050002115454d825b196206e457a8cb314de2c14584839715f610ec2138419109a106c26a81b915ea1c844ad825b099a131c129824b034e072c4b881a2996730e41498aff12e22fd2658ca6f0ca22c241cb8afb08762c0458284270832106c26384d5099a141400084551536096c57b829911f632c457a8c3912da068a0e5c04103c6072a0dcc5bf12ee250a0d1caf504e62134582894d12b6068c46481a70f06254c58141a782ae06e40d380eb106601b4016850299632c2457d843b16020e5c5378b05084e106c26a8419109a25b4657c94d171e250a12dcb090876109c20d84d508322134017825b19662bd42e7894312ee2bdc0688cb095372c245808afb08762c14213841b099a13542638419109a25b4582842715f610ec4a68943171e2bd406482731536068c0e48619195e254c5814cb19962140a65ac7a714fe127c58182cb077532ce463825b1963055c56841a392b6254c5818af504e62c140478081175604ec093813915ee0f743c181a3186a32c230cccb309661862659ccad02f61862658cbf515fd32be58281c905960f7c1dd8afd18622ab2656c3cd03060f52655cb050cf620d2654cafd0ea21582653caff05762f343c745b38b2a159a2b1c5630b650f96095812d07ca18fa650c5d919052fe62128bf88fb3367c3ec8d791b05327e1348b3d04c507ee0fc81fb132d320e4b88980977725f44c04b3b87de2c52516cd8f0ee236424d8caf904e6070a17ec65105f91a063d98a0a82bf057c3408af88f67030c06285028c833adc7968ec91e3a18442f1c80d1e1511ce220856488bb1ecc51689b087d710ec1e6409f88760f5202cc4cf16022b4c22e8c8300b2133c5808ad3098a132422f847308d611e423b809f07d511765808af50b9631f45dd8980886f17842ef850487d72b4457d428b96060b2c599411b82322cec08d415b813a242a0aac95b12a60cfa055cb010bc2305204fca6514ae143c5808c9f0bc617642f085df0a0a1944537845d160a056c2a78ca112a6203c4be8b0115fa055c57c87af02aa2bdc051801315f610ec21b83d50f6a23241ef83eb009a00d40f68b410c820484141828b0156027a650c33f12b61c320adcafd02ae056c57c87af0e35327e4b68980992f25b44854c8388ee01642678b010a1e320c2f085df0a0a117c64b8c98993b1bfc64dcaa914e53266424881d1375325e2f0850f0bbe14142e58af50fe21ffc5994c9192b60d0a641c96d190532264248c5e96672c0c1a18b330679320e2678b0115a62602352cb0115ae1a9263fc515162d30561118219182a2c02639c7cd0e8115ee4ad89448a9f15ec2a74c158f5e2b5c3cf4bd18de629fc5394b4199122bea341c6ff154e29ca02cc4cf160201645698b0312a61fba0acca7f0e35016602c815882df20844dd415995f610ea0a9c0f50a11038653e8a72812316a44b6884b120901660ac8091099e2c0456984c50992117c239846b08f2054c20c8afd01c2028c42685a916022be43d786f302de213428785cb0bc617642f085df15ee14143da86830a0e2f440d98059065e1db45a083ba81c327040704b3793261e4232ec8210cb908e657f823d166e08e2341c1850302062434183bb079a29f463947b595f6075c59681d882df2c040b789c11829054e20c884d02a62bf43da8b010de6028c0d38c7f19222b6a3dac9c101c1054e4268b0102a62bf463f89c101c1054e4268b01128a250c4ad897115ee256457a8afd0de6325c0a9804119061ed43234c979382038264ac29711f5324614b81d89917178c0cd8baa98ff1bcc2f0850f0bbe14140518157160a29f45378c73079a209c5a04c7d8b96208e4ac89448f23211455d465d90460f320acc091099e2c04569847308d611e423b840701c2056457c87910a1e270457e8b0118fa177c2f086810cba2c145198a7d07a119761d683a507aa2a943288a730cba256c3f74c7d8de62bf260ac15501722bf458283d50de629f44084bd1809a00c40eb48cf96020a5c1508c4315b520264b688ce8f2325b44c0476d9042208c1eb43d1960a14145378c148663256c4a9833a836f14143288821108a26ea0d9c5cb0bc62aaa0b7c16f15f5056619880e1138206cc0db8b0102b225b44c043319602054c07089c082a72bf4379815282b3172c2f1819b01e503860bb8afa8123133c5808ad308e611ac23c8331012231fc0ac80e116022bf4649896d130103865808c7f15fa054c5e8409181c2101c2678b0115a6117c239846b08f22c0457c8a0d066602445188c7f15fa240c5828c7d07a2028c34083a50e361f9c1ea8a5714a21e4457e89550eda2bfc11e829719151e4600185e70006202458087530a12206c3c8890f0e521654640480995fe)) (q (ReplayFast.packedGroup 6 0xcec042834282f305e41c145b599fe16d22f6ccff0c1115f667f8a131b1215f46ce8a1f1b66290c2f6883b0f82292c7278cbd1cca298c73c8ce913f923ae67f88ea9ad333fc2f64a1999fe28626b3ccff0af917d667f85f48b6333fc2d8460d99fe18326adcaa90dd6265a668cafd0aee33426accb010526098a6abcb6915f5124e24984e29aa32c042678b3c9a9f2bd40208a0a9a9b2c241c884189a972c241be8d45884e10621ecc17b07b1350e345817f07d62bea156c9770559291e5858a7f133d094e71b8e5111ea289c73c8a471d1a292c7508cbd1d6e298c667825313f931ee3398c7a9a832bdc0318b749a772c2c566899697a736743ec896317a534e657e88db091534de00188c88b87193c2e1852d164931061f883f30a0d0e5e1cb8b088ee31dc457e4b3d9602310459e8bf69a6b34f436e8d3e97372e6c57e48a39cae228c72c4d319b36358c4e34d2f9e023c1a202cb4b080a1b2a696c9531082203a18cc9711a4d035e72b8e5901ae0c62693cc130a0a211c4a54b7f8d9a2dfc365415f82be2bf20b3c16715f51ee64a98d0e8f5b1eb43dc8b169a4b2b3410e82190bc20242691c0050a11348661084391a3f02cc1eb4d1d94be241a68dc0b90775346621b89809a27164c31047fd959a1ff44084167829e059c23b8b228d072b343414d1182f60faa650cacd1941343e4b6889a9a1b05fc1f54d0b81322912684c6f70df21412441ce5711063962683c68b0cd534162eb8b0c9a07111c34c4d0195f60a4c34e4cff9b7a09fc6dd451d8a3a34ac6994cfd9e4a0f8c7934b7794de2dda67dcb050cfe202c321c991178e20d231ec63d0c86142267cc597194d33de2cb82ba99eb05f40c0834099e706240c3834099e3254c4ad8155030a0cea16cc2d905891a66255869899df1ecc2ab49b7960a25d45d689b68deb1bd457e4ced83ca078458a4ceb95fa29fc375856099a32bf453f87bd0dee33421c6c54b071a2702674ce8d185f3cb47508f1d1d6e333c2f14aaf9a2e24bc57c8d471a922f74694890691572c044558732933b2abc4ce4b5f96be2c021e3c3c70a112d6e57f8aa70dd61d6459a874892430a5c1498746905b24844164b218a522192586c9711285285e54285189427285c5098d8f1b22361c6bd8b5b1af106e61318ad103712bce5828a7d10692ade57e8a7d15c92a466178b0094c30ffc3cf4a5f95ee328c2dd810694672c8457c850b006e14140228af2901b2c3457e442988522c1230ac6151019184e309880c8bef184c52f45b58b6a17da2d7c5af1a95147628e8d4c901b203453048b3901a3c32304c60f175e14cc2bc88b28c0b18145d786091c811f0e3028e3c8f83181471d46119d9618422e0c0c90b822bda2eecab709662bfa2edc0c90bba2bda13fc5db15fa1f0c13f8af48bb72be43e08afc87ff03242ed8af685d72bf45828af90cfe28cc57286cb11aa0bac1ff8a9098d72bd409487b301e11bb658586ed18d523de4af88f6976f2edc5804c858f623212637c4ab18dd233e14c88ce993f2aa457f84b3189d2ece5d98afe80bf031402f48f1907e23c213cc27304f22df43624c0d981a2bf21c0c381181130163d88c04987f22f45844a9395262c0229ec4ab0a79155e006855698070bd46014b3b80ba30fa3b7cf251e4e1dbc59d4ad1993e2c021cac39515a123be4778b028b0f1ba42b585870acd2b6e56d8b0099cf1bbc33986ad0cd5174637885850ad61742167c2cf05a130ae6158d3e925f28244974717852e1f3434a456f8ade165438b49fb93f62bd2631cc63161133963d38ce389aa2c2208fcaf70132047a670c50f0a05330e3748cc2976b2ed457f4973852a2bfa219caa512e505b60b6843299bf29fc3d34cdd95521e9a66dc393072a140a66cc6f30f41335e162850299ab2c2c267848299a72b345e848f78aee23da433c52b10cd23de4058a8d11ed3346339871a8b9f2a9432d40cf9296203c39985cf019e2bd2601c3931805333e7648610999b018401b4ccb8cee19aa214c3b50776057c21486c497f707e45fd4cc98dd6326a663c0f1167a03a21c6c38d071e140a38ccafd0e321c6a662cafd0f8219fc38c89129983330457b4cc38ae216ca660c05d116d035606880d30a05032606480d515e932fe57b811f165a048265ec61514bd30fe0628b20965f30fc48e8b02948b2bdc08f8b2f10e9136626c8a4498af3acc415cc571d8a20aa50eca1d1e4d32de4a9893e996b34f401d8d3e99672bdc031874a847708ec57f4405880a142261fcea906a63aaa098c023004232ec65c814302622bd431b8af6984f2c147808f071e3e29ac5368113184e043c5008c3f123132c64b6898098c3000456b45ef8bde2e943cf4b6d9d422db43084be59cae225c72c4bab878a193a5b2ce5716ca39624fac9f50c1d2e7e7848f1f185229ac7808a6d13f2044c797891917c92e3e63e87c5908e1f125a3c06315f511ce2398afa89a7134c5698b00893f127c57e41b983722bd254dc5c50ada1ba42d9482397562bd238ccb9f0e3105061ee813b0282232230ccea918023aaa1bacaff1af2258c135cd831b31096e57a8c8f18c1094e4068b4684973cb448c41a383460dd42878b011612194457d843b072e29bc5828427083613542678419109a096c1358253049618645848afb08762c041cb8a6f160a109c20c884d0836) (q (ReplayFast.packedGroup 6 0xe3600b801307192866009801519dd181650c86049493359c3024a1f9432287a2ffcd67143d044e08985fe8be3044c2f847d38fa629226b4c7d31d1d357e3e98e8c8b5f16bc6af451d8a3a357a6aecdb51ad135266a48d5c88532d242144dd59c4e2c2a6a3cd471601181e3038b0092e71bcc4b94dd19baa2c0a5afc5db16bd322e1cb84d50835210e2e58c8b15e91dae116822f10850a0613f8280850709fc14145bd8b7a2c021c7c38f0ed5365e4c78dd098930ffc6cb48b198922bea37dc6fb131e1a2c458416182be0582170c82705c105960af81649b6302546d84a01808204a40f18057137923ae71c8a0111d5373e57b8c671b9e2c52719c8a7114a2dca718c68b18e518f665d8cb90c7a050a639caff0b2e31ca716c2d7058938ae31f859e98b331644754e299b4a36ba3d4c6e50f5138766cc89d698db3874636457d9d2a15f26f0ce951d391a8e74a8de08b6b1a8c2da4e27892a185c59a46e795fe1a2c37387449bdf3adc6f74e258b8a17242824e23856a14125a2ca63168923de32288f69c43045c49b4a019ac63162443c91911f22802207c60d0e89071e2078b16838b071c59481c48aa7154c6ae45498a92221a557caaf1ab9371e7318dc68b7b16f43e68d469c3f0a5c3d24d618bc6358270ec9d91b31386e57d8d2b17ba17d270cc82b0c26154270bcca5020d297e52f825b1846323270ac60d0e8d37fe65d8cb91bfe050a709cea91d652d2658283bb16920ed209bc29904d904d665c8135026d384655c87590a11383e24f89c481af144c06b49d992c635ea201c9d911d510067928f271132100c20088f28c7b001431e4e0d96022b4434a80cd0a95091e1508118848b363c6c88a2d048e091449e406d80da03aa303c7cd0c0d070e0f081c29c1722cc78e453f80ca14fa4eccdeb13b137463738dd09bf7345c57c8afb1a562f746fd4e099602231c2a64c7198e2371a703ce4b1c0104fe09f81409c0b3adc7448ccf1d3a184c62b85509b6736cc6b44e039e4a31047934d478dca1ec43d142539ec2094a2c8cd471ab915c62b885909c0339846e34dff8a2618f26fec953086e16aa6fdc907022d37e64be880e8e43254c39045918dd216426fbc689140e37d633e8df38ea21aaa6f8ca531d6e32f46f7cccf1bb137865318ea11bc137b608b8d6e9bd7045c4e3497f91f2043e4bf810e9bd338e47254de7938e36126f2c82b1c6e3acc7258e9d1bc739846e38e889bc319044fe4ddb8bc63d846ed4ddf9e0e3a7462b4daf9b5e16d26eec1171ade360a6edcf1d1e5a309648c8c24826f04dc58a46e38dc623aa6ecca630bc62d165a289fc9baf14ac4314dd5901629ec43f4dd39e4a370479341c384f6070a6e8c68b1995373e148859e8ed707f46aa46638ed6198a6e6c6790915372e3d78afc93cf27844f34dc98dce1ba428248ef923623ba08dc11b15ed370e6c78d951b2125ce58086f50dd625cc1314da185262bfa6a9c297047934be14b8ad08e332bf4546867f0e312d7e2e585bf16be2bda67fc9771295280624b897f1401305e344850897ab14442844baf8036370a2d8c5b113cd15263ac8548910f221c5c0888a973f2a346064599982e01742cc894a94b325b44a5448f9616123c25089c49403044c0878bd48fb72804087460f8b7e17b64b8894a84a739bc6d082528aa33684459855114b234ba2bccda1173d032673780c91aa617b2299ce6f0192354c67f860f175e14cc2bc87db1d8115f67378da10af9309e6d08c269aef36842a84c299b4230a261dcd53019230ea6b0cda114b127f66d089fc93cf39bc4f346a38192354c3514a499cde292241dce6f1075175606485d48e0339bc0648d5319fe1c022d8c0c91aa616c24e9c0c91aa6274a349c0c91aa61a4a3bbce6f1aa6032467f8776921b032448646e38192354c3714c598192354c62c43038192354c18145f3819217ca083c0c9020d045e6a981168c07354c0648602941f354c507400b9aa6002c6b08d7682273684089410f9b42043a6e3ce6f1ced357e6a98d5e9abb354c6ae47d39cde39e2313c7d30c4d37164bd853916b91d9e4bd853b1101198e3b386630fbd370e0288036966b2c2c4e28b57090518363a88b348383055c4e04193876e064c1d981c1076d17d66a98e6f019217d44f38da30c1930966d08a03184937066208511144936fe33b8af29b7b354c064890d022e22e41814dbb961226143fa4db9938e275e4eb85b49b6f210462f4cd9961629f466c4db1831202fc2834dad8066019c41943ab87560ebc19d4dab9b522bf26bac80b1ae936a65858cde9b472d947214da19ee617747ba4d9f9b121f626cbc29704ae1e8a1fcc40907f136563ab824715fd35560ab8a829aa7354c37a8d54989b2bfc6bd8d871899364e78c83c79d660f1a6c6c5e31e39362e424884b0a09195e09786569b0b27644754d3193e227d263ccd8f048a36425d4c6f517522c0426a8b3c98ef032457b8ca5183617ca2ddca31082d145e28289ba84b7032428b825a819331dc63c85bb01922bda636cd6f1b0634c237acc6d0dea2c026c0c7c11c9d35fe37786f10a09145e28b81070c6e32926becb09070a133c5784d759606254c4614cd5960231b466a4d6b960a141c165869e99d32bd40948d4e92cf16d46cc8dae8c1302ec28343c790563c1a1c1c967078d0d0e0ab83b2810b) (ReplayFast.packedGroup 6 0x3dc657f87cd17693dbe64980f89edb25643f7470b8e161c240484f3795f6110479b4f6b82aa1fba7b4cb050bc210dc2ef8a6f0cee25d27b3c6d715f53d962678e3b16010fe657283f90a113c5e78b8b0a9ec72b3458584d3159a2cd2453cafb0882018c4c148a59082170a2b4c8a7114a15a2719cafd0e3e38cc1c1413b95ea023c1ac813b01d13b065048afb1a5634cc760433d9ada31346c48bd280f301e403f833c9ebb07ac57d4f5b8a0a304c56a4f5982ee0702086c065021931b60b987b5017a0f4a301c25b141234cc2c88d6f0c0631b457e41c383862be27abc52f145e1b3a7aacb09072630fa433c89510cd23be34988ee9ea735ec62c4f5192f6163448b424795ee026c12341c5838a2be27a7c397070a267a7a6c05d0a05305e60b874c9e970b2c5404f4995ee329460d890c8b7310ec2dc475b8eb6051a7a3cb0906fa10ec20d4f459c5e39b27a1c81f1575337e1c883ea91f325c447c4beb9a7a34fc57d8beb19bd186e04e861b02313d0605680b50f69310e57b80631dfa04746214f3f95ee018c4678bbb0b3d3cf65858aa51a753cee37a8d590f7e2bfa79cc97d13013cde0f1805b05391c7657e8a7d0e393cce58082951782098a798c9590b96343a099caf711920f7402b82910266167a795c5ab129a3c8e4248436984b3c546124f21862e0c940034f1b95ee12bc2558aff0b2e1e3a5c8cb911609229e5b988a70ad11ea62ec87a89e2f12ac3544f1395ee01ec2cf81290c7e3c464648f0f85b60f5a786cb0b14f629bc3d04f0b8ffe2e321fac3f507f6319a782caf70c7e141c04b8a449dab3b541da80b5015a077268dcd1b07653b5605e80b303b9341e3288d0696eb2dd476a4eff97b21a3277ecaf700c632cc70f859e821b04342b24efb8e8a3a3625b860c8f6f1edc7464ecb852e3b2a01bc0c5006d3be603e8eec943b05c450e4ef782f62bfa3d4c7cd0f513bd602681dc9de7286c3194ef19076292a762c8b10f652e5e7628b968f1f0aec3c74eef873e3a42776ca8103b918ae02f8502881310245c5862a9dd72f8469a85089dd325c474d4ee78f66167a4c1c2a113053b9636c87b49dc721344a9880e9957202c53d8e7305ca14a45378caa9dc301fc2834b91951a2e4276fc59715fd3b7628888c89db71a2c6734cfb82ee22c4086c10d03ad2e465828a2f19f5188e3148b910c451ce65828a2f0cea265439c4ed9955200a41508afe99bb2c2c37f8cdc9daf05ec04f4cdf83d6141a1f4c3ef07d22c52169cb0b0de6337a0f4c1e916290b4616982d0830f061c0be8ed6853f211c14f4ed782f60f4a76ace1f02313b4e150869c9987177c6614ed192e217644c04bed9e2a20dc5f6441d94621072767ca3108313b3605980bd0f693b2e0bf85649d931ebc57e4ec78f5e2eda762c3e707da373a761caff05423a92760cbe71d7b22e42c84ebb8f8e1e92758cf3512313abe0b9809e974b05cc50ec1eb03b51d0e3a18745174a2bfa298ca1d1e49012629880488cf72c1433d8a0713710b4e16982e2897312e4284867b08093ab6582867b13220ef420487429d4f164c4854ea595fe12ac0bd8234989f2bfc2558c4e9d3f1ebc6bf879e9d37254c3e2894a84d735b41358dae97cf24bc5f38d488a8f1f342a34e998ca205ba715caf703a238aa74bc9530f8a37e2749c8271215342e57b81271a152d860b983e116c119b6343866c9d23110445646719ac635b43388afc91e326644784bcb8f4e2f2c3d0411f95ee049c08f4a6184c22982747c7b11d1b172c3cf4d999b323572743c129137916f6083825b194a16f46474e3195fe2acc7184e418f823902742c0650ec92ad655a8afe9d071f1c3a44e7d8b2e1d1a72cc84115fe1b9472c443d887a2c2273dcaf5191e31da0e4c01d0032007c0e44e799cca1f4a4fbce8b1d423a744fb4e779b0a258c57e4e7595fa274c4b18d849ce7202c4304e179c2e241a738c38515e139be0638bfe9cdb390c3ea89e681d70014306406b80d603aa735c8db0e8939a66d78e639ada0dd247cc5971221171e58586eb148d162e6bc88f915fd072e06381ca86cb162c1b241138226171a730c9111762243a72fc06515bd397604e8cbe9cb7152c09b464194c63a244fe8ea30c8132ee04780c093b3152c6d242538f82094a09ac135197523be4eb89d90b69230e2ba88ee90ff21fc17288c29cb325dc3e68ab90c9e206429c865e963b3acc3084137818e04da441c7c31c9d124e75a861081af035c441408983fe022213ec27d0925267648d8b1c92f32b2c4bc899c97172e2c1b24cb9957a1e4428240479976011c65c4e57946207520e5c5db039533fe2df8cfe8397072c4a54e559a4a1ff2338c93718d9182e338866a8be317c430549f79d6e3acc66789f69ca709ec5054e4d96e62a743a34e4986ea36ba6f3cde713ae38da723cb6f090504de13981369c8b041c4834e419c9e38fe7328d5e9c0b3a544f84de79c9e39943e98a4b1bcd051665d81451971228e7008dc7114627845168d849bcf392c6af8e011d4238124fbc82b0aa123e657e8d6312c6379a087cf091e323cbc48c84970226171c08788f91e523cac41b8f0113ed38f67178db49c7725b46964e359d463ada66bcb3b19ad389e41386d69b6b247c3ea8e009b27026408d4d679b263ca2677c3e50b3d30964598c271e3a20dc7968a6b1849))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0457a85cb0e1508363798afc836b1fc41648835031b28bc58240b381662bf2099c5cb12b216aa087c4070f6903e657d8a810a0e05cc3da40c98bc2177c062c6510a0a1fe2059c0f9099e2c0406284d316e211e422f80b31a4a2bec6508af70486172c2ed85df1c762c0c3f8884107d22c1416584270fde256c4a88af50de610ec09980c91eb209fc59481b70dfa18fc411854f011a023c2818d6b1502017447d89bd18f60a7414b88970fce2bfc3a7820c81933c5457d843b099e2c0406284d316e211e422f80b301f2328457b82430b96176c71d8e810faa390c6d28d2b17ba16bc6528107141234cc2c88d73191e2bd460d8dbd1ade36243ec8db31c5e1f047278e651abe002c5098605148620ec3f7895b16063afc26284c9160a3c0c0998427059620dc7ac827b16521bf46b186710c7e36bc4118e37011a0ccc0478e4b0a063aa46b58a811c02017452688fb0f6a26f4744829d197a16047518f3515fe35e42c58a63197e3adc4b18e6d031a333c4f983dd0bc63acc1dc8f1d105606d40878d1701910fde047882287d3172c57a85df15f61bcc1e086c11db20cbc21b805d19c1032674a80c8848725b44c0413395ea117c5b88b05084e0b2c37e863f13f604ca062c0c515f504ce31f80b300b2141c3d98d4e81fb0d641ee40c592da110407c84cf16021bcc235847916e2134c1fb84d316e2133c26484c508f2117c23b80b301f223344b6846b1092031422087f116021bcc07e8ca1160103f657b83fd0a1e01647ac8177072a2c141ea815f14fa03f41af824307d229ca07ec02315ee018c07e813313010ff657b806308820ff437987110f6618ac286832f127e3174426884707821ff4582471199422bda1fec7b30c560cbc50c809d1216209c6908c2107ae160467743f7960629fc77183f71552217c57f817d02f60ff45548aff0882018c15082351df2327a1fecca115ed0fde1fb8a73132a0fa21fbc7fd16090fa64c98d1884872974554897515fe08e412183e881fb2aa447a40c588821fc458086f3066a2c1421380c50bb21792062caf7018a1bcc19a8b05084e1104287898105f217842ef8e99086d03163d982f9101e256c4a98b030596031449f862a818b1ecc0318b010de60cd45828aa5088203f40628a73013a1c44422816e818b1ecc65f812d16021bcc19a8b05084e2a9407e863f19a6057458183b914320fdc1fe80c4927f023450c80ff1045031606285028c572614315471195ee2c043798e2b052e0a845da874715fe1a2c38884370f4503f657b806308822c044cd89990ffa10dc65b893f130a2c0c4ad808b011a2864540882301fa1a3247acaff0542364a099caf700c6110437985e10bb6177c1e08b0516c23c4c3fe8f590c7e261465f808b0b022a0428383d5008226f418d8132919b133c2698af510932c042e589590b55022e04b808a8c3b2c14213834386862c121e0ca7d14de29ca1dfc6f30f5e240a197c61d1431063e23b845f099e2c0471d896d06ba0cec042818e818b2bd4062803f162a319c72941a1960a109c34f40f9899e2c0471d84d301f221340d38d2b15f62f742d7800b191e096c5048d330b2235cc5098af509a62dc4267846b08be11dc07c884d03423cd4208840d1d022c0c58086f30166369475f8e9512da34943868c5f06ba134457b8f490676021408b854f011a01645408d6f0a06261433887b51b121f64015802d1c8638bc6ae8daf02fe31d476c868d053a1f544a885ff0f8238dc14b8aff0b16290c47a8b3912821d247368db51076357c327874f13e23a247508e9d14a63ae475a8ccf1056184c459820d1e2a2cfc78e850714d6000c087898713e908364b6882505fa19a44458a390ab9068658086f3034e2bd4599818103122d2419a86d681f32bec07c847708be133c58081a112da08320d0caf51666060419740f995f606844b6847708be133c5808b7109a603e4197820d15e90cbe4b68b0308ee117c2678b0116e2134c1ae8ed10676021457b808d00b2335a0d0c96d160602cc23b845f099e2c04269822f191221247958af7034e256c57a833b010a2cec0c7c08d00b2140a059c47708be133c5808b7109a600047b28afd065e02cc16282d901f32bec21d8afb12da1bcc76887ef13022bdc4ad8437067602142a78a810f6a05cc1df85071ede2d22059c3c109a62dc426784c9098a11ac22f84771eca2bf41978b010de62c0c000884d029a10441eb83cd016631040c485a90e1a069c76885db086e256c57a8af7067602141f2854f0a0e353c64280f9008209ec58288cd07ba06840c789bd00ae2bea620cb331eda2bd21e0c4d316e2133c22f84771eca2bf41978b01078210444b6820d15ea2ccc57d86f316062a9441283351da20d7448a8b4915ee02141a68a810f6a0f0a1e0c4d316e2133c22f847715fa0cbc1e08b009023214c4a343c1858a1bcc19a8b4907811ff62208d44866b29f4408432f899e2bf47b28b0308ee117c2358b7109a60cbc57e8f6516060b245828a7d02921fc42678b010de600042358b7109a6153c19a88411eda2bd40478e5512da34942d484d10a0a3da407c8f6719263102197c8411ed60cbc7bb884116021ff42d44f79946210627bbc0930b52069c2ed88229eeb1f3c33447fd865e0b245828a7d02921fc400085e11ed2210c62087fd1ecd3dce0eb817f053a) (ReplayFast.packedGroup 6 0x23c02c80b0821f2bec058881d081a1dac1d940bb8f66140c02e8e2a816321042d48e3b0bb610dc000881d0a061dac02983b3076a2ccc2038ecd18c9021e75a882a8107133c2698b0100a22bdc4208c5e80a32bec26980510bb60832028c43b10822dc422f8039010e2bd405d808d099e2c0457e80b315f2153c1df8a0d0de61f9c26981b5016e2c14047805908d6131426480510162020c22f8039099e2c040438af501762bf40598af90a9e0efc046801d160a023c02c810f00ba140c16488ca821f134c4be898110822dc422f8039010e2bd405d84cf16022bf40598af90a9e0efc37980b7160a283423b84c9042a074421b8291021e209c40f8c6c821f26ec3b5818d059a0ecc0c581d317f1020e76683b507720b3419982c91462108432484c30a06319c02e8215021d01462698b7108d6117c23b80b315f2021c57a80bb099e2c045068afd0de608f40418039011a153c1df87e7036a023c02c863f0a0e000c02b8215021e25f44c084370002140c02883b30fe23262087c59f023a233c57f84370332183205dc4cf160238ec22f84d308ee09ec2698b7108d6117c23b80b315f2043c2038afd099e2c04379808715ea020c4208a310176177c2ed81b508f23b240888b0515f60b241d182170fe2133c58085df01662be42358b7109a60a5c59687a5042a2b5c0648e270ed5085e144805700ba085c56b84370d96143c335850302fe022c11a87b48513101c2ed84cf1602117c0598af91d9211dc2358b7109a60854715843718ba0cec3f883a30eda26ea13dc33b12b61fba11acf5d0a0d085e40e876a842b2c04356866b1d962eda109c04501e1043e22f84cf160202cc57c80391d9204445b883b30176084c23b845f021e02ec49a895312b6133c580847901662be401c808715ea3b240888b0516e20ecc16482cb0772176c2698afd0de606d457d86ad0cd62edc0bf8297042a143c02b805d0a06022c464421583b602f4555863f0a0e21d404b83e8842710dc40e876a821f134c3f740bb89a616ac5dc84d30b5102c605f80bb0162043c1dc418d8fe21ffc599411189a6133c58081110bbe0632088c4cf160202cc57c811115ae207459b41b5960217644c0861f15b506364b6898082d72bec4be8c5d1bf226040aa8cf103e6062c58a84350d1a07440d985068223133c58081110de62bf2088c4cf176e0a5c58084d30f3e29840598afb010e11ac23c84c509922dc40b582970bbe2be451786c50a522bd402286cb1696063457d8845166e209c08880bf1e861b5a0c6cb7706f22bf455b8a7d015a142439b880715fe270c39f896d097105ae57e8c9f0159044659b8827108a2bd408886d707ca03c44ad896d101d0446400822f036d03f65828af50a06006c0288c6b01fa0ee2070c57b0675014600d8051081a00da05bc54f141a1c6a056c6f301c1021e2678b0109a625640434039899e2c04269803915ea2564043c5cb0b5500e626984cf160200e42e589590b5500e626780b315f2134c5b8847908d6117c23b81b5046a02dc17d8039015a2bf458086f307fa020c28380030c7e01643d9816502d60a2426284c915f6021c02b850d14320234197809d01360444026818d050603bc4ad87ee82232bec02b87b315fa2be45808a0b18d60a0c1ac821504260a440888dcf03b631740bf8ce70f89063657f8afb042a085c10982911b9e076c4be817f1df5021e57d850300ba006c5058bf10505020e0c68b3303020d340c483d7154a202201cc4d3099e117c23b80b315f206d411a80b705f602b45808afd0f5e1bcc13d8d95012a01f404380830fce0cfc01c8af512b62c0457d85ab0bb632fc4be835c84f7133c269845309a6133c23c846b01662be457e8afb16021bcc23b845f011e25b41ae833f00fe286411d83e9155209ea229caf51602172c4ac85aa80732c042e580390ada2e3a1fec43b15f50fa657a808f0046133c58086f301662be423b845f08d611e4269835d067e01fc04a8afb04760fa4013418d8fe20b2c0c68af285f72c0457e86f30bb22b6c30f8980816f133c5808af709a63b42056c0b315f2133c5808afd0f5e1bcc235847909a602b405b83fd08d62dc405680b9099e02cc57c8afd08f2134c05b8b010de62bec04f802100b202d43d780ab036a117c11c86831db629f417d84071e810bee1dd87f1018a032428682fa87fb2bdc2ec8adb0e0a354a17dcf4d05f50fa655484cf160234944b6850f00b20d4c45d8911103a2daa013caf50c7e2c044b6835d0f66140c07880ef004e006c13f8507130201fc1a985df10ea22ec14b881d190109ee1a9896d1602172c6578911122a114c2ca86a4848725c434b423d8a9e05660ac8afc846b133c71d8b00836b133c5808e3b036a08d41648b0514fa2bf211acafb09a608340da8a5b14a200040598af908ee117c2358479099e2c045b885df086e2b5c335817f046a134c1f442358676153c5068bb70fce0a5c3938235013a25b44858827104a0faa106c8410b5106d60598af9099e2c045068afb01662be40da800108ee117c2358479099e2c045b884d304862ccc1068a7304f6177c21b8ad70cd62edc0bf8737052e08f411a8aff013a2a94688809f104e36c43f58003124e1dc446a427b84f6173419d424395f206d45808af50b96090c13d833b12b616aa1f4c95b0fdd09ee2a7871a8487)) (q (ReplayFast.packedGroup 6 0xcea1d9c77713e90eb67558b2f1685045e6478af519462bdc08b8c3b1a7a34fc5f08f5d0c79050657e8a7d1819016e02d868c827f2bec14c88fa8273050409f813911910e0e32780651111041602286c482032c141be83dd0f0503fe0938101020a040c07f811486d3049c4fd433399e633d41e9432f85920ed2120c09500fe090218cc6d50a110bee0ec80350ac90b360bf856485070a0c58542898c4204bc316428596162b34141ccdd1792311213dca7d133d08f6580854b01aa2da2044c08d011108ee5be8ab6846b25b45528825174d085e3e68a3b12f108565698b00841b2bfc5b986e5156907ce7518a53197a298c53681130fb624640e9cf2d1e3a178c0e6cccf036b378475c4199946210520c7c49f14fa2cd20c6c9851189062e68f83cc82df10ec1c8843702de197459b416f8bc2177c5378b95095e02b457e416b94fa2bf20aac8750b3e02744be8aa9121504560e8868d0246141a088c92312562c5a087c2230432087418c40fd900205ba07dcaf512b218c205dc6f503f2196a059cb0b0dd62a9c32d40b18c7e0f947874011899e2c040088ca115ed02be38089f50a66024e48e8e8081173c44283401180222bea041c6031b5d00462678b01002238ec58140599606254c5828a7b145e35d46e88caa807325b445d401189a600444b6898080232bf42678b01002211dc2e58af5011a022457f86ff08f2176c2ab809d065e022c2f0850d01662be422f846b098a13245b884d300b2134c2678b0108f200442e58af5065e11dc04680890a1a176c2ab809d011602cc57c846b16e2057c01c8a5702be2bfc37f87af0126235202cc0830bc22bfc37f83c1160a027432880af12fa242c02c88271a1a1d12057c5e10ca210ec57f86ff07822c1404e85cb15ea17642ed80af025a03ec0948b9718a102be04987470e8a0a5c0bf859f195a015c01340838106327433987130a0a1d140bf896d0d2e242c41383ea814733c43f740938bc2194437f83c1160a25b402cc90b096e209c3068d370dad004626980110126143c2678b010bbe10dc2f084d300b2005c007846b16e202bc0af803901462664537809f160a0ea40c740af88f20e52049c96d130101665808af50b9625642d540518a9e023c3b1401b92da20c2008c4cf160200444b68d2c8023133c58084d3015e10ec26984cf1602210463e8b7108d6117c23b80b315f2006c0288a6514ae02dc02c8b05002225b43f78d250b520d742688cf10bb60cec328814b0a0600ac63580f1024e009a008c4d316e2132426284cf160211ac22f847701662be4008801b00a229940da8a57016e01644208c7d160a25b43f78d250b520d742688cf10bb60cec32882c9083202ec1d68291012502be57a85cb12b216aa02ccb01132a264c21b896d1301006e4b6815f002202cc57c847708be11ac2678b01098a13245b884d3130217842e585db0bb2177c57a801b160a016452b8a6514ba0da432884370f8a000422a8451101e10ec281805d1da6044457f80af052e024c2a78a0d176e2bf42b086b70d72236c4324093960a055467880fd004e024c03f8cbe804f141c4648eae8037133c58080b315f219d421b881d166d00460598af9099e2c044be801b1a5a2c0c08a84cf160202cc57c897d1a5a006c38484d31302172c57a847708be295c4ca8369160a02dc087850300ba133c58084d312fa26047698aff002202cc57c801b06d2172c57a8a570e1234b458180b708761ab42ec85db08ee117c420835d1bf20cfc6788027052e040c0588bb6804f07440134115810619d402c410f96060b241ae833a816309fc077401b899e2c04269897d1302172c57a85df0bb2176c0598af908ee117c23584c509922dc421b87c51d2e000462e8df91606140c02e80b114ae299452e8993133211542288b0508763b4c57f801b00ba043c0b58291022a1a320b5cc5d12fa26042ed85cb067e02540c581f302d62fe408180e10831006e08880af052e040c0cc81cd02e6074c0c583dd07ae060448a83530d4e141c5fc801b031a0eea0e9cb0316020554145854f141a023c05b87a50a0e1adc35c8003003621941c188a91379066621d8af5195a027c1e683dd03160d7c0aa82e1011e0b8c60c8285050502c62678b0109a625f44c085df1d2e02c4581418d866631aa057c5cb15ea17642ed868d03a2056c096819b0c7e049c05781810515056e0ad887482230a44095815b10e9043e2a7863b15f9038601580f08163016404180b315f219fc57e4059810602cc57c80590ce62bf202cc4d3099e2c044208c7d15ea317c22f8b0500b202cc57c847708d611e405880e10222043c010802300fe2bf404a86f3004e08ea087c4d3099e2c0422f847716e2020c0af884118fa2bd42d4810f086d04460c68c9881c3133c58084d3108210dc2d440b19082000416484371bfa038202cc08302be02cc57c847708be133c5808b7109a6153c3b1808d011e2bf41df80590ce602c44be8981021e10da058cafb16e2117c041815f01662be42678b010a9e1d8c0468afd077e134c339808f00b211dc0888411016104465b8845f0106057c0598af9099e2c042a78763011a2bf41df84d30de606d45828673011e0164088840d07661fc416582c9193202ec21b88ce82232dc422f808302be02cc57c84cf1602153c3b1808d15fa0efc23b867309a6) (q (ReplayFast.packedGroup 6 0x1ccc0cc8af8852b193c551868913fd09e64b68b0901b2045c6928b0107162bd4063884b104a2a9415b82b1056a16a4687888d158e2b0c567889310a6215c0fd86f5052a2094446888f112a220457f8b01154a2bec14c8adf00c6104c2398afd061605fc5ad88db04f10a56582829515fe2c04063858f122e0d5c416855f0e8e107c737873308162df436142959316250432742798c361d120fdcb01018e2da457d40d99612349408b838b15ea03640fd8b01052a031c425882512da086410e8c3915f214a413c84d50d6202444a6827f05660adc4468857078a08d4327427987162bd469281171602031c06c8bf715f507ee06c81171a4a2c0414a838b15ea031c425896d0432087457d8b091522356461c84d5099a2be46828091129a14a415982b703f6254c581827704fe10f400d882512da2a9413c8afb052a031c5228d0b00c6350408a830f060a202416583f484f3222442b83c5046a193a0fdcb05033328bc13c40d9822e3494580829500360e2c57a80c710962a942858219043a1bd45e081f90fb22bf45828b0901b2135426384cd1a0a02440fd8da905662c0c4ee82c9104a25b4552888d1102225c52282351012193c289863f05ae0fd206ccd251602045c06388ab01b2349408b8b01052a2c2473780c70a1607dc55287d9160a01a400d884b104a25b413f819904fe2be42948d2516022c242858bc1109620944b682f51116220415a82b31a1e215c1e282350c9d0666209819906262be42948b09078a0ad447a4313862608d43274313911a222c032853b06250fd629283f505e50e2e4ac85c91a1d0c4e189811881b334945808afd022e0a5437a8b091cde2be428d8529018e142c0fb8aa50fb22c140348bc10036212c412896d087a28e451d88dd15f60bd40a78733083609fc51880d915fa2be428d86f51122198c0b182350c9d036632f8b2510c6019415a853b12b622dc22186c701b21b6405081111229058e13f8af90cf22de436186d10ab9045e75f8d251b4e2c043ea884b104a25b4552850b0446086410e8af71946341460982ad1a4e14ec0838ac715862b3c74d8af512a22c2479a8a091d0214740058629071610f451c8afb1a563b046b98a131306045c57b830d05ea25e457f8597122e188414b87cb1d962b4458b86f509e21d1208bce431112193c71785ff148620ec4dd8b9b167a25e40fc87d902c6358c7af8b051e06106c19e84271b662be468a87c1120e393c08b8e650ce2357c6d78e371c9638047448ea314a632f425c8d7b138e361473689f31d72333c2f18d7713963c1a1c5cb0915ee14ec4128aa50a161d9c446889310a6215c32788ef07162c244128aa5127e2504578837c87172be41c58afb15ee2c0418682f512ea25e43b08afe8717104c1c5867a939720ac4e1ce051d6926ee57b8aff0d121d824c1cb0916022bec51c843d12da2a9451e841307162c144c18aff167a1f663ec8afc93072bdc2cb8621052e1f2c5688b170dea11f453a865a8ec31d842cb86210e8a0a5c37a8ad092f32c045e08b3c92eb2bec0bf86891b4215924a0cb05140e27fc1bb89b8927f0e5c4c58af1160918a63148af691eb2094440844115f518a67a8858d06aa18a2477c88108822bea46ecafb1ab2233657e88cb887a28f4209838b08fa09ec58248c388fa265a170c6af15a90b462ed87930d6105260a482d105c122f65858e47090d22a6582837f077d217e4a18caf129a176c4ad81a0877f2c1428388c9077d21260bf817b0e8120d657c8ad70d89200e58482f7188d1ffe584843b0722106a23cc065167d0776150806303b90fde58284270fd1068657a863f07ee141a0c3c02302f6061c65684ab18de11e424f81a08ffb2bec21d8c328b0b2be40ae81df0389159e2b585850acd07fe0fe81ff13091fe63d18afb052e018c2b247eb93a2272c3b246238c9e197a188c3550622188a00dc09d00351f6653e898b01751c063d980d50e022bd22d7c5af1a7a147462d8d171a2a2d4c69f465795ee195c57a44d796162c0456684d6885f28c4217404980922be223cc4791615180e3e28f5a8b6b23bc57e40ff860616d207bc0f701fd0c0e18186028f6f0874683477798da2bea041c30301051dc667d8afa8edb3b6457d476b9d222c223adc4f90eb51d8e7698afa8e7f1ff45844727931a3d0a07ec98d01f9102637586e519a90ef61de84088e3b10ec6a5471b9a8a2c22389ceef16111c464c18afa8e17287457d47058f6e2c022a3c54715ed1c067478b0084fb0d6c13e46fd970a2c1235cc8c316051ade6ba8b02871b003c1c64481887a28fa1b5cb0b06d61202044c32301111a9e57f8b8b0e91186e14b861a8c47188c57b45ef8bde2c02352cad314c1017e17b805e875b0eb4754443388662c2a33ac01f00322faa335c02500422faa1e6c14d02c60f3232ecd851cd918ee5828f031ac118c65808bc117ed187e2e885048c230a8462a88028c130c1c177871c8b9b1f7c32a865e8b572c144c58a7d15c512be25788dc8b1718447598eb5123a3a044f8458196462bea2abcb090f420e5c45e4533931610ca261ce9f160112e65598bf28967144c4c34479896631bc23bcbc9132d11ae0ec82fb0c11117e5e58b0a88a72a9448a440787ae2d441e943fd816a141a1b7c36f1c450fa636e86c6846f025403f8236877f0b2c5a443b98fe2) (ReplayFast.packedGroup 6 0x1cc23eccb9d0d85139644084e511111efe57d805d0ec51e6e26784d31602176456d47938fd2097c01181a08efb0ffc4a1476195ee25ec2a3473192c628b457f800318f2141a170c2190f8a0b82381cf711a5e2ed2376cb09130a2bba358c6791be51a6e57f8e590f9a1d62334cb09130a22b2314cafb03b22cc40ed42438b2e2acc121455f8dca3b1a2accbe117aa2faa246c54b091913c60fc84e395fa358c731446b84ee138a219c505103a145a20ac6f50de61562205c98700060eb21fdc46b02e6141a1faca31087a106a0b5c16b16150f065378cd8876f2c64327438b94621f42189c5dd15520daa182c951162d0ade0a48afa852b2bfc6bc89631b710a0e585854b06c505ae5378a7d0f4105260b5842702923d1a12fc7e9077d077624f849519b905260a48aff0f261e6c2678b0b03ba2aa46d541dd960605ac1be81dd084e1fa412883ff0b96176457b8ce9099e052457f879b0e3a213466e849f077e008c4b6885e83bb17842ef84cf16161e6c5378afd19b105ae3c9879b160a05ac58181dd099e177c2f08f0c83bb2c140a48aff0f360a0c0b58b03160a052457f87930efa210457e8a8d1816202c4a9887f14621ffa0b7c84d118105ae582814915fe1e6c0b584cf050505ae0b58b0b03ba0a540b585cb15ea176457b8e2f15fa05246b18ca5020e323c60d8ec11ada0dd457f896307fe09cc67482991ec235e421d8e4312da1f5479a8ebf1a5a3a040b741dd8b962bd42ec8af7026e080c1008985118905be0838a090a3a35c4760833d1aba1f045078a150c0a290c74a8d2b120236f41d689c71bcd05ae58281dd02922bfc3c9877d0f2e1e6c2ef85e102d629bc57e8a7d0782332c33b825e82d705bc0bd8aff0bc2177c537816b172a327212fc73111a90776582814915fe1e6c14141498f261e6c0a4825f03f217842ef8afd161607742138f4683bb2c145378a7d0f41061e2138f4682930a5415b8b0506fa0a4c21d87930f3617642e58af715ea010c0c385d915ee0a5415b8b0506fa109c0bd843b0292172c57a85d915ee0a4c1ff8021023e25f471d8b0306ba06820a4ca811192141c0ee840702ba0edc3c181488087078c02b81290082010c4de42b7856e2c2c3cd85df0bc229bc66c8afc856f0ffc26788d116be2bd214ac3ff052a133c15b81f911a22d7c57a42b7856e2bfc3cb8afd160a365c41285df0bc232e215bc29515fe2acc3c9878b15fa1d6458c8825056d0bce44a865e856f0e1421384cf082a35f420d884d087a193c4b6888a8383140c03481c0852b1e4c2ef8b0b0bc2194479e4279939e3c5211dc9531ce507ee16585250671074e585849506fe3c5a0e3caff0e062aa465341b99d1206667518a53197a298c0e989fc82c72bdc14b82931dbe188208bc6f51185036655284331746265a004c84b12da2a94111821d1a4a2c0408b838b15ea031c06c8aff1612002457d829902c6066460982b30f7e197c031847303f62c0457d829900c60d5c51d8a39104a25b4552893b12ae25440e38b0115f60a6418581b9099e265c4ee41b9919a06e20e3cd41013a245c3a2869b09e2071a0fdc70d159e2b440528afd0476232a0ccc19902c6045c6928b0100122bec14c896d161228ec51c80d915fe0e2c57a80c710962a9415b82b50b52343c32f8ac3159e254403181fb1e760d5c57e8b7311961d143a4830b0c35066608b8d251602002457d8299147628e421e80d915fe0e2c57a80c710962a942d48d0f15862b3c4a88e6f0e663cec57c827f15fa14a456a8b7300ca14dc347856503a205fc3a286530cf21b54366416381b22bfc1c580091a4a045c5808afb053228ec51c8af5018e212c4488199056e0ac42d48d0f159e215c73787331e762bf446d8163046a193a0ccc00910de212c13c80d915fe0e2c0048d25022e2c0457d829912da28ec51c8af5018e212c55282a50f7e0a542c7864f05e62bfc327868911222c0414c80c715862b3c0a383131cde1ccc57c827f16f22bf433c81990ab90bce4a6885707ea1a544cb89dc852b20944b68aa5121509e668788590a3d066620f86cc801325b458480d915fe045c6928b0107162bd4063884b104a2a9410c821d04f2002413c896d161203641c58af5022e34944258ac715862b3c57d8199160a2c040638825154a0a6479d8b69177e1ccc57c8afd04fe14a4179829514623d1a179c88d1116019429d844108e6104c052823a80133414048894d05660a944ab895112a622344408b03112a225c42b8afb05322b7c0318155025604b418280090cd2074431f87bf12162c040638aa50ca6186c185830f101214941fa8695132e0e5c4c58419160a0b2c5fc83fb05e50c16580829900c60d5c1898af515fe209458080c70532018c5528ecb0d1a0c140a3855f1126193c0a386d50c52102c367867915f918a658b8a110d5619e457e455f95f230e423186f50dda1d141cb898b0c362c14185871a87eb09fc13983c486af05fc2394313911e22545ad8afc860b224c57f896d0b1e0b5c20f875b08161d1436386f504e60b4216bc58f105a245a14ac89315fe1b1c1e2864f0b1e2c6448b841f105908ee185898500de35020cccb01018e2bec79d8b01018e20940cc898b15fe2c040638825154a224c14a858f122e0d5c416855f0e8e1ccc205823a852b225414a4199911a0a3c57d8299177e)))) (q (q (ReplayFast.packedGroup 6 0x2bdc03182468027004c58185e1154a14343288acd17a22bf2009c84112da209428685e10ca2176457b808915fe1a0c24f8b09011a0034009861706862a944858453013a23942758a1908fa2bf460c8b05028e30cc28681b70fe20cc4407414795fe1a0c53c849f0dfe3dd41ae833b0fe203243458edb028e2be41f1888a98672bfc76d8af115f10f8e21389828687004458441c595f22c140ab83431e9607121ddcb05130627fc1f183ba984f0a441538bf89843219443187f1066130665668afd0dfe0cd2197c32f160919563ef865511151eee3dd800694d72b34535407d95f60a4c0fc807c97f725c4407468195ea008c010863f0d012e2e5c58b0a97ef165c4b8890a97e71e945ca879c97cf14b43634bd5946221a251ecd8518b226c65cd89b093873a044f989c28b6f28f444045758aea1d4c48d85b697972204445806511b615945dfc2970d4d1c6657e85750e31288e57f86e50f9a2ae21f8cf251e4e288c1f882fb15f22ee65ee8afa93c3176c2e5826289db38046e38da313c111161b0844509d92ede57d8063088e2ca2573cae716112eb616e8d02969b3c547508a531d7232f466785510bc620ac5a28eb317be261a40cca2f169902d605a87828fb3179c0018c008d9b2be40af8dcb0d9914de3ec86c8851f193c32f8537051e20641fa8b4c93db27a44f6888a917b29f445e414795fe051c74187de97473c047838c2715a635da52fc51d0b5e316c5048d2914be34525cecafb03b6397c0ec460180c620e207cc0250042007421d80f882f32f040bc85028bfb17f43004ac9960a19dc5644b9995f2088c10c8a2f0a5220d203ecafb15fe10ec03e4b978be213540894b8f95f6018c23948d395fa1ef44694b8b87221a1a5c2c8c70a06261401f8ccc96fb1cfc5824b79955239f25bbc397187d2dc619e8db296d7358c19e437585420dd25afcafb0d1a0a741bac29906e91aa62438b710d510c5603283150ec92d6e4bb8c5283bf077c57d44b39b7e2c120c1c4b3075901f657d853d0d32060c03e40d181a23aa25a9c825192d02b64c580ac96a30b6c1ef8406946b25f462e8caf1045289e5138a351b46393a5a3cd6306792d0e5a18803155e00542714aaf96121104334490784b6241a3adc59712f618b214ac295020e329412d8c8f1082256467f4295955e37ec14a4267892a2c120a3c89311221d6c13381469687003c00b84e2965b1d4446d8b2c9677172c6a34b39805a2a5a52bc5dd14ad0a264bb85d915ea165c71d828914162c0a59bc8ad09a62cd62e5896d18d12cc63278b2d9bae2ff2594cafb02f6321a502cb05100e281431248cb95fe35ec0fc8d631b4a09aa433c867112a14ac46544f19602369c2788dae89c7152c7148a9709c52b5669985908ce336cc6ae84f11b4918963128b0486eb0dd4714429595fa358c3388daf052a07e46d24acf8bbe17847918432956b29f46374aab8046009400f8b05092a22a2541c37f17f529ce5528a728c87190c5824a7b994a0ab46474a758f161e344a14a6b886e16a2532c96d103a242a3f4c91f0fd129866c38d9c94bb20b428448a39c861f5470347e98fd2228a4ebcb0b03f21a1a4a0c5db0f71156609f80f887f722fc57742fb9a6a1562179c36b1605077e0b881df0c510b361b58b031a5909860ba8a83034a0762127c24f07fe031c5068af484bb14e41794257959a2c32127c24f04ae097413082cd13ae2bfc57d8af712e22c8c4268ca112821a1c581407d95fe05ec17d8c4f1d4a01f41fd4a5b80ca1a7458449d793ae38ec5814a5782fe08c463949b993722bea4ebc3ff13ae2bd4506c9591a1d275e506825d04c20b3418989d704ae0ffc0638af70ec231cc0328afb02fe159421d8b0891eb23d457c4a519b6a3a2251fcb4706ad28f615f888a941b28341ff8acd108216a250ec59712e212da508c9710971283612e8261059a1a1a4fec5090c1a163c3a649d78dca2bf24e8caff0f9a165c5e649bd95f6018c4ddcafb02ee26e622385649367153c3f3494995f214bc3614687961612ac1b542c7858e38b2305c6870c151e560f386d515f10b361668afc8de3201c2844449889213b2377cf6103e50b361668b088d9f019421e85648c4b26cc5cc89b8859b0b343798b0b0de21bbc3ca83ff073e0e7406a8af712e2362c4a145818cfe1b3a166cb0907222c2c5668a9e8223189457b40d3859a332a034c58100d22c2c1c28b0881a30444755406987fe01a406580d115ea2bdc566897112b22522034c58100d22b34768406995ee034c0348b08936331e431e493d98f224f45164983887a106a4bac85910ae1b124a0c953019d16061ff858115ee031c57a89591a1d16066508581109a098412e825707fe093c4a08581109a24fa4a0caf5018e25c45858943019e1e543c6895316060dac2ee84ab19f22bfa49fc9590c1d07b60f68b14827b04f404780e880b72bec0f1805a9277194406c458184c216022b6c56d15d11f8e42087e291eb14bc36248ef8bba2aa424440ff9876358c4e3825b17ce19c457e89d701fe370c516800517d52376344878e87db28bc4c843e7999e20ac3098c2487cb0f941f383ed18cd0dee10c821d1b1625b4440437786ee0dea466c507150201044d848cb975a218a1bdc37b11a9230e33f883490ff0a64063827704d9212e00887fe8fd3368c70047319b86) (ReplayFast.packedGroup 6 0x2bec39487ff11aa26b472b45299d0212246bc8b89194a18744978aff12c62854717851d0a8a287c6d28db30f8220ec580898b16162ee475f8f3516123d8446f85291b0a36d448f8e89144e270c4f98ea310563ae45298ccf0c2622cc5d184270ffe2bea47ecb010cfe1ebc56b879d0e522352294cda515fe258c6bc8e1a89d33a045bf848915fe262c58587670b2a2af42858d7917722e24652861d1d7e3cd45848f61135226944d58f0111fa26944d486f516fe122457f898b1616165455e850b1612263c4c68be7109a0bd42a5829f15fa2c04294895112ae2a1405587af086e2b5c4328acb0f3a13a42c04be7872e2ee45918afa91fb2be468b8295118a041c71781d505ea24c471b8af5191e152c57e8d630a8a306c5808da512c61a0c6d988df0f82253c6c2883b1b6a247c7448a271d4606d45298ccf0bee178c5d1882b1c36270a274c4e9083e2c5a244cb7f072e2ee44c58767161612ac58488c5109a0bdc17a81ff0d0e1224581849f12a61adc47e8ee31296176c7994bd38f8a07ea5dcc98d131e262c5858b09099e2c0421b84d312da26025c4cb7f0ece2edc2cb8afe8ecf278c4ef8af70ece1c7455e476795ee262c585876709a626344c78c1316fe2e244c0476795ee1d9c4c7839713162dfc4c68c13002e2ee23b3c98f15ee26346098b7f13160e5c3b380151773142c10c8b0b0b2e3ba457f8b03170f2a5c343476793ba278c5848bb90a160e5c2818b09108e1d9c17a88ac8a932bfc5c385488dff2be451786fe97a31fc43214bb988762bea260c4bd09822192134cb09099e22b43e882f705ea06f42a58269049e09b2494c9311899249658584cf13ad146628c8929124a14225bfc9df16a52dc64838dea8dff14a437f4b6d8ffe28c446d8b639016254c4344b5192da250a59dc5e310562e8a596c52f12b2218a53cc43b1dd929ce6c18d9880db01c40364107820e35246958e44941f230c6f68bb91a2918ee507863a8d0724bc4988a130a8a1a0a52fc92f1262284c626868285131f3414440d3931e034a524c7531659175630e85d4944f399c6af4a099cce35a23e9ce670fa5271e7328d688f871f0c513494f8f8639423e0c7c1144d24f63e08e509277366c6ae49379b3636ba2d7c5af1ae124ce2d78d72801716bc005451d8a3a35c2498c51d1ae524be28e800a91cb30ec49b48df9876271a461cc3b1add096e12d892e8d9b096c5044107820e24ba130c26115f513ee27d84f70a021f7c4208b8c8b6b24ec585455f8abe2c02219cd8b086506360c68b0886070c0c2da407d80fa2bfa0aec15d0d9918063008afa90b739c458445338a662c2a425cb3b16011ede2e985668f5b212c584436986d22bd222eca8908b9058e14c816285a31bd416842e1843a0b8206cc0d916151c9e6638af48c4f189c57b45758b1e15d218ac43d062903e607c8afa8bfb17f457a46a98d522c2a305c98f0c151c764b88ea6822f0e5c08b459d907e1c9a1dec3bd15fd13ae38e8b0889bf369412d8a090a3a3b042758a491b66137c2ce40fd908a03f2384c841129d1bfe57c87af118516f64c580b289bf34ac57d8af7194a306c6de444f9b4a34ac2d78aff1af2113c2de8a491d82137a349cd330a6e164231dca130c751a3e52f8da709d635cc5248db31ac60cf2341cdb3149118ee5b88a4889bf137c6d9461d820e28222cecd731ade367a2a2caff1af2258c53045379b8619d469a893c84531b9411486ad0ce61eda279c51d09d7002c6b98a1289bf35cc6c38bd289372bdc6528c1b0ba9113e6bc8aff0016285450989631aca35c21f1c53715f10bf61be8b5085e32b4c4018dd4836f1a4c0db42479c86392c638420f9e06293465e8b6d0c7507ee4ac85cb128904565bf8af882072bd44b080ee8193246c1788e608027004c2e58af4815b213c42e880e8063187431540139612004455283ff07c60e140818acd0bb225b44048b531e460324795809d12b6237c5818495022a21741ff83e3048e172c55288090bb2040c06487f1159a25b4795895b11be13ac0098b03092a137c23484371e462d4c11a85df1a4a2c241c2882515fa1bcc05682fd14ee29e4018854f011e0ca449889330a8a167442d8955089e3dd4001803d0d86057c1da88c8822b237c58187f1104a2ccc042852506920d4457d8af710a607ec3e88063088204520fdcaf71116197c21e898300ca045661381148063237c58184950fe22bdc1c281fb09360ce41a483530062346c212842110a62bec613820f00ca018c444420f95f62bdc0ad81d1087e319a018caf70a0e18fc00180f10a1200c442d815b1052083c57d829705421a9a275c7af15f9112631f815a848f2be4009c3e31612109c0818385104a00440098acd0bb2177c2f0896d086e3c8c0648af70ca200043f88983048e1bcc57e4247848e0bf44da861d0c56222c42987ee82072c241f18013154a0ffc2ec8afb159a0044420870d0dfe143c566896d10122d4c04e838500222104384821d04520bf426f84f3089226142758af7133608d441286ad0cda114c3278a391476197c3d6806516ea1a0c0818a3b087a260c1fa842701ee1a3c002803b17ce142237fcaf9084e1ffa341c8b71c3e056a229c5b716c5112600888c087c72b345828afd0de60cd20adc59f12fa056a1a1c2a706c21122123c49f14e506de73b8f52828f)) (q (ReplayFast.packedGroup 6 0x20ec7af82d3041e3a0471f48d791ae14225e8ce01141113be277851892bb25744488862966f10ec59b4bcf8b962b340b44bcb8b9628325e3ce2f1b012ee6416890e97431ecc7824b8f8d5a2f4a5b0c3ff049e1e7a045cb6101152e266b1833c96ff2df44618d82927735ec6c189c512750af615e8986942f285c58b48f1910623c25bec9670a6e12224d6cd7b135a2bfa5b7ce370df90f261e48b3787961592513caff0d3907b67548eab03060d441a481ec913f37b444f4a199bda38821c7c38f1ba9284636f882c857b1b4c06842b9857a0ae436146fd929e1bf24f2c679022926b66b18b2b1359277e6bd8d8315fe366449d8537138b358c6f549ad891214dc4b341b99d0206e2294caf90cfe14a24d2c94f0f21263e5178b2c931b263c665487595ee02640938874929b256c4a6483f907e1b0249ec40d1e0d23c66168a26913f360c244481f894e128458a42fd88720bf23c8ce2f123e36d451381b88b0b2be4213858487830f045854709909a25f44a144b98a8a359419e43ed9612110445643c3849e32ca1ddce3712790e0628288210f210a1e1f68b04850316fc641426789a6250a11ecafb15fe1efc1c0422f82ee0e541d2809e845b28c47a34151801e2a5c0a8422392f612e20b4c9590e11059671c891e81ab0ae443240c5852e1f34131409195f603140488b01052600440fc8ad115ea227c2ed8a0c812308b41178013159a0242062c223045a08bc40f80c511e232e41338b02818b2bec111822d045e03144cc881f000223c465c80d500262b3404840d595fe1fc45808aa7002228445a98af7013a0a6406a82010c962b442ed8a0d15e903565808af705322c1421d8391002208f406a805d1982098c3998bf10aca074423f8c1102fe0f0c1dd83b5169210940b2828102d20a1a1e7c3cf16de0f4a49bc17b02ee2bfc30b828491fb2bdc4b885d90f9a33da47acb01018e2f3a45ec49f11790f6621d83d88d83200436048778e8e3b2c3a24811983617541628db31b3219c46d28d83026e345446147679e4a288479347439cf21bc43e9471b95f623ec0f1829717d21ed237fce451bd51bf671f8a270de3368c725409b95ee026c031863f018621da12bc5d904ad183e13f87af04c915264ac860e806b30d401a8d008a571d1c76587428a532be451788f48a4f1d4c3a888410ffe28c44ac856910c621a429586f089d30e5c4c58b7c84b7096c6a48d2b120d07ce7808ea114a632f45828f151d3a06d40f98ccf1e4a3c9c5ef8c2507e61032244cd6315fa259c49b89631af637aa243c49f14fa121a1f4c52d07d110466c28beb1bd51036415840b1d650e2e57d8063053207421bdcaf7194618dc48642c58b2222e408342b39bd622e446f428f945e2e820eacafd026b2bec5bf8135051e262c1768b0b03aa134c46041d590822d4209acafb051e0e5c5918d2b161210ec1598aff12c635e455e898f026a362c1478e430ece3afc5bf898b1ec22c2c4f189df13ba26341cb84cf09a62c046d2844f086e1b9460a8af91a2e154c38d8bdd18b624c471785450faa15246d98a43194a36047228e791bda360c4b38e371c9638044e381d51e0238bc6bc8aff1e6a3a047448ea314a606d465e8ccf0bc62e8c41589c3166e39b457a8c8f183639d2159c9dd13c62af409a876716120dec0328762851f2c241478aff109a04d43b389e313ba25b444080650ec50a3e584898b1616263c4c68397051e1044267840d160210dc4b685e4851f0a3c1e5898b161612ac5bf8595157a278c09a89dd109a25b444080650b1e2c2457d843b0ece27945e3839715fa0e2c58086e517950a3e5bf8595157a142c09a896d16122bec21d82c5160621344c58b0b13c627944ee839706d61bd457e828f0c2e05dc0fe8bca851f0e5c5e389e50ece04d44268afb161210ec4b68b7f0b1e165455e89e313ba2204032898b058a2c0c57e838b16020dac37a82b311162c2c4ef8871138a127c3ff8a31051e1d8c3ac8c0b0dfa1dd4408438b85321a3414787951be90e0657f8a971d850b16426813516fe278c4ee81d592da1ee444082ed05662af209acb7f09122bfc1628135160607544268bb907020e5c1c5438184760a943dc42c58b2a2af20eacbb9072e2c8c57d413597720e5c0ea813516fe122457f898b1616165455e850b16120bd42a5838083ab2c8c57d4135826a38ec5804135858a2bf42448aff07022c04372898d16fe262c5858595157a263c21b87c5177227944ef8397071604d40ea89a90a4d04d64c682c515fa2dfc2448aff13162c2c04e87670b2a2af41c08b010dfe2c245dc83970872106c215836b0942129c2118135118a2e24652861d1ac614746bc896314c236946d983cb15ea323c50c8985138206ec0d28d171a7a041c73d88df118638846c28e1d1c72253c294438193162ee41cb836b07961d9c58482dd95f60a645c742c595fa13a416284891712329430e8d630a3a15145bf8aff13162c2c3b38595131e1f1471784e90dea2af42858bb9161227944ef898d118a0bd42a58b011b4a10dc6d988fd1a2e0a5471b894f0a4e2bd46478c1b0a510b165bf848915fe262c5858595157a142c584898d072e2be437f867f145e2c042a582f505ba0c841c08bd10589149e5808aff12b207ec2938acb158a26943c38afb0e921ffc2b48a3110c5269658087b10f3a) (q (ReplayFast.packedGroup 6 0x1b065d68a968b0737b4695890c8b0319ac31e44b7991e241c57a8deb1479121e2cb8ab3048628742c3860d182d0e1e1c38aff144614ec2b88aa30a0a2af456444798a121b7c5dc4433890e31521e4caf90f5e1e5433d86c301590e563d78a2f0b010cd679a8bdd1af22bfc7408e751c72253c3c842599b0a269211ccaff0dca163c3a9852a845735e46f58d2b12190836559859516a506ce6b18e6881c308ac118856481ab28e410640bf961203540708aff171621045668a7d0de60e4421d8aff02f612ac032870d0b52328419a86c114d6256c57b8ed7195a19dc76182390542026405f850714f22be405b8583036630b2070cb0312da34b206ace3b01a9001e3d587c70e9e001a06acb0315822c245c58af51606035457c8a2f0cfe1ebc15c8b9904b2306c79a83910626323c3668d1504b624c42a28d7912da21043ea892f142634ac7408ebf00ca0dac07088c10ffe38bc50f8479172a21fc6d28db30f8220ec4d18ca501fe2dbc71b83c907220dac25384a1062625b433f87af0dca2bd41b18425076210841918321072a319c3d9850306ba00ac078854f016e255462585210b6626d42848433096e1cbc67343c99e021c041e44479991e1b3449780d51a2a096c4988a130a8a2bd458186e515f21ebc517867f05722e643ea884104b203847178a1f0ffe23041c883131af234ac740896300ca2b8c47e8937194a204407f87c110761c3c23c8da48e1f3a047178b6f07222c0c74a8ea114a638dc1b584a709423d8457a8c1b1e6a25b475f8c8f0e1e1fa41b18943084a0ec42108e4306460c841ff839518ce392c281835d1c0200ac74480f1036a3a741948e1307cd2b0642086c1161e0ad24d1c6e50f9a274458c8509143924de76d838091fb1b943e685970bb2299457040e187222c0c1898c8f0d9a345412d89310a8a35e44b6892f14262be433f87af1a560ae474086e512c63afc57a80651582329440880ff0c0a1f0c41d88fd10fe36940ea839116060dac25384a115ea306c79a8e81191e23043ff8e2f16de38dc3808f0106c626ac21283b1084202dc190839518ce0d7430b87b301c123f665281d515ea306c5818391062634ac33f8e810dca3afc23c8da50fd2390c4418e3f03aa0e44581836b094e128457a8c1b1e6a25b475f8c8f11821ffc7178e370e1e0d8c4d58943084a0ec42108323064202dc1ff839518ce140c1ae80e08e033a547508a531e2a3d847408cbd169a1c0474e487f88762be43d786e50f1a031c14c87990aca074477f865310911fa6647839110063cd421d8e81160623043ff8e2f06122dbc71b870f06c60e9c49b83d28e1f3a547508a531e2a3d847408f0103e632f4380ce891c7a39d433a83f103061a8a23cc39116060dac25384a1087625b4063887f05321ffc4198565032e319c45b809d10921e2c4a1425987220c4c4b686e515ee1f3465085d913a20dac78d40d596122f7474089631d7e323c3668af500ca10ec42085550e023c0423c823f04b223f409b8da50e1e24c429c8d2b167e1d8c6528f49081635e43418545102237b472487c310763cd471780d516de38dc4008a4d197a1fa475f81d513463c547938b0f0d451fa615a8f611d2a3a8475b8ccf0bc62e8c4158eb31d3a3a243f48d631bd52c3e4ca8a6a8d473d8435145b19ac616c2571c5df16a11c3e36685911a5634ca380c4271e8d155651887fe88f32104581896d08f22e2c69282b509a229ba23cc96d1e022c0c1c8831308761b944b18ebf191e1b3457a80651af21c044b6884108f23494360899509a2141223cc1d51af22c0c1c8831308761b944b18ebf191e1b3457a806506d6128425387ff084610ac23c814515ee329424d813718ce0b146d289310a8a20442aa8d170f5e06c40de81bf03761ed44198395052e282c4248bf30f6616546304701856a0dac25084a70ffe108c2158479028a2bdc652849b026e319c1628da5126215144088701117a0c841e485551a2e06f40df81bb18b2282a380cda50ffe3c045818391062610ec4b180650e02155468b867f036212fc62388330c1a2efa1e4c6e5140a20945d3850907920a5c3ac4701940a2b8c3068b0e8aab3a0436686831c5e1f0441d8f351d2a3d846bc88c31c922dbc71b8b4d1d3a3a2471e8d851ac6237a15ac6e514fa2b3464d406b932a264c21b8b7705ea2bdc37287ad159a10ec57a806504fe1c3c53782b50aaa0a5c2b188390236063438081ad00d531661ca87b295831b943e689d11632142450e470f8b2a16cc387887681ff323c57a8c1b1af203fa15fcded1a56243206ac2bf01a911e603287cd0b2e295c29c89d1021a11e431a8f730a12207c0f181ad0352001409d8506944b28945604b0f8b1e21da265ca8d10162c3c4a98b07133a132a62ac9b7097e0fe237fcaf91a2a2f8437f47e99b0a1fa2627cb0b154a291a623c06502fe075a620cf610371161e2c38504987f34746f64c3b9c421222276c4ed1d1130ce69982c48eb32bfc5598758985b01940bf81da984b10f4220888a98330fd45ae48d183f2093c4684c15811218aa137c23f04de2b8a44fcd7b113d1d36344874c95cb18744948be917ba2be468a88c313bd235e30688d6938b27146c2437786ee2b942844c11843635ea1c7c385071d2fc63798acd06692fa66f6893a97cf2f846ee4b4983122d22169c2d31d02) (ReplayFast.packedGroup 6 0x38dc7258e01141200bc6968e811d123a8c0da8a53199e184c03381d50bb20e441d3842707b22be441387af0cfe2b6c5f98ac515961ab444d838112a21c742b38a9913da27bc4ea864f0076198c355406780ce0c1c17785210f5e2be468b8bdd096e28846508f6080cf07545188a051a5a3a047448ebf0a1216ac33e87951ec234fc1e48a2103620962017c5d9032e3afc518884d08760e440bd8b570dea3c5476b83cd074e2a5c780802f1a5a2c0c03385d914fa2b345ad8a6f120a289433b860880cf3d840dc8f27187a374c1f7830705de019c60f8c850a41096668b84b684ab3af412d41cd915a16ec20983971409027e035809f191e02fc57f85d90f9a1bd429c853b039a38c424341cd96122bfc3e683911006231417a88730a720c2442687ff14622d8c6508f611c5e1b344978d7912c628542a58da50bfe358c28e85451b661f04740883b1a5621f475f84410bb23cd437a8f15039a2b6c12a8ac51596345412d89071686252c71b8951129e268c2ee8a9d19be0f5c65a817f074e37ac1b28f011b0a30f43c841cd9c5e1b344978d7915fe258c50a8b090722200c46282f50a9636942ff8d630a3a15146d987c110763afc2208f350dea2be468b829517ba216c0e689071c6e3c046f58258816f348c5f5409f95fe258c64786cd013e345412d8931017e2d1c4978d79142a1fa4302806b1a56241c57c867f0f5e2e0429d85391c862c243e68f350dea2bd446087ff109a2f1c51487d51cf202dc460884d0dea2a345b688d4816f3a0471f8ca1016e288c559875916ba27ac63940b7909a3c547b08e810faa28c4717843b0722390c75f838716062bfc24a83af074e0fc4581849515f219fc3d785d915fe1f3437a846d1136250c1ae83d50dae255c4a88acb02fe209c1b286a700721d443068b730bce12f45ae833909ce153c05b86cb15d226ac356851687e3303c4d143879e023a547508b4d14a63a7465e8e891c02392c71b83f1058b2bfc4b18d791bda360c70e8d631bd5027e035853916122bfc3e680bf0dea1ffc5188427013e07545028ab31c21027e05f86f500d62bfc3e68b090a7210ec0e68c8f0d9a34ac6998bdd0b22258c3f48e43178e027c74087d51c7e24c45a3892f1af228543028a2910761ffc2138f011c5e210479a8f1504aa0a5471b8e4b1c020ad212ac53915fe1f3437a80650f5e06c44198c4704aa0d943538bf30ea21aec40c42b59d7e328462041cd8e5e2bfa04fca8d00d614e45848aff0f9a02fc37a83910ffe21045b68a31084e254c405838710d221bc2cb86a7095a26740bf8dc50ebe027a035c06b15ee2c24032876280d702fc03281cd00d62be43d7867f145e0ae46958b0915f21ebc33f8b9915fe2bdc1c882c51612110456682b5132a264c53784370a1a233c4588668858b2c3c57a8aff161238ec75f83911006345457b8ca501fe323c366849b058a24c42a286711c5e38dc7408b6f125e284c30287c11076258c6bc8c1b1e6a23147b08e811c5e0bd42a58d631b4a237c6c28e3d1d123a8c0da8a53199e184c2a8882b138617d433a81830e590fc633a83f1030637ba396ceb30af73a5474e434396122d0c1ce84e2845738bc71e891f141101ae0e68b0910b63c0457a8af700be2f7464786cd194a126c16289310a8a24bc50980bf0ce2181471787c108822bfc4b18d7918363cd437a8391118a15543ff8ebf10822d0c17a8e370a96358c4a787431b4a08ac6c28e3d123e282443f8e811d123a8c0da8a53199e17dc2f1872d017e2c2457b81cd118a1ffc2158af50722017c17a854b15fe210422086f500ca2b345f882b508e22aa44ca8993068610dc5dd857b00d61fe43d180f902ee0a5c0588ee68e5b3d845d1882b1386386c68b87af037e06c40de86010f6a0a5c0bb8bf3130a1aec286806d15ae256c396487f9082254c405887310d10fee584820307f5073671d80bf147a28bc33f87af15fe21fc71d8e811c8602fc6528c8f15ea1b3424d82c5126215143388e2f1b021f5471f8a3d15fe01943ff81b11d2a3a845608f611d7e358c7408e43194a323c57a86cd09360b1449885450ce2360471f892f142618143e08e7914a62c243ff84271e0232f46b68bdd08762bfc4b18d7915ee34ac5af88331e9238dc12a8deb1c9636947008d851d120734510487f9a2a2e6415c8ac11d7e3d847408e43194a323c57a86cd09360b1449885450ce238bc6c087d51c7e24bc50986050f8239e457b8d2b01fe38dc7258e011d123a8c52981b512da2bfc4b18d7918363cd466786131d2a3a7443f882b15c21542587c96d15c31bec4128ab31216165465c487f9d66270c0c18f450cea21fa564c18303da3a1a51ece43017e32946478af50d9a126c16289310a8a19c414a88830faa38ec7408e3f125e284c30287c31cf22be45ee8d1715fe258c6bc8af718363afc5608f611a5621fc71c8e4b1c023a2475181b514a6333c3098a2196123cd43ff8f45084e270c7808b3a934b261c36880d091fb0a5c5f9445d92ae117243fcd630dc5072674e8ea1036a294c1f381f31d6607241d647e992622d1c338463d83f2369464786cd1a66164457a88cb113e31e45cd863d12191cbe6e98c3d03c6311c1b246399e4a3c9c2988c3d144218e2320c83b16de293465e86408e1f37fc48643658ea60d92380cccf1ec2376209ec13d15e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c41a86db007a165472640eb8dca01f457b8063161211045668b0b15a62e5457c8a2f0cfe1ebc5a580eb1a2a316c65281071262151457b89631af22b345858ad315f21ebc2948c8f10222c246958a2f0cfe2d2c07f8b9500fa1b9408a8e2f1c6e253c71d8e81125e284c30287c31076027c420896d0722200c78a806316063d845658f3508ba3afc14b87c71162185c687895112ea043427e86d30a621b7c2738cb503b62234371817f102e1e4430685091e02163c24a8c0f0e8903ae3ce88c5049e0b7414c830b02fe38ac07586a6822321044b687530b1e044444987df105a2a744874111911a139c41687e711aa0c5c5428988821b1b9433f87af16e62c5c54288d480fb2b4c5658b9515f21ebc33f8a2f08ba25b442089ef00fa27bc420896d15a62b2c5ca8af90f5e19fc5cc845d0dca1f342cb810d15661bec2ce882504ba159c2c387690e9a1a82086c9ef0f9a2c2457c8acd1616271437289631c763a04581884112da1f547218d2b15a62b2c5ca8d1518b624bc3d7867f145e117451083911af238bc50a810d0f3228346d28c8f013e343c2ff825b120e1d6c4a88a43126220ec2a28db310ae28a431c8a3d114638dc7248ded17c232d431a86a0821b1f343728e3b160621044b68ad3172a2be4517867f0f5e14a43628b4b0f3a027c022824f051209344e8407d80fa16744128a2315ae1e1c2c985671a1e197c31688590d8611343ef8a99121501f657f8e3b1d022c0c3ea8e431a562b345858ad315962e5479a8b0915f21ebc33f8d1518b628bc22e8f15144210ec1c88b8b0956328c03e86990dea358c0838e451b4a209c28e833d135a297c6d980bf11061f0c73c87c90f0e04345068e2f1e02027c71b8111114628a431c82b48f9321044b68ad315962e5457c867f0f5e1174294879d013e1f243b488890fbe2a1446a4635953a18d251ecad316122b3458587ff08763c543e686e51d022c0c7b08f351d7e0ad47448f011d4606d45298ccf1d2a18542a88e9d10563acc7548eab130e060c1a483510ea2015c353817f184e1592514caf90a5a2b724e8c3130c6a274435049ef9c762c0c420896d159a2b4c5ca8b0915f228bc57b8a29108225b45698b9515f21ebc33f8b990dca27bc55986fb0b3a209450685870a0a027c68785951112236c4ba864f0f0e1d324f7caf71c762c0c6958acd16162b4c584843b072227bc5c587bf02f612ac54b83cd115927be37289631a2a316c4978ca5020e24c45098af7183638ec740884112da1f547218acd1ec22b4c5658b951e6a2be43d7845d1d7e35e42a28e2f143e290c41d872d0f321e1c5068da5191e027c6878db31186254442b8e491c6e228c7448ea3036a294c66786150aa220ac4e18e6d0dc62f8469a8cb513de1a82514caff144220942b388891102343c4298a2596160e444e7813517161efc31281fd1ba9288e57c87af0cfe2094420896d15a62e54294809f111225d444d4a2196162b4c584843b07222e2c3df817b09562a5c1e688ac93df2a7458c472d9d021f547218d1518b624bc65281071262284c2a28a1f148620ec6bc896315ee3d845858f3515f228bc33f85291696323c07f8811017e38dc4518e891d4606d45298ccf0c2a154441589c31cda1b8c33a81830e591b8e57b8c1b194a358c371427597c20bec13a86a087330e645d6850293db2bdc4b8854693bf270c75181b514a60f9a0f5c17303d61ed2395ce891d2a07ca394c7290e56242a4eacb411d9a141a4e2caf712e2151c39189b19e6200ba4d5c4cf1cb5151e57b85d90a8d21c62e58a0c833f3a0478a8f611d1206e475181b51e02294c6678e1915fe1f342cb86e5161621c474a85dd095a3a744e887571d66067c205457b95fe35e44b18a7286cb3c0c5828f6116163a2c7518eb7199e178c1b28f07105615ec75949a38faa390c6c08e791e2a2c1441b8f031ec238dc45183af0372247474a820e92d728c420d4033806629e24abc1071bda34ac7224435884210d420d49478a5a308224ec1f51aa90c0e1818e3688d7109424e835b08d5247e6cc896313bd241651887f8919732946958e44914b30ec71b487f8016284c6b185ae90fb0e7c0a847e392b61f8a437ce751b69215e7178e430faa39023fcc95311491da633187688f432bdc60d8ca51e920aca3cdc8cb1c6d1c8e37287228e5f38dc45147238f9a1e6a38ecad30ffd1bc66528d2b1c891b2e032869c8c13214c42b862488bb2b1422e427d885609f22f3c6e50f9a2a3a2b3cbcb013d055e0ab89848a7334ac041449b80c222fa05bcbe11a6a02da1f8c96b12a2251a1f7caf917ba345c3388d99026e30fc6c143af938e1bc450443ab8a621d9c58b4387936217ca1b2cc2909a635da183c057106502fe7218883017d0bbe647825b120e37b47248aff12c635e4033824684b3360c46185811bd9095671c8e4b18e1082e3d58eba832f2c2c3d38a9f0bba32b2086cf4706fa0e9c76b40bf8faa38fa04fc02f161629f43798acd0f42155c3918995109a29aa035c3ab1e8d019e4e28e38805f2c2404f80bf005e07fc460402f961210ec04f817b191e1b3405f8d630a3a07e46d2806b1a5634cc12a863b067a19c45c0853b0a72390c5ab8f350dea2bd403288c10ffe1a743b181d7021a086c4268bc71c5e3afc14b820b0546328c6bd8a290faa17646c78e791196) (ReplayFast.packedGroup 6 0x44637287af08ba139c0568a41055e08f44208a2f0cfe04445fe857f12a908f64a8810c80a301ac57c87af0cfe2e644208ae300fa2be43d7867f00d62104571805101fa2b5c5cc8d7f157a14144c6893715fe18444b6882513d6296c440407d96161bcc0b54051908201ac62f8af90f5e19fc517896d10822c241c8843b00a21a6441382b902f612ac656853d00d62b8c57b82a100fa1ab45948ad70ffa27545a080650002144404c8dc11e562224350823d10b21b5441486b080fb01445848af705422be43d7867f145e25b4420839108761a64413806b0d8a01f442c87ee80fb296c444405180d6210462f8af916122bfc4e28c1b15823d844b18d1518b601ac59a8c8f04b624c42a28d791a5624bc5098e3b1d0225b43ea8e431e6a3afc65288c30af61814521883b00fa26043cb8da51c9202fc1888af90f5e19fc517896d108201ac571807d15ae207415c8b091c763a0468a8c5b166a323c12d89310a8a2bfc4e28c1b194a230c2bd8b990d5a26043cb8da51c9202fc3c28e430faa24bc5098605148620ec5608f610dca10ec581845d1d7e1acc0f5825d09f213dc5588b19116a1a84284853f000a15042a1863f06da12d437085ad03e21a9c3a085070eae027402880c106a622ea12ec84112da3cd457c82f11126269412e43119a7e1b8c71c8f45048e3a2c4ef42f19112222c29f84d901590ae644a82b9111101f671d8e811c861f5468a8c5b00d62cd4647825b126215144978a1315f22c2457f89c518363294461857b0c0a290c41d8ac11ec21b946958f350f5e19fc517845d1d7e04545a580ff017e01f4267855f04161f3c15e825d949a3a047178e3711463a2475181b507ce3acc74a8e9c815b139c240407d9c762be457f87af15823afc717872c80d72b345698b9515f201f471d8b0300d625c42268aff090e03f412e80ad0f0e2b5c2b38d12815b097457c87af0cfe2e645668ad300fa2c2471d8b03089a2bfc24380fd1afe01ac2208b0b172a28bc3628b4b008a02b41cb839f070a168c1788acd15a62be45848e3b16062bfc2438a2f0cfe168c3d78529013e2d2c5cc80fd1afe25c458581ff05ee261430b850d08660e042ee860b0a1216341888825121d0bc61788ccd00c2033414e879d17b20a5c28480d30c3d0bc65848acd16160e1457c8a2f0cfe0e5c2d1839f073a2b4c3d78529013e2d2c5cc80fd1afe2bfc4b88b03117e2a5c30b850d08660e042ee860b0a1216341888825121d02b65698af90f5e14a404f8a2f0cfe1b1408a8acd1c762c0c24380fd12e22c2c5658b9517321174178850f002e05d438981510a0a1f4442683b1015a2fec2c9864312a21884542829707310bc6569880315f21ebc517867f16962e645668b091c762c0c24380fd1afe2c2c17884ad0c2e26140c7850d157a31521ccc03b0c5109765668ad300fa2be45848e3b1606113457f848701fa01ac4b8844116161ebc33f8a2f00c6229c044898504ba22b42098ad7053a07341cb85d1062e0e6212ecaf9161201f471d8b03159a2c2c2268aff0112229c4c28063145e19fc3d786c5008a0974256cad316121104456448796162c241c88b8b10061b02226c06b15f22c2403e8441159a2c2c5ca87af0cfe2e6451786e5138a1f342cb8063089a2acc37d8f73062e121a226c06b0b2e1f345848af9159a2c2c4e286e512c625c403e8e3b1d022c0c6958ad315962e5468a8c5b125e1ebc33f8a2f08ba03ac1c888c11af2200c42682f51c5e28541e48da50f3a17fc5fd895112b2323c04f825b120e18b44988a290c7215146d987c1107611343728e3b1606110435984ad02ee1ed436f8e4d007512b64268b0b07221b94517867f0f5e261430b850d15ae20044328569095a383c46a444d9a7e37b47248e3716de28f471e8d851ac637aa1e4cb0b05ba152c52b836a80d72be4584807d1c762c0c2208acd16162b4c5658a2f0cfe1ebc22e8af700c601ac57f88a70112261407580fd089a2b5c456829d039a22fc18b8037008a1b0c36f86d90daa14244b685890791113657c87af0cfe2c245668b0b00fa38ec5818af700d62bfc04488a7130a018c51786c5008a0974584844115a619a21e4c82d0d2103ae3df80ea80d701ac57c87af0cfe2e6458743998792142218bcaf90a5a2c9a12ec037117d01ae57b8b0900fa38ec5818acd16162b4c1c8880300d603ae4538089073101ae5698acd12c6345462d8ca5020e24c457b8c1b1c763a046958f61172a3cd475f8d790a8a03ac3cc8a0d1b4a38bc64786831b661f04461883b1c9238dc5b7844d08ba2b2c42080eb0f0e01f45ca8af90f5e19fc5cc86ad1a1e254412e8d1518b6329408389310a8a1e646d28db315ee306c5068c8f118639247178e37129e38ec74086830f8220ec6bc86e5145e1acc0358817103a18342c383170d4d01ae3598b0910822bdc2208d2b159628bc22e806b02ee00e43da8ee509821b7c36a8a5c80d72c2471d8b0312da0d745698acd16161e646d283911082200c78a86e512c63a042208f611e6a28bc33f87af1d7e185c334850d011a358c56b806b0f422aec4008f011b0a21943c888db1e4e268446a444d9a7e1b8c6da8e891d4606d45298ccf0c2a154441589c31ac617d218bc82910310ad658488b11372046c334817f013a01bc1898bb484bb1b9457c8a2f0cfe1ebc324852d1002)) (q (ReplayFast.packedGroup 6 0x2c245668b0b15a6159c517896d1c762104412865f16062b7c4408895101e214c0888397070a182433d87eb0ee5044633f8b09115a106c21381b10376190c221818f005a0c840a88616821b2c2422083ed08362abc17a81bb02a1034e331841f0fbe2a1446a40b180a203f45ca802f16122b345858ad30ace0b846bf8aff138a2acc37d85870a0a14342ca80f500d6017c2208063117e106c0d880ac80d725b4420862280a328bc0178b09159a2c2c5698b95072210ec3ff88c1108206c402886f50dca2bfc34387b91605014602886bb0d5e1ab43c3823b160601ac0bd84ab053a02c4343406b95a62b3458587ff036206f40df8b09108210ec5178acb172a117457f89c50f6a05fc35385270ad22194431880112b61414323854f0b6501460178ad3159a2c2c3ff81b1161210ec3d78051186a23f43fe4051805e2c2456981871e022b3458587ff036238bc1c8884108763c5433f87af172a2f7457f89c501f21ed40bf806b161210ec0178ad3159a2c2c3ff81b115fe27143da817f0722210451787af15962e5422e86bf01a628bc5848ad3005e2b3458588410d7e08ec58187ff03622bfc4e281bd037e0a5c20f860112da1ebc5658b9508ba28341ae8d0f0c8e25442a7810d1896255402840d38f3a1a9c14c85270e9e15a4134809f110a218c273823c80d73d5c1ca8c8f013e14b40698aff12c634ac0058d79142a1b3469985911262151450f8f3516122b347b08ad31d7e0a5c3c687cd0c0223ec6d28f491c860eb46e98db31bda1f5471d8a431c923a0403540d38f3a1a9c14c87530ea209a44b686a081630f3459c406b9c6e228c320405189ce1b6c5ae402f80a2044403581d700d62be401780fd01621ab421b896d130102c657c8b0900a238ec58180b115fe0224453898500c601ac3d7867f173200bc07e8d7f0c2228bc08a86c516c21c2c0228037117e185c28182c70c7e034c76884371e7204720ebcaf71da10446585828519422bfc5db8af681a7018c22080d2816301ac57c802f0df603f421b896d130102b60eb868d02fe0a5c5da402f9612014471d8b0300d600bc0758af71da100be57c8b091c763a0468a8c5b00d63b4465281071262151405884cf1b4a36cc2278aff138a306c088884b191e230c72487c3107600447b089631af234ac79a8ebf03b62be43d7802f0d5a01ac58480b1099e2bfc37281110f4610dc40085df0f8a01444e28063088228bc35981eb0c92219405688db05b61a9c0bf882903ae20640f888f283b734fc3718e391c7a38bc37e8e891d4606d452983e71386358c2fa411180d600bc3c2896d130102c60178d2b15f22c240288e3b1d022bfc4b18d1518b624bc6bc8a1500d61ebc7688ca5020e24c42a28e2f143e271456c884d03f6323c40887c11076306c46186e51e6a3afc4b68ac106122b8c4c08f6115ae1e5c3c288011b4a392471b8b6f015a1acc69f86e31c7a3a2475181b514a60f9c6b185f5138502b657c8a2f0c922bfc43288db0d4e05fc4148cdf1032177458c402f9612014457c8aff138a1ebc517867f0d8a011401b8e3b1d02345462d8529191e096c4988c1b00d61ea465288c31b3e15ec6958b4b01fe258c4978d79142a18143e1883b0dca2d8408a806307222c0c2208f351732117475f896d10822b047b080ad005e21ec43984c9098a133c2af820b052e1f3c15e8ba5116238bc71b8b6f149a0b5c05889511d2a22ec3948ea11d6e0f9c7598e9d1d1238f43718be1196a2a1454e84ee81632bfc3e78297145e117443488070c1a0abc34287370e6a11e461640ad80d62104571896d1612014457c8aff138a1ebc517867f0d8a01143728b61169604542948063072238ec2208b9908ba044426484c5099e157c10582970f9e2e940568817103a1834282825d12a2256c0ed85dd016226cc07841db95f219fc5a58aff0c1a076c57c867f169618342c7865311fe10143698a1683b71d140bf868503b61424508891084bb25b440740ad95fe1f3c4208ae312da2be43d786e50cfe0454294845d015a21044b6880e822301ac420896d15f21ebc0288b0915fe27141c88e3b16060c443e7811114ea2be43d7867f00d628bc5a58aff102e183458480511c762c0c1c88803138a018c18882971162185c08a8ba50f9e2b047b08e811a2a316c2948c8f04b624c460d87a9194a230c6cf857b1a5603fc4b1892f1af2285430287c310761b945b08f151e6a117475f8e2f1c6e253c175895104ba13f436985310dbe32d432981db0dc605fc3c887451e02125460742eb908225b4407411180a22c241c88aff108225b457c87af0cfe01ac3d48115138a018c71d8b0308820db40288b090722200c035884115c62bfc560896d15f21ebc517867f0dca2d2c08a8529138a018c71d8b030a1e185c1cc829916461bb441c87ff05ea080c36c8111050622f4175888c87332be471d806b10822b8c57f896d0f5e28bc33f86c50dca2d2c08a8529041604444468859101d0db6795895112ea2234273825d05322c8c53a82f085af185c4208ae312da14144a68f2b0002140c04680f10c7e02c422b8cf0806f018c17b8036855f2bfc372867f0f5e339c4d488d4815b25444ba888d09ce02b45b98b1714822a1454e82af0e4a0b5c2bf431195fe1ea403186e5161211043d2829916460bc618582b484bb1b9422e820b0219) (q (ReplayFast.packedGroup 6 0x287c6d987c115fe258c6bc81871e021ffc21588410aaa3c5479a8bdd0a4e1d542b48c8f16c6241c7408ded1076392471b894f021a14c40d741918d4e05fc3da8e9503761ee474080b110763a846f881e307590546695800b18b624c45098b0b161238bc2a28a1f1b661f0403188c105ea2bfc4b18d79030e3c0442085550ffe10ec78a8f3517ba23ec2b2860102fe06a40d686a70a4e15a46478b63120e2c0c7408ded0d0220ec7248e031c6e253c086413b92a62fea084ce171bd502c674081b316dd005e695800b00a2345c62d85531262284c0178acd16162c245698e2f0a8a287c57f86e5023a061c78088410aaa1ffc21d8f15033e3cd47b08b951d7e390c0a887d51c761d845218e81002e20ec3bd87991b4a36cc42b80b102ee358c3da8d6d03c2078c0d481ad1c92076c71b874f000e228c29081b90a9e3c842f58bdf1ba6191c32782c112c2218a058ce3b1d0200bc5668b0b16122b4c0288d1718b6154c4988545033e2bfc5ca8761002e1e646d28db310ae34ac0058a131c5e287c3ea8e43148620ec07c811d02a21b944b181871e021ffc2158423118210ec78a8f351ec22b2c5ee845d1d7e02c414881db09fe14043a780070d4e04bc0bf87b503c606a40d683ad021218cc3268ca51ba6075a084cb031e2a282c3d982ef079a04ec0dc40b19c763a040178acd16162c2456980511a2e316c2a989310a8a067c57f8b950ec2005c3cc8da51b66215c7178e431b0234ac0058a13143e1f54521883b01f204740a886e512c635e40c38f010ffe10ac21188410aaa10ec78a8f351ec22b2c5ee845d1d7e23ec0c883ad03c206a40d680b109fe14043a780070d4e04bc0bf8565021218cc3268ca51ba6075a084cc5b126215146d98c1b16062c240c38f010ffe10ac21188c108763c545ee8c8f1416241c08487b31bda32941e68e4902760cd20edce3b1d0200bc5668b0b16122b4c0288d1718b6154c4988545033e2bfc5ca8761002e1e646d28db310ae38bc7218d811a56002c5098a1f0faa290c41d80f90dca258c08e8d79030e3c043ff842b084621042aa843b1e6a2b2c5ee845d03b625b44b1802f161621042aa8bdd08ba1d4c3a886a10816000c05841db8d4e05fc3da81e3075a02c20ebc9570af904ee40f813b1c0502c675f8a4d197a38ec5818e2f16160e4478a8d171ec202c471b829506d61a8c40f85310ece31fa058ce3b1e2a3afc45180b103721d6c29887670b4a374a0cfcacd16162b4c4d84017961200bc07c843b1d7e2f746958acb15a62b347b08f3500a2345c2a98f1516161ffc21581871e02047471d80170016316c4988a131c5e151450f87d51c86290c740883b15fe1b9422e8299054e0a446d28bf31b661eac3d88857191e241c6f68e491c6e228c0dd81b8802f23ec1d68aff0dca2e540eb800f002e26ac5f987ab033d075e584802f01f204740a88e3b16062bfc3728ad3030e3c045668b0b0ffe10ec02885531e6a2b2c5ca8d2b11f60eb40c881a9035a075c3d5874f000e1e74097824f0355075e0058d1718b624c45098e2f0a8a287c3ea8e43148638ec740883b15fe258c6bc802f161621042aa8f6117ba11740cf824f026e0fbc14a8bc71e6238dc14480b0837714c43b381af98fe1dba0d5ca0b0bd614820cfc00b18b624c45098e2f0a8a287c3ea8e43148638ec740883b15fe1b944b18d79005e21042aa8f1517ba117475f8da517e636cc3d88d81191e241c6f68e491c6e228c05886410eb614c43b385a71ba50646584802f01f210ec47d83ad1a56002c0288d1718b6154c4988a13159a2c2c5698e2f0a8a287c3ea8e43148638ec740883b160625b408e8aff0dca258c6bc81871e0221042aa88c11e2a3cd47b08acb172a2f7422e8ebf0f6a20cc0bf802d0d4e185c3a985270e9e1d543a886a1191e241c6f6857b1b02215c0d58e3b16062bfc4b18d791c5e00bc58588410aaa345c7b08bdd08ba3afc09b82951c6e228c0588191033d06ae6d28e491c6e228c058864103231d6c29885a682a32bfc3728b0908762e540f3815112da2b4c5668b0b10821554565845d0ea6149c3a787550ea215a404f86a1110a0b0c273830510c50546353817f188e1ed43b0411d9a56002c0288d1718b6154c4988a13005e2b345858b0915a638bc2a28a1f15fe258c6bc81871e0221042aa88c108763c5479a8f6115962e545ee845d052e1e343e687c71202369457b8ca51b6623ec72287c1075a37b47248e37129e1d0c058856305ea06343d98f050046380c08641118dc638f2086cf611d7e358c6f58d850f223a043dc40b19e2a3afc72188a31c76392c5048e81037229347448bdf0a621d9c6e98cbd1d4606d458b8233199e25445988551191e20ac3718f45138501460178b09159a2c2c5698b950f5e014407e856705c235fc058810d0162014407e8b95005e2c245668b0b15a6159c1708d7f145e19fc3d782970f0e04442208e3b10b62c0c13e811d03ce07940f081b1035606bc7ab83950836105c2968397073e26140ff808d064610cc25184a908b233b460f833f032203a208ecb0908820764346860102fe05d40308af7131a180c28688bf0cd104463c380fd172a2b4c2b382e11afe19fc3d78acb08ba25b4420865f01a60e5442c880e821b23445f98ad70a1a0444220810d073e22fc4c28061082e06c414e4111805e) (ReplayFast.packedGroup 6 0x10ec717811d0e361d446b1810a823b0eb44fa8e9513e1042e20583b282131b9437d80ab15ae10dc26140e1991e390c2d840d39c763a0472187d5000e2bfc1428051099e113c521883b166a323c366802f17ba34ac6998591126215146d28db301f22b047b089631af23afc79a80d31e6a38ec7408e430faa001c57f828500a2133c2278a4310762cd464786cd005e2f746958d330b2224c42a28da51b66306c5608f6112c635e475f8723194a3d242c18e49017e019c4518e891d4606d452983e713863d146c28d631bd5034e68b89071bda392405f806711463a2475181b514a60f9c4e18f450dc617642f38e95039101460038b3515fe21044b686e5013e014407e865f11b6042c21b8d970d161e143534051961200bc07c843b15fe0a1478a8007166a323c3668bdd1a5634cc2c889310a8a2b047b08e3b1d022c0c42087d51c86258c0058d79142a3afc79a81871e0238bc50f8a43107601446d28273056e093c09b813f128a19c41d6895b10ae0da47018df11d2a3a82028ce3b1d0234ac0038b35191e1b340178bdd1a66164449885451c5e061c79a8db310ae390c59a8c8f0d9a34ac69985911262151471d8e810faa2bfc4b1800b1af2285450f8a4310762b0475f80511e923b42028cf611d0237b47248e3711463a2474a81f2800f2b345858b09005e34ac0288d17033e001c08e80d315a623446d28af712e2151c2a98bdd1946391444f8c5b125237b449d8a5f0f8603841c88acd16162c2456983ed03fe054425540e1833e2bdc4b885471af62c2479a8acd16162b4c5658bdd08ba3afc72187d51c76210441288831d022b7c3b48e791c7e36447178e3711463a240708385021103867518a53036a333c30a8f611e02178c5d18d63105637ac32e89c281a700bc5698acd161604745848b9501a6229c070839d182a2c0c3dc40d3805e2b4c5668b0b023a23446d2805101a6001c0cf8b091d7e38ec1c882a1161225b4420882515be23ec32f88950306223c5168e811a2e316c2a98a5f0faa390c5218b03110224a46d98d7b102a3cd45668f6116162b4c456841b07ea38bc2138f01144e00b40c783210c2e2a5c130418f831e358c6b68d8312ce38dc451864104f204d44f487fd082a079c1378ad3031e1174565884112da197c3318895104a139444080fd00d606443ba87870f0211745658663160621045848acd15a62e540c7871f11aa15ac33b85050a3e215451241918a3217343d58f210a41038658484410cd2022471d8b0281a704740178acd16162c245ca80d30882018c45380e1043605441ce8c1516061ee2069c00715661b9408e82a1033e00bc5848acd16162b2c22e896d1c762104412865f16062b7c44a888f0112034c0c888bf00ba0a742b281e702fe37dc4fe419192da067c5848841104a2b7c71d8b0315a62b340c88df70f2a1ed410f823106d506465848ad312da067c420882515be106c213888108ba2b2c32f80d3111e225455986e5172a27f44ed89cd0c12343a0a8cad3159a38ec17940d38cc6224444a8ab30dca1dd43e387df10f22a1428c867d01a637da08ec19f15fe27b408e413b92b22cc208ec02f16122e545658ad3159a2c2c0cf80070216110457f8ab300c608e442d86e508ba04d42aa8a051082047428785630eb214243ac813515fe2acc4b688250c9e223451c89eb0d4e2ed45b9859512a20e0443182b10a4504765698acd161600bc2aa8b951596067c003810b10b604d442084cb16061174584805f1616185c0c687ff0856108c1c888411182110457f8ab300c608e4372896d104a0c2c08e8b0b07220a5c3e6811b166e01bc166411d8eb2193c4468a3913d61a9c6398b73056a14541538291103e1244457410b805e25b442088250cbe22045848135030e273c3048d0e8213109c20d40179c920a5409b8da4800f067c695800b00a2345c62d85531262284c0178b091e6a2b345858ad31e2a0e4421d8187118221047178f01000e23440bd84ab0d3236941e688270bfe005c2438bb7160604ec57b40179c5e345c62d85531ec22c2c75f8e430faa25b471d8a43059a22247408295152e225441d8e37005a228c14e87e91d12078c42b8dd30331001e0cf8aff13da2c240178ad3159a2c2c460801705ea0e444018d2b0016014468b8c5b0aa624c45098e2f0a8a287c57f86e512c604746bc81871e021ffc21d8f351ec22e545ee8ebf183603e403189ab1b4a36cc3e081090f561d3c353817f0f6a26e40f381e3035206940d68e95000e0eb409781511382358c29082950a9e17ac71b8c8f01e6253c3a1810b149632943718cbd1c3638f411589f682a304bc17a86e50f661ee40d58b02821334ac00580511a2e316c2a98931142600bc5668b0b16122b4c7178545143e230400b82f50722200c4d58da51b661f0403180f915fe258c6bc81871e021ffc215843b1e2a3cd47b08acb172a2f7422e8ebf02a2143c0bb89bb0ee23a546b187b5054e06ec6b681e31c920eb471b894f0e86292c65e8b450bc6333c75b8ea116de08ac7408d8519863ba408441519a56002c0288d1718b6154c4988a13005e2b345858b0915a638bc2a28a1f1182005c17a8391100626ac6d28db30f8203e457f86e5023a061c78087ff085610ec78a8f351ec22b2c5ca845d1d7e054415382910322002c62d893114262c2c5848e2f0a8a)))) (q (q (ReplayFast.packedGroup 6 0x3cb4179cf0705110bbe72187d514850bae0f2850883d33aa475583ad06a20d240f442db9c5e0cf46b68db310ae09f415e8cbd1d12298c451825d1c6e044c16d8c3a85c3390c3ea8e2f18b6041c4988269067a287c521883b1ada2c1441b8f151e0636946d98d2b10ae360472282bd05a63a247548eab165e228c1a68beb11490b6e11e86750cd624641d68c2e805f38bc01742bd84fa3a7465e827914c6333c12e8d8d02263cb415e42d79e2a20dc72187d518b6041c49885451af22bfc4b1826f143e290c41d827d197a298c6b68da51c9234ac71b8e4511463a2474e8279199e36347968919092e17c44bf8bed1e0e315c0438ea91d562cbc4f8892d016e100c73642cd969e19144be8bb11cba243a163ca631b1a0b0e12e82c19e5a17c415ec919047904fe57c8987027e279215bc8e711d22e3215ac8b314cd0ac64598f1e855f178c53342898bc63c7a142cea31d7109f67508a4e84f33a8475c426f925e2852005c00b142909a64978a1284c3002c509425d9ebe29b2127cf5f140508f67af87da84773d8453642319ec2280a115cf610fb5005e00b8b04832f117c0cb42178c7a2bfa056c29d0159083e5ac83fa8417233457c41f3935a2bf20f5c5c5162107961f48af883c313f427d41df898e11aa0edc4c504f9075e5f98b0083930bdc02a41bf82ba23920dec6f90f6d057612d88c2807b2be40c1852d15f22c141be8ea91d562cbc0c183ad1246232411f803d0d8e0574518878281d303a41ea41bb994a34540838af9191e39ec5bf41b991d6228a0dacaff08160eb43a8871a83673d8457f89631af224bc50a89310a8a287c521883b041e38fc6c0857b1ac635b20d8cf6115fe258c6bc892f142a24c42a28a1f148620ec1078e3f1b0215ec6b18d6c835f2bdc094805702b5022e223808a83572d24145419f85922a5a0ccce2f134500f67548eab130e24ac01e41918baa16420c7c83b149905461a38cba827f261c36882bc827b38bc39741379c7a3a2209acd2b1c8904264bd888881e7197c367888a81d31774749840680870a8402140d595fe2acc3ac83b6802f19f41de8990800f001c00b8af71da101f626788d0805f38dc07e4017961204d401780170542001c03e8bf11616022406a8f3703be110402f88a70c02261431588bf0c2e0b1c283863f011e2cd44208419035a06a407480f312c2042206ac02f002e01f400380d4826b38ec581411d8bb20ffc68541098bb6251207ec8a31d11035641280fd108225b4150845d0ffa1d8c0f380650cbe1d9427288911476273c4f586631962178421b8d7f0cee263435587790f0a01ac46a87e7150a3c8458b407d805e001c00b884115c625b407c843b02f62d0406a85e100fa12ac1c88cad10bd03564b68980802f001c00b8af71da1034e3728a9b171e1c12028c5d90f9a2b6a00bc02f00a22c2402f8aff050a0e440698017161200bc07c8aff0dca0144559800701fa21045718441050a0e4406a813515fe000c500871b060218342758f79140903561d689631a56002c6bc8a15166a323c3668bdd1a66164449885451c5e287c4128ac11ec238ec740896d00c6117475f8da5021236cc68b87c1120e20ec6f68e4916de38dc52680d50b2e181c639821710ee0dbc4f58569111903567408d2b17ba32943718e3d1d123a8c0da8ccf0c2a03e47178c1b1a562f741d680d51ac617d206acf351d02270c41588b30af227d474a89f081a7133c4d582f51645005e00b8b08813f129c1538444802f001c0178017056e32c200bc007166a323c366802f17ba34ac6998591126215146d28db3089e03e457f8ac11ec238ec74089631af23afc79a8e2f0f8220ec0698e3b1d02001c2278b35191e1b340178bdd1a5634cc2c889310a8a36946d98aff050a014471787c11076005c07c844715823d845818c1b0dca258c6bc87af0e4632947a485831c922dbc033809f0252016c5008c490602353c0de8d4c813f3cd471d8e8117ba0eb404f8e891c7a36146b18dea81a7345c4838ded1c922dbc03380d30bb2179c74a81c91d1238f46c28d631bd5034e68b8e2f1ec23a0460d896317ba3afc65286e31c7a3a2475181b514a60f9c4e18d630be9027e5268ebf1d4606d41f38eb31d2a3a7200bc007166a323c366802f17ba34ac6998591126215146d28db315fe0a140288063108238ec58184470722027c0698d17120e37b400b89631af2019c7408e2f16de113c3e0883b01f23c545608f610dca117475f8f350ffe061c4608f01060228041d680d50bb20fc43f187cd15261d6c2f3811d0b2e14c43b38e03162e04f455881ad1ee504766f88e951d4103563718e3d0e55034e20d87af10822bfc37281bf037a06c430087b5052e31240bf8bf314161a9c35a86bb025e1d4c3a888db0ab62062028c007023a001c59a8c8f0d9a00bc5ee8d2b1a66164449885451c763a0457f8ac110822b8c3ea8e430dca0a144b18d7908ba3afc02880d3161203f455984cf1b4a113c6d98a431076042468b89071bda392405f806711463a2475181b514a6333c30a810b194a17641f885970f9a085c06a869a81a7034c584411d95ee3b42085cc8f0d9a2f746958d330b2224c42a28db31d02345c4838ded1c9202fc57f89631af2019c4518e891d4606d46678f351566306c7b087d51c861b9407089c3105622cc2bc8ba30b0a) (ReplayFast.packedGroup 6 0x32f4531823b022608ac48c8f2d1b1a333c4df82791d523a741a68e8917d621ba061c96d1af2329430e8aff12c609bc6958f35161210ec0038b05106e3c5457b8c1b1d7e2c2c781884107f6203c4988b8912b2323c7a48a0f007a15ec30282ef00f22b4c3ea8d790c3a2bfc4b1826f0af618141778e43110639e474a83f0801b2bdc5858b09160600340758b0916162bdc581800d1d2a25b47218007160a10ec1c2853d07c205ec2558cad124a369441b8f15194a187460d8ebf1d023c0c43888410faa323c1fd893104d238bc2ff8a4310763cd40618019165e04fc5258d15197a05745318d9f047636cc42b89bf199e36347968919045617c45698112818710ec0bd8cad13a9003657f800d0186066457b8063024e2c0c047851116122c2c19083230dca10ec0038b05070a1ebc0d98ad3099e1a9477e81d70f3e25f414b85630bbe29143008617130a027401b8ecf008a28cc4228a351dfe07942848813093214d426087fb107906ce57b806316160e1404f8803031a10d42b181d700d20a642a5874b04da0dac1af84a11725066679a896d1c86030c011802100322c245858b031d2a35e4652861d15fe258c137843b000e2c1441b8f1515ee306c75f8e811e063cc442087d507f6323c49885451c5e287c521883b027e345473d815d007a15ec03c8ad307e104fe213871d10bd030e5848b0b1606003457f86e515ee001c58287af0186018c09481770ac6075c14c847282530c8419183850c2e1ecc0c6898508ce2ebc04540c3994a18740038b0516162c2457b8c1b10820fec498854516063cc46478e951af22bfc4b1826f0dca10ec41b8f151d7e1ebc7408f031e6a0ffc68a8e7b02ba15ec30282ef107600f403c8ad307e101e679a8198807b35e46c18aff12c62bdc60d8ca51c3a358c159400d95fe1b94584843b15ee2c2c0038b05070a1ebc581800d00320084011803d00c6030c4ad80790fe20b241ea81d7052e22c43d98f05027e26142818ad31d9e00dc3cf80450bbe21844228a3280f32bdc03181270dca2c240038b0516062c2c24a87af00f2300c1ea81d7052e3b1452240c395ee2c0c585849500fe021406186a5059204fa01ec007160a2c2c0068e2f165e3cd46bc8ca50c3a2bfc4b1826f161210ec41b8f1515ee306c75f8e811e06390c42087d507f606cc4988b8915a6133c50f80d31486323c695883b1e92283c74a83f0801b329457f86e5000e2c1457b8b0b16122c0c3d783ff1a2a00f400682c905962fac1ea8129000e2c1430e810712622e246bc8aff12c609bc5848b03161638bc50f8f35106e3c541c28e811e062e54569836310060a0c33884e31b4a1f0471b8d2b1076253c722810c82533a040038b05194a187458187af16162c2457b8aff0dca0ffc68a810712622e246bc896304de38bc50f800d05962fac4658ded0af61f0441d8f35106e3c5475f8f031b4a034c7248c8f1a5638dc5b786e31b6a3a2409443d596160e142678803050504a674a811184fa3a7465e828507d901560e88506801b001c5828ca50c3a2c0c3d78b0b16122bdc57f86e507fe34540838931171235e44b1826f092a00f47178a1f1e6a20dc78a8c1b1d7e3a047818b3300aa023419d8e9506b2003456984cf1b4a034c6d98c8f1a561f040ae883b1c9238dc5b7827d197a298c11d8113045624647968d8d199e26fc13c8eab1d3a0d347448beb0221015660186e51616001c5828385092a04fc26786a503ae158c4c28503006e015402283d4801b2bdc061800d18062c2c5828385092a0d8c247809f050601bc0eb8297148a04ac0948bf90d3d04fe585838506c60634401854b0ac6075a01ec7d51c86001c5828ca50c3a2c0c3d78b0b16122bdc57f86e507fe3454083893117123cd46bc896304de10ec41b8f1518363afc7408f031c5e287c521883b027e2c0c7408ac515962b4c01e81b2827f2cd44658c8f141e3a541f8403d827e000c01e43ff88762c141c28495030e0fdc45484cf192a075a1fdc1070322345464784270e3a07ea0d9ce9503650ca6093808f0a2203c44118213008a2eaa082c0030f5e3aa44c383290cf2210c08280f08323041c45c819087d3292c1fd407f95ee018c581808f024e028403f83e914890fee65e89bf07db298c6678dda861f2bdc0318b031176242c04e83ed16ea232418783bd87a605cc1de43f19c5e34ac7408b0315fe35e42bd89631b06215c13e8cbd14c608ec089822b12323cb46c68ccf137e09e47548eab165e3a741a68e8917d6228c71b8e491c3a36944e985591a290f1e5818915174e056c0d783e7078d0fbe783833487db2bdc0948057035e0fa645b829703ad0f9e581808f06a60282109c08f024e084c61043d5919210a21e3c0651112193c28983bd8a0e0ede1a6828a876708ec7968395872a17c21d8cad714650b0e53482c28607390c3ea8e2f0c3a14741348d15020e0cf450f8a43107635b43d7823f0cf2060c6958a4b1c8a32f4710891f10ae26fc66782af04ba17c411e89191e5a0a24783822d0ffa315c36a8e9d12923a24647830311450b0665e885714c626fc12e8ccf1b1a0b021cfcba708a62c4c51b89828497092c115439982260e5648c822a87030f1c19a436d937e228c6678e891bbe0cd21b4c23d0be10cd67818b0505122fbc48c822b0be20c4624b82af106d0c1674e891918ae)) (q (ReplayFast.packedGroup 6 0x2bfc4b18ca50c3a35e4137844115ee306c5858007160a0e1475f8b9515a63cd442d8413155e38bc68a884d020e252c49889590a8a323c73d8a1f1022057401e87c116de38dc41d89bd053236946958e751c7a3a2474e8285199e05c46b185f482232bfc4b1800d15661b946bc8af7001e2c242208ca50c3a306c0038b051d7e1ebc7408f0302220a5c1488299054e1d6458c81d71b4a02dc67e86ad1a563cd456a8e2f12621a0c2a28db30f8220ec0cc8adb1096177c21b8c8f0f8a000441085831e9239245b78e3703a6000c4c38a4d197a07020e9ce2f1b4a2bfc5598b19016e306c30e8d2b15aa212c64785831c9238dc74089310a8a36cc5b786830f8220ec5828cfd16160e14581849501aa074c33786bb10ca30843f8808d0061074e68a80388223003457f8ab30222074c41288410efa06ba0e9caff16122c2c0068ab315ee003c0318441000e2c14581849503a2141c145834d101107060cf8e891b6a36146b18dea833f38d466782af0476044c11589191e5a0a247838c571d2a3a7201ccf031d2a09f465e8aff007234ac6bc8b0b160a0e147408b031cea38f474488c91d3a0a1466782af0476044c11589191e5a0a247838c571d520eb41a483511e822fe43c1419996162c141c28e2f0c3a2b5479a84411d7e3a045818b9515a60d8c456885b1686213468a8b6f1c6e252c6b18e4512b237ac6478d850bea38f474489f3050a333c74a81719e0609f44f88cbd010e0fba012c055004a35aa088c00f16062c240038b0515a60d8c57b806308822c2c1c284130616046c0378565014a2aba07fcad31e6a0e5205ecda50a7102d60b88b9d017a02d207ec61d1262160c6cf40c391722b52042cccf0701003e0068af71616001c5828b09070a2c0c007808901860c8404287bf152d02163438ad302f60a844b6882510822604079880f10a625b441287bf0ec6140c032850f010a1d92061cb0b001e12ac57b8b0301122c240038b05070a2494006849503a61bd40fe8f63015605ec150896d104a210457180f30f7e1d8c061850300ca144400087650c9e2b5c28289dd0cd9030e0bd82a108762c145a087bf0ffa232428183d9065e053416482d907f9003e0038b05106e25b47218ca50c3a2bdc60d8b0b16123afc5818e811e062bfc6bc896304de3a5479a800f003200840118b2f1c5e21043ea8f3107f634ac09f8c8f12623d2468a815d007a15142bd80bf110638dc50f82ef137e39e44518ccf14963a2430a82af1d3a08ec62b8f0705120cd45f780c2801f0034412896d16162bfc5598ba7016e001c5828b091e6a3a544b18d791c86329430e8af718363afc74088410faa3cc41fd8c8f1262151407f8ad3099e160c6d2844f0af639246958a43017e20ec7178e3701fa003a07fcb0b1e62323c79a8e9515fe258c652861d1af209bc57b8c1b000e2c147408f03030e204468a8e2f0c0a0bbc42b8e7b02ba20ec13e803d197a38dc4518e891d3a0a1466783351e0e021c4f88e6d1a561b8a061cad3073102164ee8ace801f3d24582883715ee306c6528e811e0609f474e8cbd050a333c157823b022608ac48c8f2d05123c1c04389f11cda36146b182b2801b2bdc5858007160a2c241c28b03092a10ec00682a102f612ac29e8b410f7e23244b6835d011e02141908617152e21f412083a9067100366958f35000e2c1441b8f15194a187457b8c1b16162c2475f8e8116063c0c57f80c31c5e00341918e95001e2cbc07f8ad3099e034c2278da5191e06447a48a0f1262367c2bd8e490f822dbc41d83e881ff2c2c717843b194a2bdc04f818d02ee358c16e87b51b4a0662007cb031616003474a83210646001c5828b09070a030c7178d79194a187457f896304de34ac79a843b106e3c5457b8c1b1d7e3a047818129001e05dc4de8d6305ba1ed4153851d1b4a15142ff8db30f8220ec0cc8ad308ce11d4069808b0382323c00186751a2a03fc088408596062c2c24a81d3033e0212088ce7516de38dc71e8e89022106667408d790c3a2bfc4b1826f0bfe14742a28db30f8220ec79a883716160e1458181870ffe10d468a8425020e35b47248b6f04fa32f4531823b0be208ac48c8f2d1b1a333c4df80eb83da000c0f4400d9616001c5828b09070a030c7178d79194a187457f896304de34ac79a88371e2a2bdc60d8ebf1d022c0c78181b307aa00346d28b2f0bfe03ac56980d3191e06447a48a0f12622e242bd8e490f822dbc41d8a4d197a298c11d8113045624647968d8d199e3a544df40eb960a2c0c58583851c5e3cd441b861d1d023c0c1b1818710063a5468a8d63020e147419e834304a500360068007160a2c240618e2f15ee018c6bc8ca50c3a2bfc4b1826f1a561ab478a8c1b1d7e3a045818f0307aa36942ff830115a6034c64781911e92283c4988b890af639243e08b6f1c6e20ec5698b0b160a38bc79a88371e2a2bdc60d8ca51d7e2c0c781896d130210dc40e80eb160a0e1424a83f709d6066445440eb9a2a03aa180cd790c3a2bfc4b1826f16160e147178b0307aa36942ff8f35087620dc24a8e8106c6061c60788031d2a345411c8d63020e391405b851d1bd60cf41a186711b0a2dbc71b87c11c7a20ec744827d1d3a32f4142870084a719c4129428384760e520f2c22b0be106ce17a8c0883330c0450040eb9d022c0c74a803904fa) (q (ReplayFast.packedGroup 6 0x3a2419480b19a2a3afc584800d15fe003c0098007160a004441b8f151d02329430e8af718362f3c6478191126215141348d7912c6204430282ef10762b3478180b71d2a09f465e8a631d3a0a146678d8d1e5a24644b2811312fe2fb4783808713e239b469586e280a33a04584800d179e323c57f8d2b1e922bdc60d8ca50322283c01e8007160a003c00980111c5e061c68a8f351af21874498854512c6204405f8ebf1e063a546b182d6801f003456688410b51003600689710bb2003c5698980801f003c58480c11616001c582838516061dac0ff8686801f2c24060800d12e217640038b051e062bfc37287cd0b2e02c457f8007160a0304585800d16121c8c42d8d150882104c17a884d070a200c372897116063c0c69583c91b4a0144407895112b2323c12d890700a6003a058c0b11566329a058cb0316162bfc3918d2b10b634546518e45020e110420982f5109a0e1440185970f9a1b944b885d91da2203c653895106262764007ce8116162bfc71789631af21c8c42d8d1518b609bc2ff89310a8a36cc3e0883b15962b1479a85d91d7e3c5441b8e95001e2cbc5258cbd14c608ec07f8f2d1b1a333c05889be801f20dc78a8e2f16162bfc39187cd12c61b946bc800f1bda392471b894f0219030600689710bb22c2c0038b0516120e1475f8b031d023c0c42080c1165e04c46e1812310e2323c36682671d2a3cd46958137001a001c5828b0316161254584838510820304597812301ea17644b8832104ce044209bcca3121a064450789311b3e09a409b805315ca38bc30282ef10ae20ec13e89bf197a333c19a8f0718ae3a7474488a30f361a1a09bc6cd032224c45078d9f16162c141c289d70d0e061c6b18da50ce2345431d81bf05de2df403c41238faa390c75f8b0516163a0457f87231e623cd474a8053191e1b340c38e2f1a2a096c0d840c1961210ec5848b0b000e2c141c2800d0bb221044b88b03092a030407a82670642104c091802d152e1a1a091ce811c861f545848b0b000e2c141c2800d0bb221044b88b03092a030407a826706423afc4388c8f0246328c09b8e2f1a56014c43f86cd0836109c68a825b1252287c521883b120e10946bd84351e6a3a54781829d02e20a5c34e417182e202dc5f4885704fa32f44eb86870d3a358c6d28217054612dc71b80eb1e8a091c1b241718b1a1a441aa8626826f34ac36687d51c862c2c0038b05070a10ec46089d70d0e05ec25581870a7a358c6d28a97195a34541f0851d005a050c5f5825b120e086c05e863b15ca290c03c4123961600342ec8b0312e2001c582849516120e1442080c101ea099c190811196161efc5c340f59ec6317a060c7d51c8625c42ec8b0b160a3afc57f8d790dca258c3e6872319623cc444d8ac51596323c4a886cd04de003c02981871c5e345412d89310a8a287c5218d2b120e37b42bd82c500f1014e4128222801f2bfc05b8635196900365848af7001e00340318762806326145818b050f66140c01b8053008a141c165828b03120d2c1a283b517f2057c0f783e2801b25b457f8963001a2acc3728d79194a187457b8c1b1616001c5828ebf160612543d78e811e0600c400c802100462cbc0478127022203d414b829903ae2b6c4258da50156113c3568d2b0bbe323c3e284371e6a06447a4894d10be20847178931141e34542a2857b06ea1f045b78e371076293465e8697117602741a980c1067236543f887491ac6145c4e488df1e4e361409b819e81eb2c2c584800f0062044457b81270a22008c010801900c600345818123064203d441c412395fe00c40888b0b1612003c57b81270a22008c010801900c600340038b05070a2c0c24a812305ea0b2416f8b3306a622ea0a9c3e71175048e57b860101eb2bfc55986e515ee1ebc4c085df0bb63c14522815b013a206c41080f50a122b5c21b86dd0a1e19cc3158114822300c40118aff12c6329430e8d7904de003455986e51612003c2208af718362c2c0038b05070a1ebc7408b0315a6106c42d84131c5e28c468a884d020e24c42a28a1f02220a5c14c81d71b4a34ac6d987c11076048c1918e9502e234fc17d86b3170611a4432412395a62c142208413109a2e5458f802307ce066445d881b05f504465858007160a2c241c2800f15a6110420982f500622bdc4de80398046008400c8af717422aba018caff12c6003455986e51af22bdc007806316121104652861d18362c2c0038b051d7e1ebc7408b031e06044419183211d2a08e405b8cfd02e226042ef85cb191e0644498854502460a5c1488299054e1d640eb8da50b06113c56b8d2b1b66392479a88211e921f0c717883b16de38dc13e8cbd0062000c4c381c080633c0c74a827d197a34ac60d8b0b160a0e1458180311e823b343c184271a2a00e2091cca50c3a2bdc60d81111d022c24006800f16162c0c1918e9506422bfc5598063088208e405b8007160a33f40b889810b96323c0c889310a8a176c3728ebf1e06074c2678da50b06113c6d98e491a56074430087c310763cd47178b6f1c6e09f465e8031000606bc091881b02a5074e0888b09001e2c2c58183231616001c5828385155e2bdc4de4153813a054a018cd7915fe306c5858b05070a2c0c24a8e811e060eb428389bf0596333c01882af1a2a08ec73a81131c7a08ac744830482e3) (ReplayFast.packedGroup 6 0x34540ae8d9f18ee1e5c75f8e95016a2c0c008849500922a0a05ac8371e2a09a41ae8e811e0608b46b181bf123e1814177883b016a066c0828a4b1e6a0b0205ac43b000e2c1441b86f3159a1ebc308896d15ee21043be837d1836329478188c9080e3b5c41385dd094a12c45d38f35086a02dc63383030706056a04acae31286004e00985b480bb003c5848007160a2c0c025800d0de62b343d7861112da2bdc420877d179e0d744a1879702920174288808f024e27ec0508727049a094404a8045045a327c1e28aad0c9e084a02ec841001a2b344b68007160a1bcc584837d16060d745e78af70efa003c3d786110096250c0bd843b00ba1334128805108762bdc5818b051192101c76b88270bba129455683c7025a04ac5fc804e80bb2c240258841001a2b344b68007160a1bcc1be8b0306ba2bdc3be800f0f5e18440bd843b03be2d0421d884115ee2c0c46484071dae209c2ee84a509622ab421a8c67078d01460cd80571dea03b2027c0b51ad5012e420896d001a1bcc56680ab0096014426885b48097013c7408e430faa00345e78c8f159a137c521883b1b4a1bcc3d7800f0c22329430e8af718360644498896d10821df4581835d000e2c14584837d1e063c5441b8e9500923afc79a805d003200840118b2f10ea068452580651a2a32f40ae8a631b3e09746d98113047a24647968d8d199e26fc05f804b017901760068af71612003c0038b050f5e1bcc1be8acd0c22013c0248f350fde254475f8e951e2a369460d8ca5179e323c0c8851b0c3a3a0402e85dd15422aa454a8ed7196a35ec49488c91b6603fa02ecb03001a2bdc584800f000e2c143d786f306fa2b34308804f00923cd475f896d08763a5441b8f151d02390c3ea8bcf191e137c521883b1b4a306c65281911e062ab407a88c9080e209c5d380b701fa36cc42b827d197a298c12e8113047a24647968d8d199e26fc75483ad064e3d041da4051802632c2025cd3504e901260bd843b12da2bdc56688410efa2f3c581835d02ce11bc29e8cad063e0f84171863f0096014400c808f10ea04fc078805d0091014621d817b195a2752027c00d0de62b34055884112da014402784d10b6903064ee8e850d39013e0288da5001a1bcc56687af001e184457b8c1b194a2f3c647819112da2c0c1ae8007160a2c241be851b0c3a3a0478a817b1d7e1fbc4a88f35009e17745508aa9152a3b5c65a8d7b125236cc74a80ff0219013e0608b03001a2bdc584800f00a23cd475f86f3159a1ebc308896d10821df45e7835d01ea04440108023011e047c09389fb10ea06840788209040a017402484d7009e1372088c6f3159a001c5828b03155a10ec41b8f151d02390c3ea8bcf191e137c521883b1b4a329430e8af718360644498896d10821df41ae837d1e06232474a84071dae209c25284b1078e04b40958bf904be358c68a86f105b50436464808f046e028207fc007160a20dc72187d5191e137c521883b1b4a2bdc60d8ca51e06010c68a81bb017e0af47448d2b037103d621d80f481832c0c0068af71612003c0288f35159a1fbc4a88ebf0876001c58288371e2a3a0472187d5179e323c26f8a4310763694652861d18360644498837d0a363c0c0c38d1502ba367c6d980ff0bba2a8454a8ed7196a0f8405e80c1017e293465e82c31b1a333c74a89be81ff01446b1800d159a001c5828b031612061c68a8f351d7e32947408e9505c103d657b8057165101467408e430faa00345e78c8f159a137c521883b1b4a1bcc3d7800f0c22329430e8af718360644498896d10821df4581835d000e2c14584837d1e06004475f894300263c5441b843b0d3214f46b1882707c20cf46d980511af63cd40c38e2f10ae06ec71b88a31d1203045268e35197a333c5318d8d1e5a24644b2811312fe2fb47838c571d2a3a72060c61900ae2ca2028caa902a606bc464400f994a2bdc60d800d179e323c4b68acd1082001c3798b091d022bfc554800f1a76030475f8d2515c6250c32881491a2a31dc74a861d032224c42a28d1502ba15ec79a8e2f10ae0142060caff001a2b3400786f3155234ec0038b0512c6329430e8af718362f3c6478191126215146bc88410faa390c7408f031b4a137c0558db31a56290c79a8f491076283c72480bf1d7e2b8c3288f15106e3a5415e8e89114638e46c28d63056502c659780b680a3390c3ea861d032224c42a28269143e290c41d8d1502ba35e46c18b05106e3c5457f89631e060af474488a31c6e38746b182b2805700345818007160a2b3457f81dd155234f433a80b717d6232411c828b0302073c1e9400f801a2bfc5548963194a187457b8c1b179e323c0c889310a8a35e44b68b0306ba2c2437987af1d02001c58280111022003c116805102ce0c8c060879702921e2c6b18d151632237c0df8e2f10ae3cd44608e1d1c6e228c74480b1011e049c393804500561b14281815f02ee0e32060ce95001a3afc5848aff001e004c6bc8ca515ee2f3c647861d18360644498854512c600444088007160a3a047818f35030e38bc42b8d151ac60b5a028c051001a2b345848aff001e001c5828011045a35e46528af7179e323c30e8c1b032224c42a2896310222c0c0ee8aa912da21043be835d0de61ebc740879702921e2c6b18d151632237c0df8e1d017e3cd47178e371146))))) (q (q (q (ReplayFast.packedGroup 6 0xa6441c837d0f5e2bc43e88a31004100c6006801515fe2b340038b050de62a9457b800f00c62c24220837d0156004c4678bbb02360274295803100222b9c42685a8806316d422f87150b6500ae57b800510361122012c7970f122eec2cd809d1a8100865ec82ea80272b342ef8012802b003c00a8bb715ed005657b800f00c62c2400686f3159a001c5828aff155200540348021024e22dc79f809d0f16212416e402195ee003c031800d15fe2aa45848441002a08e40038b0516062b340ee802104a22bdc14c8007160a01a4031844106fa2b343d7838b107200945668dad009a3cfc2e58a0a804b00945188af70532001c1df805518a200140af896d062e260428487971dfd0086584800d1606001c5828acd15fe003c7178af700c62aa42208015047202dc06b81df053201a44b18ca50c3a35e4137837d1082008474a8af1086a345475f81fb020e39ec64789311bda15142bd8a1f0f823cd457b8063000e2c144588129005500865848015000e2c14006837d10822c0c5668aff03ba003c7178af700c62aa42208239016e035c0ef829900d2258c652861d1af209bc60d81b31d7e07ec64781911262151450f8f3510062bc421a8d1502ba3a542bd87c1004200ae57b8c1b194a05746c180630882001c695883913a6387471b894f05a63aa475580eb069a0d84715402195ee0a6404f854b091a09b42508b9318ce0d7c1e14015801a2bfc0038b05106e3c545848ca50c3a2bdc60d8acd1d023c0c6d28d2b089e00ac597801500223afc0698c8f03223d245078f351262367c2bd8e490f8620ec7178b6f149a32f4531825d022608f448c8f2d1b1a333c74a89be802b00ac5978021001a2b342278d2b1b4a001c58288371e2a2c2400786f306fa329430e8af718361ebc7408b031e0638bc00a8297044e3cd440187d11d2a323c75f81911e92283c4988d9f0af639243e08b6f107629344df8cbd199e363401882c2802b001c5828af700c60df44588039002a2aba015c00d159a2bfc2278d2b1b4a001c58289631af220dc78a8af71612329430e8c1b1d023c0c717802b00223afc0698c8f03223d245078f351262367c2bd8e490f822dbc71b883b1d2a0af47448db51b0a358c159402b961200345818007160a2b3457f800f1c5e00842278d2b1b4a2aa46bc88371e2a2bdc03184410de60df4652861d18361ebc7408f03047202dc56a89310a8a36cc3e0883b00560a5c1138f351006061c3e88e95191e345475f80831cea2dbc71b8db51d1200c415e402b9d0200345668aff089e2c245818007160a003c7178da5194a18746958af700c62aa42208c1b004208e405b8ad5126215146d987c1107608b46bc88371e2a0df478188b11072011402d804d1a2a00dc37886171bda3a5475f80d31c92323c5b78e371e6a00aa022caff00c626e40bf81d1155208e45828acd03ba1bcc3d7850718a20efc002815f062e142430687f5155e3bfc3a4852b00e61e14384861a806311fc30b846f045d00ae73a8a510579008657f800d15522c240078007160a1bcc1be851b15ee2b343d78b03036601140088d3b005600640108023024e00c414b88cf18921e942ef86ad15ae1f1422a8451009625f44b78935197e2e3404e804e80632bdc0318acd0f5e22c43d98f3f1e0a056c2ef89850a0611542dc83b0805700343798aff16120114566844f1a5636940038b0512c62bdc007844106fa329430e8c1b0f5e3a04717802b15aa24c42a28db30f8220ec0188297044e323c15f8e4916de38dc0088acd052e089c6478f351a5636946bc8f491c5e2c1441b8f1515ee306c6528e811e063afc74a82bd1d1236d46c28d63056500c600686f315522c240088d3b000e2c14581837d001e06cc56680ab03ba2bdc03184410f5e22c441c87b3006236b402d81af03e23cfc22a85df15ae0124282404f8ad21d1a025c94d02a5012633981148063018c22081d1107222c45828b0303662b340458507004a0efc1038a3100620234051404592da2bdc0068045000e2c140078b090fea21341be87d1084a10d41538291159a2c0c4a68049011e02841a7804a80931ebc57f8af7001a01140038b05001e2c2437982970fea2b341be88cf0bbe1e9456b8c490091012e1a38b1480932c0c56681dd1552110457b830b061220743bb8049033632fc04e890a80932c0c28383b7117501164b6800d159a2c2457b800f160626040038b050de60df40d9806315fe22c43d980d308821ebc1ae88030a06011457f878505e222b2022c07f16060d7456681dd011a0cec3f88af70fde33c4420898106fa06cc3d98aa9088201240cd81af18d6310c43680450616107443240499e0a23240b983d3104e0c3a007c00d159a25b4420800f00120252007c04b001a1bcc56687af001e18444b68af710821df45e78b0306ba001c5828049003200840118511011e049c4fd887503421c9c12880650b52011411687970d8a0f14339864f14d62074444404980ba003c0bd8b090876001c5828b030096077c00686f3159a1ebc308896d15ee21043be8bcf06ba0df44a1879700921334128805108762c1446484071dae209c2ee84a5155a013c2108c6701da03bc022832b08510126652861d15ee306c0068bcf191e06444988b0900962104566896d000e2c14379837d0efa003c3d786111606077c02e89430292) (ReplayFast.packedGroup 6 0xc47178e3711463a2474e82850bee0e1421a8f35104a2c0c42084950fba1a5457c803f1d523aac597801d007a24b41a6843f047e000c324806b0a0e1fc40328ed48083333c62b8010807f2c740088ebf18ad00f657f8ab3000e2c0457b8299018e060c0d74025806220940038b0115ee0a640638b090d2a09fc2318af9145e133c5b4896d0cfe210415c80250faa3cd46528d15020e13c4740861d12622dac33880bf0d1e1f0c41d8e9504fa1f7457f881512c635e437a8d631836369c7178ebf1c6e228c7448e9d050a003c6678613056a08ec5cb822b12323cb41588f071e123c046958039191e25645758a49136a2dea01cce2f1d2a390c46f80af1b0a19d47a281831a6100c6652800715ee118c68a81070c3a24c45808b09099e2dac0638b690ce21a3c27887c304060a643258f35031a38bc75f89a31d02001c5808b09099e2bdc0638b6904060a64325818d194a118c68a810709e238bc71b88a31d1218744988b6b0ce202fc75f8f350d1e1f0c41d87dd15fe258c6bc8d63004a00be78a8da716023a5413e8e9d050a003c6678e0b0c2629a400a823b1e022e5c015c8370495009668a8ca50269005674a8f151d3a0a146678d8d14d200541414021862e103a00ecea91d560d241a88b928037039c07183b9105d006653183b2802b3c547968f2f1e4a3c9c5ef8f1907e624f2008cf0307dd003e7408b0318ae021c7548eab165e27c41a684111e89001e71d8006801b1cec39e890a800f001c582800d16120df2006c00d15f2001c582801b001e17644b88b09084e110401082f91285003e008800d15f2001c582801b001e2bdc58484270882017c01082f9002a2bdc15080630132047408d8bba802b005400e8b0b01b226644cd8a6a802b006c0068af91612001c58285850022026c57b84410542018c7768175130a1cfa008c00d15f2001c582801b002200847684011801a2bfc00786e515f2001c582801b002a2c24213844105f22bc40088f3d133626645354015801a006c57c8007160a2c24213844105f2008439f80251962176c5818019000e2c140068af903f616141858014804b2c2400d8007160a003457c8b0b084e2bdc02f801d0e7e0bd42c2863f08822c0c24a8063001e2bfc55985071502071450087b305fe048404e80ac803b2c14581849515f2008c00e81c50c2d00865698af0803b2c0c58282cb0355006e00d801d1082095a00ec841003600744b685d9128500760068af916122c2c0038b05084e1c7200dc841001e25b400d8acd0012025200dc00d1a2e316c652810712622bdc0038b0516062be44208b09001e20944b68e4317ba3a047818b0b003601f41508ebf1b4a3a543ea88711ac639ec6b6833d187618ec6d980bf11061f0c73c827d197a0084569801d01e605ea010cb0b160a2c240ed84271e6a209478184351306106c1c78e2f0b6e222c21f8315007e38dc44b8ac906d9006e0108b0b1d7e003c57f8963001a345c62d8ca5020e24c42a28d79000e2c141348af718362be458484271e6a20944b68e4317ba3a045628acb15a6210420d8bcb184a323c73d815d102200f430282ef017e34ac41d86e31c72392c6388e8915a62bfc4b186e51af23c0c3ea80d511261e343e38da501a203845268e350035008675f800f15fe2acc372800d1a2e316c6528107126215145848af916162bdc0038b050b0a2f747408f03030e10ec26781b51b4a1bc43418db31bda0bbc724883b017e293465e81fb0215007679a8897112a28042008183137e333c157823b022608ac48c8f2d05123c1c62b802f1d39006e4f98cbd0109003e0038b05001e0df4584400f801e25c42ec800d15f2001c5828b090876109c2f240138a0e097c24f8196801f001c582800f06fa2c22007c00d1a2e316c6528107126209a457b8007160a20dc78a8af917ba3a04781800f159a004c00c801d003e38bc58484270086082c57f8d790a8a358c6d286f112c6287c6b68deb1b6639246c287c116de38dc75f8e3d10763a2479a87ad1d2a0af2009c00d15f2001c582800f1612109c3d68012802b2bdc0938023160a109c03181a100f632fc1ad835905220a9c04b81570201004e57b8acd12da10ec0068af9000e2c14213801316060d7437980150b96179200ac3f7160a109c21d87930342127c0ee8ef7032d004e2ed85e4801f2bdc0068af91606001c5828b0b092a003c2238b09084e076c02f80130032280402081e3038a0c6c18e81c30c2e207c0d9889d0d521ecc31584c900de0f7403b83d680272c0c0038b05001a2be457b8b0b001e2c24213871d088e0be455583f712da217a007cb0b001a2be45848007160a109c38e8b0307ee25b47218aab1a2e32940838af7183620dc78a8bdd1d023c0c3ea88411e6a061c75f8b35099e323c73d8da502ba137c07e8db3148620ec0078043027d003e57f8d791c92258c03380bf11463a24377400d801a2b346db800d0de62b345818007160a2c2400780150042004c034801b15ee2b342868089028e16d42f08bba8037006c2678f3d1336266421b896d1301006e1be8af700c6110438886ec80271bcc56687af0c222bdc03180ab00262eec00d811a804300345668007160a1bcc00a8aa515ee003c0318b0908822bfc114803100d20a641ab8239071600940158021099e3cf44cc843712da2602010caf700c6)) (q (ReplayFast.packedGroup 6 0x31c4a08297006e0aec5818313009500660038da71a2a316c49885451b662be42cb8b0112f6098c3078b69018a358c6b68e4900f21bac55482a914ca00e4653852d06ce304a007c00716022c2426787d51c8638bc6d389631af2345462d826f0bfe290c0028041191e096c49885451b66360473c8af91d7e165c460884d072210ec79a897b1d2a00642ed80c7019a25040e58ca316063a04695885704fa006c58189631b4e2c0437a820109e2152c30b8d63001e052c0a68465155211c453e8b3306620f5c0c588f90a9e32a43ec401b95a20c4c14b80370576012a00ccaf90cfe001c5808b09099e1f547218e2f1b4e258c6bc8d1518b609bc2ff8a43000a0104647825b126215146d98d811cf23afc2cb87ff14620e4479a897b1d2a00640038b0116122be433f84cf0faa390c7178da712c635e468a8c5b04de17fc52180050082323c12d89310a8a36cc6c08e791d7e1ffc51888c1109a0e4479a86f509e204f4012801b1a2a0104647825b09e204f45808d630dea2be475f84cf0a16175c01b810f0a961ee434a8d2b029e052c740827f120e3a2401784651206153c198401b8086001c58086f51612369c68a8c5b000a133c0208c8f04b624c42a28db315f23afc6bc87ff14622304426827f003609fc37a847f08ca2aa446c8903143a236c306854f128d006e0158953101a006a021c8f50e2e010c37a859712f611c441f8bf5038e0aa44138044808700ac4a98a3710162d8c0f080431122012469c401984c6183c5b480c5006e00f46b18d6d1c9204f4012827d00962aa400c404b94ca372401c4049953a2ac433040459a86304a015c25b09e2390c5808b09099e38bc6c0813d004a3a0474487d51b4e258c62d826f0bfe290c73c8d631e6a00bc695890680330c4c5818e7f123a0062007ce8110ae04f47448e951d3a0a14667861316063c54721801900563aa47558e0b069a249c387800e8087165c50e8e14808316fc506403f84620792015cf1514d2005411d8f01005617c200ccf151d2a23c44df8ccf0c263a2474e8018807b0b9c5b386c280733a34490403792f6175c29d81628063174c5a8400595ee00140038b01018e2c0414c8b090c96133c5b48203031900160038b01000a133c584401b8e3228bc5838bfc800b006c0038b0115ee031c14c800508c62be44128b0916d21a543ee86f504fe2bfc0138ab317220e144b68841073d009e3a88dcc8037006c584800716022bdc14c80c70d2a25cc0028a7f0fba2bfc13f8b6908fe118c01880371609006e002800716022bdc14c80c70fba2bfc34a827f16d21bd42318af9007e32940038af708c63454083868f1b4e18744988b01018e0a646b1833d1b660bbc5848b6909e2390c441801b000a247474a8a4b007a116c23687dd15fe1a5413f86f5072210ec78a8af9106e04f40b787d5045a271c40689bf004e001c57b8463000a2c040638b690dea0a6434a827f101a1f7457f8af90e3200e2013cf030bee298c01c8969150e2a2c7818837123a3a5457f89631af23c546b1800716022bdc14c80c7183632946d38511123615d43a9812f0192122c558815f004e015c2cf897d1176209c1f5817f0d4e10b43ef8b250a5e323c46f8d851e8a3a2c74e8b1d1b1a3cb41188b97045624e45f68f071d7e315a01fcb05151a1c646058a2f0ff1009e46480270dae05f41da403d800e2bdc2318b01018e0a645848b690fba2bfc34a827f0dea00140188b05151a00da01cc905083500de6058af90e3224143ff4031800e2c0457b8299018e1f7457f869504fe2da437a8391000a118c57c822d101a1fe4119857512d204bc25782cc804b1f544e3401b8faa39e200cc01518ae3c047058837003100160038af716020a640638b090c96133c5b48203004a11f43768b09004a00c4048800716022bdc14c80c7099e1f7457f8ca508c634540838b6909e23a0430e893116d619c405f846508fa11fc34787c31076258c6bc869504fe358c57c8c1b1b4e3a5411a820d001225b4412827d0a0a19cc3ff8f351a5610ec5188e45115a006c717884d191e1f5415c8e371d7e16ac44c803d0072228c4df8e89199e3a74309800f056a3c241588bef110e3ca44fc80051e0500c6652800715ee118c68a810716122c0406384cf16d213c4740861d12622dac33880bf053200145828e2f1c6e228c7448da70fba2bfc4b18d63183635e457c8695004a11fc232822d0036323c46f8d851e8a27cc1428e7b106e3c0c78a868f0f8620ec74a827d13e217dc2498a631b1a3cb479a88871d7e2fb40078f06800b001c5808af70532031c584869504fe00942318af9099e2da437a89030a9e1f7457f88d90ea219fc55b843b08ca11f423f896d0f5a22b4518884d11b63084296860d0d42001440b80651c5603dc0aa40259612001c58084cf004a2bdc0638b6904060a64325898508821a54577820f08c211ec01b81c901be036c072833b067e29141c581851dc10096652800715ee118c68a810716122c0406384cf16d213c4740861d12622dac33880bf0d1e1f0c41d8e9504fa00c4412829912da0094582838510823c0c3ee8f351c5e38dc4518e891d3a0a142fb803f07ea16dc75f803d008100fe0128f03194a001c57b84631a2a041c5848b01018e133c5b484f11d0218744988b6b0ce202fc34787c310763a5413e8299160a) (q (ReplayFast.packedGroup 6 0x25643f28af7128a17046ab40ab95ea25640de862f0f8a17f433b8851109e2bca051c8151609027e53e8a9b199201e4537409b812a333a04cc8371e01025e4f989ca812b378414240919d2a09f2034cc8d194601a4159408b830e2c22044cb7915fd021e2df8168810b011c46f4083955223e203ec5bf190601f403fcce3042901f65848441082621342a440779612110403b407b8a3a09a203cc21d043217243bf4077930a104a039c30d06160462034cc8d06f62bd200dcf07056201a400d823b1e2a17c440a824a80d709547444069855e29a440a8f1480cf3c0c5828f0705622fbc48c823d06222e5a030cb0b0dd6017202fcb0b1ab501765858aa919c9016e3a9832d0ac1015e5858aa90f4d01565858aa9148d013e0f1804e80a3041c53d825a809f0a64183404d920e29ec722404b8d9a29ec30e40499e2a2c147818837058d011611e8b9680433aa47558b2f069a249c5f5802080872bdc6528c1b037d00f614c89bc80732c040fa8d58805f304c5864025844a0f32010c7310805006e5268c57197a3c1c5348f191e5e0a0a00ac10310c5003e2f487f8800b030c12d400380360014001800f000e2c04584801515fe090c55985970882133c4b88273007200bc2a68ad10e060334065816302fe22fc62387d10cd206944e0401b95f20014001800f000e2c04584801515fe090c5598597099e00945828a2f0cfe006c2e985d70072304c55e827f0a1e1a2c3738a050e0618341018249062e1bb424d88388037009458280050006001c5808b09002a2bfc2cb84cf12e2008456882970532006a017cb09099e080410186ed073a2e12010caf90cfe28bc00180071612005457f8ab3000a165c00784411602133c37a820104061bb44c28397073a22fc0e688c700c202b40178af90cfe28bc57f800716020a6447a8a3f004100be01787171d96008613f8020804b000c0038b09002a2bfc55980050b2e003c2208b01099e104c17b82f50a962b44381829705321a2c0124017802e1e3a017caff0b2e25c4017403995fe176c60987170d162ed201bcd7b12521a4c530402f85762c1457f8ab30b2e2ae47088aa31036189425e890e804b2bfc2cb89710486304c00dcaff156623745da4003800e2c0400184cf1611005e3e587d7162d000e003802500062bfc6a88b088007000c012800512e2003c22380071602165c568829705262c2446087ff0722213451889531296176c132854d04fe2be400b8025001e230458483910ffe111c00d85dd11de0e8418483d68037000c0038b01004a2b441498299000a25c4460884d12a6252c2ed854d15f2043c3ff8a310b2e006c5328dc8802f2c145468b63160e202c38c84990a121d7c75685dd06120f5a001c025000e00dc5818025000a25c40078447000e2c042cb800306422b4414980170a9a38242ed839b02ee27040b183130e06311c0d2841a802f001c58080251606000c1918ad1000a25c40078447002e2c243ff818d072205dc4e0831317ee209c1e78195017200bc13285db10f6058a01bcaff1aa22c22017c277085e05b40b04017800e2c040128b0300060c8c5688293000a165c007844706fe0c4c3818bf702fe209c1e787ff1b760e944e04003800a165c581802512e2003c223800716022b441498b0911821ffc1c882f506261c0c0bf80030a9a38242ed89c102c606946234003800a165c0018025160a22f40038b0116121ffc5188b0307220c4c57c867f002e2b44149870302fe003c46082f5109a0a3414d8299052e25c422388f917ee209c1e78cdf033a065460f8037160a2be433f817f14622c0c13f8277198a2e4c01e8377085e153c1a4840908620ccc0178340806f09942ed81631296329c3c786e906f23ab4400885d06de1b22017c2d5059d00ae49c803e802f2c1440388ed1322136c4874003800e2c040128ad1051a0a6c14980050b2e2c0c4b8800f088e0dfc24a8a710626120c25087030dd62fd40bf8039104e000c1e7801707b6307a012c00f000e2c0410082030319006e14b8aff0b2e242c5eb8039179a0ba447040199ba6060c6b3401796060dfc24a8c0f17ee23e441383e711920ef2007c005000e2c2400a8aff001e014a00acb0103f23542007c0050b2e001c5808b09099e0e444bd800f08c6006c37a800716022c24267800f030e2c1413987ff146223044268005002a254c4a08a8d10162c1c4ce801717f900560038b011612133c460884d001e001400c84f1027a1f547218e2f1b4e258c6bc84631946187413785ff1486358c28e85451b66360473c86f5030e3c0458282731d7e165c1c8843b1e6a25ec74a8b031d02215c13e8cbd1d12005423f8465155211c45fa88f9104e0f5c66f818b02fe21243a282970ea2383406787d90296324200dc54d15a2176c4a08297006e0aec58183130095005e38b80168033001c2318ca30c3a2f746958ad4801f390c0038b011612133c3ea8e2f1b4e258c6bc8d1518b609bc2ff8a431d7e00142cb87ff14620e444bd8041191e096c0078019001e2c140038da71a2a316c0028b011612133c0208c8f04b624c42a28db31c861f5471789631af209bc2ff8a4315f23afc2cb87ff14620e4421d897b0dea13c403c847f08ca2aa42388bf511f2287441383d719be062c1d1817f0e8a2ecc3a8860d0ff2000c5818c011665006600c8ad10bb6) (ReplayFast.packedGroup 6 0x185c27a855d090900ae57c852f1e6a3c540b787ff14623afc3f08ccf012e3c9c30982b51c163cb448c803f14aa069a00ccf1500222f7c717801b1c86369c57e80ad160200040fc8c8d0d9a358c28e85451b66360457d8d2b000a13c409e8e37075e2bd437a8aff173e3a0474480950faa01ec2ff8a431cf20244667861314c608fc4b18d7916b23634796802b1e523c6478380971e8a3a546c28e9d00d2013c00c401180361f547218da71c5e32343668b01015a00046b1807b0bfe290c57e81f90a3a15146d98b5915ea00445848f35070a00f432780551d7e21044b6804715f23454596807104b613c44d183f50fd9015601e864f000200440568b0116b22bd4420804715f22cb45188afb0f59011e5848afb030d00f679a801b0faa390c6d38e2f191a1b3458080ad0002358c03d85ff14862bf40fc851d0a8a36cc57f8b590dea2bd42b9858f007a2be468a852f0f7a096c02a84f1008e3afc4ac896d134617e44128ab306aa245a023cafd007a2be458080ad00021bd457a857303f22bfc3a9856114aa00a201ec00100222c2458080ad16b2061c57d4011960202b40008afd03f21bd457a8b050022210401e401190823a04008801b015a2c040008b0915ea2c145ac8067072100f64af8aff10ce00f2008c07f00361f547218da71c5e32343668b01015a00046b1807b0bfe290c57e81f90a3a15146d98d811cf22bd458288571e022bfc4b18d7916b21bd41198055130e1ef457c8d17052a04f474480111e8a011c6c240119e6a3afc0084047991a011a008c095199e02442fb89f3012e004203fcb05003602b4000847d16022bf40fc8af516b21bd403f884100cd01fe57f8aa900aa2c6413f82970d2a1704506406792b225b409d8867183101562b98bc2808f2bec69580d080032bd4000807f005325643f7400196162bf40008a7f15ea15dc4af80ad0dea00a457c852f0bf61ef46688b1b0ac21c1c32788411e163892014c00116162bec57a895f16022bf405686f5161200a40008b0b15fa02b437a8af500aa1ee42b7804680532bfc5aa81f70f72250442085c50b9222ac0d18a47005216643fe843b19b606a420d40478b92068a000c0ad0dea2bf400d884115ea2564585896d11420004552800900923c0c32886671e6a2c243f78ac3158e20941568ca51d7e3a046d38b010faa390c64686cd15f634ac0028d6312620cf431d8db31486215c41d8091197a02140238afb15ea2c2c584896d12b221040008aa5015a1bd4450800915fa01245828186808f2be468a852f0fee241c02381bf16fa04f47448095199e019c04b8f45036e30ac29b85cd0caa3614032843d18220aca042cebf015a1bd457e801b10822bd44ac8b0b12da22840008aa5001201247818e810faa390c64686cd15f634ac002893116120ab46b18da70c76290c41d833d1b66215c0488cbd1ada19443338f350fde2b0c5638ca516022bfc6bc8e4912c604f47448095199e019c04b8f451b0a021457e8af516162c2457d80ad0dea21044ac896d11420004552800900922c140c3408595f2345429787f70109029657c87bd0a5e21044ac8a7d145e19fc4698ab70eb901260528b0a80032bd400d8b0b141a17242e0884112b225b44508f3516121fbc56382ad15ee3afc7408da716021f547218afd015a1bd464686cd15f634ac14c843b180a00146b180cf12620cf431d8d6d1b66290c42b883b012201240fa81f70f7e34043fe85030152000451881a91c4a2be4339852f165a199418b8949097615cc18c404996162bfc7248aa9027a3a2404a8ccf0c260124052ca7d14de196a04fc841027501c6420898e807b15dc5468abf11ed006e01e8b088023006c008403d807a2c0405c403d807a02b41008203130a2d64462403d95ea2c2c04f8af512b200f403f87ee807b01c405681f703ea00f403b8afa813f2c04566813280e32c2c57e8af515fe2a6c0388b010b962b343d88c4517a60dcc2f7407195ea2564038807f0fdd01c601e80c515f62bdc22080ad05ba029414c8077082601c4037807280f3127c1df40619616262c2e7403d95f62bd457e8b0500f22c045858a7d015a1bd40558bb705322bfc30080d515f62c1403c8b01053218045db8aff00c600f42208b0b14fa1bd4030876d013e196c1cb8c8b0dda06a4038873281ab2be42978a2f0cfe1ef44a483170f2a235c4038535050d02ae57a8afd160a01e4580806115ee2bd42df8b0512b22c2c57e80ad0dea043c2b68a6f0155034e5aa8c07178101a66958afb15ea2bdc31b806881a32f745b840c9961603244cb40c396162aa403f847700b901e65858a7d0de62b344ac8079078221ac3d3890903d502b657a80c3015a2f3c58540c997921e9a061caf501862bec50689590b822da403f87ee818b2bd403e8afa81872bd457b85bf141902ae5858af512b22c1453e80fb0b420a042a4810f16122b0c563884d108a02ac3e28d090cee196c4db8a95087216ec25984bf109e142477985fc814f2c2c41f81690b921714684816a80c32c2c53e806115fe2edc57b8971014e2c2205ecb0b14fa16f2049cc570126025a056c0ad15ea3cc205ccaf5179502d60a08afe815b02e405684d310822bd44ac80b515f502e657a8af7108224fa05acb010532278452c40af9b0a3d1404b40ad95ea2cd458080ad099e2c22056c84115ea)))) (q (q (ReplayFast.packedGroup 6 0x544464402380c22c2a006c1f700ee20945858aa51a56039471785ff0faa390c521884112da2be428d8d15161210ec01a817b00ce03cc62780bb0cce22544488e8114fa32d475f804d00a209140c188571e0628640c780eb197a025405140098016031c0038b0909aa00e414c8ad103ee01dc412800316160024420896d11ea09fc5d48ac715f2146c10f802701e62e744488893004629dc2ae803b11b6224444a820d046a014c006864f0f7625542f586570afe112c32c4023912a09fc58580b3177a38cc328856b0c9d002e584800b00062c2c57f86eb000e308c0618b05084e017424f84d51552031c14c8c39022e011c07c825f1082008c4b6885e8017000c5858aff0dd6258c5548d791a560a6458480071b4e2be468a80751ac634ac57f89631af2001c6d38e2f00c6390c001800b007a3a0468a8c5b00e624c425c8db310ae360403788371e2a0064781808e80eb2c147808a7d018602f401f80c90cfe265471788f51e2a0e5c5618ac704fe331446c8bbd1ac62c8c4208ab70e9e15a42d782b7131e15147408c8f1b66096c595896716de0eec03a8af9160a28bc33f8a7d0c0226f44c283170a1a18341e88807164101d603a89510756023a03acaf9145e1d742968bfc80e7030412d8ca5010e323a037cb0b041a00242da400b9a562bfc003806310823a5457c800316162c2426a88f51ac601bc78a8837045a03dc7408aff12c635e400580071b4e38bc2ff8e430faa290c2d785451b66215c0488d811a2a2be40018b0b0dd63afc028808f16563c0c4b38a7d007e26bc5f18bbd0c9202b4062898701d901be0038da71a56358c2d785451b6623d457f89631af2002c71785ff00c6390c3ea8a431d2a345457c8003161602f411a8053004e3c0c6528e81020e215c595809112ce2f8c06285f71c5e345457c80a301620352031caff15f2000c58586eb00de3a0453f805d00c501be58482dd02fe110474a8d1515f2000c5858aff0dd62aa469580c705322d94026805100e63c5441b806309aa030c0148f03191e358c7178aff12c635e400580071b4e17fc68a8c5b126212e46d987c11d7e2c2400180db016e024459780aa80c70a645848003018e11044de838b00c62c2c0038ad111ea104c1168077061603dc046807500de3504092808301ba18fc1a680a080e72c2c584809d00a61354039841281471f547178e4318b62b54595896717c6378c75f804d199e37ac05780a2816f38bc57f89631af2002c0038da70bfe345462d8931097236cc3e08ebf15f2000c58586eb16122cac06d89670776026c0b28d851bd61e845d980b681f7013402881f2804f09c413f80031616146c42080bd154e2c240ef86eb14fe009c6d489530bd203dc4cf8f4f158e193c4828a2b056e2e34645815919d61fc421f815f16e614540c940f78dd629fc00740f5930a13a2030ca7d00c10276585896d001220c44c082ed0b6901ce4b68831013a01ca06ac7d51c863afc0288ccf16560354051403f96162aa401f40f1961236044788be30faa026a06dcb6f01e2259a03cc0c300ba0fdc03c40ab997a027e4df80aa811f1f547218e2f18b601ec2ff8a4316123afc02880da802b28bc4208f2517be380c6e983e50a22023c44a852d013e0052078c0511655003e5de800e81df2dec3318b6281cf254c3f740db81b6026a05acb1d0169026e0548cbd1bc6026c022406b9c8601ac6f480950152039a075ce4316fa2f8c056406980d20112073ccbd015502d62fb80459b1a0abc02240ab94c602aa051c2f3014502ae0558ccf01ce2e5a056c7d51bc5011605680b50089028e0758837014502667058a690156026408940ed999e3a7462b8613017103ae15a80ea8173382c53480ab0be2026611e80ad0172026457640e781ce08f2075c0ab015a0da2073cd8d015903962d7826081c7030449940e194321222062c9bf012a2474062406980d2025474e858a81bf358c03d40d19c8637a406840db84d62f8a042cbe50109035e0b284ec80ff247403f40d592ce3792035ce4300d503463ea8bd0818b3a046f140a99d2a02a2002c6cd000a2bea060cafb0c3a30ca05ccf2f1d6102d6796824e815b3cb475840ab9e6a0972054c7d304f9024641d827c810b39e4525407f8fa62932038c15d1b3d01a67008e8a802f1d9c00b406793c6030202dc05b15f900de01b8afe804f009c57e4057886a2c2202ac2b315f5013e30282ee808f013c57d403f96161bac13d403d961629fc375805680572bec0bd82dc803707dc548401996162aa437580c8802f2bdc2988bdf002d00460c88afa80032bd44388afd015a2c0400081f915fe00443a8801b0faa390c6d38e2f191a1b346b1807b0bfe290c28e85451b66360473c89631af208045ac86f515ea2bec695800509e238dc09e83af0056006c57e80ad160200040fc8afb161200445ac86f515ea006401e875915fe2acc344882515f630345038df715122a140f3841f10820a5c0ea883313fe019427384f50b9900f6582818680332c045848afb002202b400081f916b21bd457a8187160a3c0475f80b5003100ae57c8d150a5e1ef45f08679004e241c46a8b031d0237ac0488e891b0a02547a2802b104a1d644ac884112da1fdc14b849f15f219e43de852f16122bec1c888c108761ffc518894912ba1e5420f81d910660f2c032802d0eca) (q (ReplayFast.packedGroup 6 0x22ac4a088c71d020f3442b82111b1e023a00bcb050006001457b807d191e2c240038009004a135400682fd1d2a358c6d3800f1946187468a8107126231346d98a5f1c5e1f0441b8f031af63afc78a8b6501ce3a0400b8091197a011466789bf1d523aac49387310069005e6b18ca30c3a34540838931189a36cc57c8d7b15ee2dbc06d838703e500561498bff019a25e2007c00f0012000c58586eb001a05ec584843b000e030c0148b3d03ea07dc11283cd0a0600b410d400f80062c2c3758009001a001457b8b09160a003c275808b055a25dc426817b0876133426a827306fa077c2cb8b0d183a03a42ed81391a9e27ec03c400f800a328c30e8d15020e13cc0038da71c5e17fc4988af9001a2c1441b8b0906fa3c0c0018b0b0dd6258c004817b05263afc21d8f1515ee25c42cb80e907c20f7c0a1800f001a2c14584843b000a2bdc4b8800316160df4004817b0b2e03a41ef83e102860f6c5548ca30c3a345408384f3000e369c71785ff12622be441b8f031d7e3c5403e80251d2a2fdc50e8c8f09aa133441382fb0be601c401e8c831a2236cc74085db044a1f04548801d1ac63bc40708cbd16de027a007ce4310820ab43ea8c8f148601c46d98d811ac606fc4b38be317a2026c7408a7f12a61c8402e8015045a003a005c0cb0035002657f8963000a328c30e8d7904de000c58586eb1d7e2c24006843b1e2a2bdc0038da71d2a020c55489710b2e28740058a7d01860064014803f1c5e2b0c42683971326265464585ff0a92304c647894b163e329c695895105560a5c07180c1002e15146d987c11ac62cac4b38b6f0122002421380231e0203c4721830d11622aba005c003000a2bdc5848007160a002c04584d50055002e0068b05106e2c247818aff000a2bdc2cb800316162aa40418e9512c6328c30e8d7904de3afc21d8f15000e369c68a8107126212e46d9800b1a2a00da005c04f055a29946958c8f1c8a002c4b3802110822bfc2cb897116162aa43758e81055615c439085c711c6349c6458bd506e239aa010cd63004100266518d151c8a002c4b38af915ee358c02d80091dd6361406b8e9d012a333c30980b918ae024c75485f50a4a37fa01bc0071b4e0014651861d020e24c425c8db30d062c140068e2f0f82000c5858af700fa323c41b8f0315fe2aa450e8bf701063a544b18d791e2a2c245b2884110da00dc26a87211d02358c01a4037800e369c0028ca30c3a041c49884b91b661a0c582800d1c5e1f0441b8f0315fe258c6bc8f1515ee000c7a38d63006a3a0415588e317a900d60838b2b12ce0eec75f8b0901b6024404d8cbd02ca01146c28ccf11be26fc6ff834d1d5100ae4bb88411616314c57f805f1906175c0d1400b994634540838af917ce002a014cb0b0dd600fc06183971645008e06582730a9a2ffc036829702c606b462382a88013328c68a8e450dfe002200ac4d5019d003600a800d00462c12006c003000a2bdc0068028804f0e2424e400d800a000c5858ca3002a2c2400384d5167a2ea456380271b4e022c30e8d630a3a34ac0608c4d1b6635ec0fa8293001900a664185d71906174c2da402596121104012402780062c2c553800515ee165c5a94025967a104c0fa81f7130900560028af715fe165c0018b0b154e2d4a005cca3020e096457b400999462bdc6f5858100a900160638b0900062c2c003800b00122c1453e843b006a05ec4b6800501f209cc6118c3109aa065c420885e800b2c2406380030016002458280230f7e00140128ebf098e133469580071ac603946d385af15f2345462d8019006e36cc015804f1d2a35ec33f843b006a30d478a8f01108228bc03980a7191e241c0f9870d004e00546e9827f062d00960bd8b090876000c5858a7d000e3cec3188557156a0f32002cd1518b600245828af90cfe2c2400580230056390c21d8c350f7e3c540018b0b14fa3c0469580071ac603942d780c71b4e13545618ac7175223d431888d91226029413f8e2f072628bc1928c8f1d2a1f5442083170bfe00940778005120e290c61e8d7b006e07cc7408ebf1b660082011c003161629f45848023175214ca004c00b018e0a6458480070012308c61c84d503ee00a40058b09018e001c14c8009187207dc0fa8c2309aa000c58580d901ea25b45848066805310ec3df803502f60df407c84eb02f221340a6896d10be0f7c1e940278042254c74040219c86220c58480bf00d6024401080aa8013345457c8d2b1612001c0058d6301ca16bc0018da71c5e17fc00480271e2a00ac72187d500e6290c19e8db31b0200e47178b090016009c0158e43000e369c6958d630b5e000c68a800900e60cf46d98d8101ca17fc3ea8a43108225b46808065106e0df40bd843b006a3c5457c8963007a00647408f031c7e3afc02680290136323c5f1896701c2010c5f08d350b2e1a8476e80e8807335ec74a8ebf01f601340738be31d022f4405480c51bc6333c74e86130132025c62b802113cd00960bd8b090876031c14c8ad11646009431840278012000c04e40099612077c0058299000e135456888f504e2009c00580c7000e2c2426a803905322b440018b0b17522b1c68a8c5b15f234ac6b185af1b4e00246bd80371b660032013c43b0f7e00d40bd837d1e8e2c8c5e08057079a053411084b1094a08441e98c6717f2) (ReplayFast.packedGroup 5 0x2c0c39c87c500b1002e4a9880b16161bac53f8b09001613546318f0d134e211c61b82a510c1002e5848b0b14fe0df44a9880b08761bac7a38841011625ac1728bd515f20a7c3a8867d178a138428d8a6f00920a3c50d87f28013000c58586eb000a2c0c53f805d00062c2c58280051606254c420800d01162be4003822d0016001458189530012003606385db0bda2bda005c0f7115500260018b0b000a2c0c53f86b912a61bac00380f70b8623d4399875115ee0a5c044400580260024149800515ee000c00c82730036001c5848009003209cc00580031616004c53e80051946187400780df1af600340bd843b1e2a2bdc6d384d5002e2cf400a8f011ac607d41c98f550a3a2abc20d8841079a38bc721842b0846152425884a5042217fc3ea8145191e363c521801114c22cac6d98d81003d006e64185d70ba60b440b54019800e369c00780051946187468a8107126231346d98a5f00262be433f8003161629f46bd80091612003421d8f1515ee38bc517851b0f82358c59580191e02007426a8ac71752006c59e8e4303ea21046c0801f00460e5c1c989b7097e231c455827f00420fe2011c00515ee2c2400682930d96001c59e81f502f610ec0018b0b115a0f3468888c7104e22ac084866311b1008618b8c34803f1f54585883f1d7e2c242ee821101763a546c7899512ce304c5f187b917a2031474080910136333c2fb8de31e4a3c9c5ef80b91d3a0fcc206401d961629f464185d70ba605ac37b83d080372c2400384d5167a07d40fb8aaf0726034a00cc013000a2bdc0018b0b107e210400b8c83006200bc2eb86f702d5005e584800d06fa001457b897100062c2c009800902f610ec00384d517522cf420d88ad03ea07dc1d38ed7080e03a42ee814d0b262f6c0244013961200245828017004e001c13984eb000a2bdc00182ad01161354426842706fa0fdc0bd82930876320c38685db05a230e40408013003e00cc6a74017800a000c0038da7001e328c30e8d15020e24c46268db314be2be40068b05106e3c0c75f8f15161238bc3e080171c86006426a80e71d0203c469580fa803338bc0038da7001e0014651861d1a2a041c4988c4d1b66005c7218d8100062c240048d63001a2c1441b837d1e0635ec0bd843b1e2a2cf445681f500322c24582800d06fa015c21d88ad0012001c59e800515ee000c00b8041191e38bc6d3800f1946187468a8107126231346d98e431b023a546b18a5f0f8235ec0bd8ebf1e2a006c3ea8e43020e2cac7178b05106e2c240ef8f0309621294108801d028a363c04288df12ce361465e8be31e8a0344034401b879a2f040168d008033))) (q (ReplayFast.packedGroup 3 0x1bd457c81cb0022146c3998ac701dd00360068af9001e1354073400f961210ec0028b0312a6000c585800915fe0a4c0038bff001e072a005cb0900161354008c0051606039a005cb05106e2c241be8f030876001458189531c5e000c5858ebf00122bfc6bd8a7f1cfe001c6d380251082106c0458e4314622be468a8d6300961f544028a3700a2147403d833d165628b46d9804f12ce360442b8be300fe378c65e8e95123a3a744df80d51e2a2c2413c80b4801300240018b0b0dd6030c0018b0b000a002419b8b0314fe1af435b800b001a2be44a986eb000e308c57b8aa9021e0122007c84d0f8a16ec5bb84b2801b) (q (ReplayFast.packedGroup 1 0x14581800316162c24005880b066e0034584800909aa0042004cb0906fa002c21d80051606254c0018b0b00122bfc1498a7f000e2cf4420896b0116) (ReplayFast.packedGroup 0 0x2bf400080031602001c57d400395f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000884a000000040000000000000000080044010000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000884a000000040000000000000000080044010000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000884a000000040000000000000000080044010000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 76, 86, 90, 103, 174, 205, 207, 210, 215, 219, 234] 0x4000884a000000040000000000000000080044010000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
