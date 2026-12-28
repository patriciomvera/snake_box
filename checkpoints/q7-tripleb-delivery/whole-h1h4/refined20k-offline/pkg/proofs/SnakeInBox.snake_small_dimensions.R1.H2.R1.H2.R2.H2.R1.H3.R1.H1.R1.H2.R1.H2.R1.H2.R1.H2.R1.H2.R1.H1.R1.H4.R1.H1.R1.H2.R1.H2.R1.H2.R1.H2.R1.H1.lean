import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635c69893)) (.fork (leaf 0x10216d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2744a893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xc758730c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f636c6585b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422744a81d) (leaf 0x144858))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe25bd24e)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xde19c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b22844c889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd65a5348)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2023846c8a1)) (.fork (leaf 0x19a2b44888d) (leaf 0x139842))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11b806)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023e460881)) (.fork (leaf 0x14227c4e899) (leaf 0x148860))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xee5d5254)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61dc39853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d22a452889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1121ef)) (.fork (leaf 0x16e27c4b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xcf597242)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x10e1dd)) (.fork (leaf 0x19226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ee3cc6b8d3)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2844f88f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xe75c7250)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e43b859) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f44087d)) (.fork (leaf 0x16e2d459833) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdcdb2362)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ca38c62865)) (.fork (leaf 0x1a224447889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc05792f0)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x79072)) (.fork (leaf 0x1822844e821) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf5de4258)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1bc3584f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1111a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44a815) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xcb58f240)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x18622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14968b514))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe45c1380)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfe1dc39867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822c456831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762744d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x10c15f) (leaf 0x12581a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19e27c4780f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xbc5712e0)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x5702e)) (.fork (leaf 0x1822844f891) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xf1ddc256)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x105603262))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1622b41882d)) (.fork (leaf 0x10f1ab) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x13225c4a889) (leaf 0x140850))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd2d9e33a)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1962ac45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0x110619430))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762dc59893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdfdb824c)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12e25449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc3d802fe)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x12620c09803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12e8ac)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xde13c1780f)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x120890)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2022043c861) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1722dc5a8b3)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13a2544681d) (leaf 0x148689510))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe35bf37c)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee35c63897)) (.fork (leaf 0x102175) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822c4568a9) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1e638c69873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd85a9248)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44680d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xb956b236)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x87)) (.fork (leaf 0x14227c4e821) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12b8a6)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 11 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61cc31833) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x15a29416825)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae27c4b817) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd159b244)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb155b2b4)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10d1fb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14685c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x129822)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec3583b) (leaf 0x134838))) (.fork (.fork (leaf 0x101147) (leaf 0x1da3345688d)) (.fork (leaf 0x1762d459833) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12689c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11e88c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x640a813024043084)) (.fork (leaf 0x1c629451883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf85e925a)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c436831) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722a453889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3345686d)) (.fork (leaf 0x16e2644b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xcd593242)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3546685d)) (.fork (leaf 0x13224444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1be35c678c7)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe65c5250)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xde1ac33863)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb035e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da394718a5)) (.fork (leaf 0x11218f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11d80a)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x6a054)) (.fork (leaf 0x1c22844f821) (leaf 0x14a864))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xf3de0258)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b45288d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1422644a889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd4da2246)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2744688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb5563234)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12a8a4)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb212422809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62dc59833) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3945a875)) (.fork (leaf 0x17a2744d88d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe0dba24c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e23a472869)) (.fork (leaf 0x1a626c49883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11f88e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xfbdf025c)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc3582f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2d452825) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x16a25449815) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xc8589310)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3945a8a5)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422744681d) (leaf 0x147e88288))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xe2dbe37a)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ea1d432855) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbe16c2784b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63cc69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141852))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x124898)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744680d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb8569236)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x85)) (.fork (leaf 0x1822844f89d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xeedd63aa)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61ec39833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22c454889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x122894)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x11e23445883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe7dc8250)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e434859) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762d459893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdd5b3364)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea39462865)) (.fork (leaf 0x16224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc157b2f4)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x610a212422843084)) (.fork (leaf 0x14e29451883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf75e725a)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa34c4a855)) (.fork (leaf 0xde19c2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3945686d)) (.fork (leaf 0x10e195) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x121812)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ba354668c5)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1288a0)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xda1ac32863)) (.fork (leaf 0x1622b448831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762744d88b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xdb5af24a)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d2394718a5)) (.fork (leaf 0x10d18f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbd5732e4)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x5b036)) (.fork (leaf 0x14227c48821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x102169) (leaf 0x12c828)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xee1cc1b833)) (.fork (leaf 0x15a2ac5288d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722644b889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x123896)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2444688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x107151) (leaf 0xb4561234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xeb5cf252)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f63746d85b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x145683286))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe05b924c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a625449883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc4d82302)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x18620c21803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xfb5ef25c)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba35469895)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13a2540e815)) (.fork (leaf 0x10d1a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xca58d240)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x12622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ba2744681d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xe3dc037e)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21dc39837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b454831) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xd95ab248)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x19e27c4888f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x108153) (leaf 0xba56d236)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x4f01e)) (.fork (leaf 0x1c22844f899) (leaf 0x149862))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf0dda256)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xde19c17827)) (.fork (leaf 0x1762b45588b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023c4748d1)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd1d9c336)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb255d2b8)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10f1fb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe95cb252)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x109147) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62d459893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x143856))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdf5b724c)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc357f23c)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c629c51883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf95eb25a)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235462895)) (.fork (leaf 0x1e61d439833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x10d1ef)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xce595242)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1b235c6a8d3)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4d897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe6dc6250)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c440871)) (.fork (leaf 0x16e2d459893) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdc5b1360)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea394718c5)) (.fork (leaf 0x14224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbf57723a)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x73066)) (.fork (leaf 0x1422744c821) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xf4de2258)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1d439855) (leaf 0x132834))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b22644a889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd5da4246)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023846f8d9)) (.fork (leaf 0x15a2744888d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb6565234)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023f478881)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xed5d3254)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f636c6985b)) (.fork (leaf 0x102a03) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2844e895) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12781e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xc6d8623e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x19222424809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xfc5f13e0)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2b452825) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xc7d8830e)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021fc3d877) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2844e88d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe2dbe24e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d432855) (leaf 0x10960b264))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x124818)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x202384688a1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb7d68236)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5)) (.fork (leaf 0x14227c4e891) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xee5d53a8)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 6 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 14 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b23544a855)) (.fork (leaf 0x1e61dc39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x10213d) (leaf 0x1422741081d)) (.fork (leaf 0x1722c454889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1181ef)) (.fork (leaf 0x1ae27c4b893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x122814)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1121dd)) (.fork (leaf 0x1922a444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc6d8d3)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x17e2844f81f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xe75c738c)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43a869) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d4598a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdd5b324a)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca38c52865)) (.fork (leaf 0x14224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844e821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12d82a)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa34c62855)) (.fork (leaf 0xde1ac2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1171a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3946686d)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xcbd9031e)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c23746689d)) (.fork (leaf 0x14624c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x128820)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xee1cc33837) (leaf 0x133836))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x20238440861)) (.fork (leaf 0x1e22c456891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62744d893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12589a)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d2394718c5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xbcd722e2)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x5a034)) (.fork (leaf 0x1c22844f891) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xf25dd256)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622b45588d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63d479873)) (.fork (leaf 0x1422644b889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x123816)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x138840))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x11a804)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeadce252)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2744d895) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xdfdb836e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13625449883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc4581300)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x10b139) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xfadee25c)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 5 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xba1540e815)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xc9d8c240)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x20220430841) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2ec5a8b3)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xe3dc024e)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1e638c59873)) (.fork (leaf 0x17627c4e89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xd8daa248)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e639471863)) (.fork (leaf 0x19e2444788b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x101153) (leaf 0xb9d6c236)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x4e01c)) (.fork (leaf 0x1822844f899) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf05d9256)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61cc29833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762b4558a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd1d9c244)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10ea1b)) (.fork (leaf 0x13e25c4781f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x107147) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdedb624c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a228448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc2d7e23c)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15629c51883) (leaf 0x14b866))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf8dea25a)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61dc3a873) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x16e27c4c897) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xcdd94242)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746689d)) (.fork (leaf 0x15224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1a233c668cb)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5388)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1762744d81b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdc5b124a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da39471865)) (.fork (leaf 0x12223c46889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11d88a)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x72064)) (.fork (leaf 0x1c22844e899) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xf45e1258)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21d439855) (leaf 0x107607262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd55a3246)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb5d64234)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xecdd2254)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ba2744d81d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe0dba372)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d84a))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xc658523e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x15222414809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c868))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf03de)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635c69853)) (.fork (leaf 0xe21bc3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x10e1e9)) (.fork (leaf 0x16a2744c895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x120810)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17a2ec568ab)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xe35bf24e)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae34c63897)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f63cc59873)) (.fork (leaf 0x13e2744d893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd7da8248)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2744680d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb8d6a236)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7)) (.fork (leaf 0x1c22844f89d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12b826)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3544a855)) (.fork (leaf 0xe618c29833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xda19416825)) (.fork (leaf 0x1d22e454889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd0d9a244)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13623445883) (leaf 0x1378be))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x13e26c4781f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12681c)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224446889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e80c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2402803004003004)) (.fork (leaf 0x15629451883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf7de825a)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x108a0f) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2644b893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x121892)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ba3546689d)) (.fork (leaf 0x18628c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da394668c5)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1458da))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe5dc4250)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c456831) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62744d88b) (leaf 0x142854))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xdbdb024a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239471865)) (.fork (leaf 0x11018f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbdd742e6)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x5d03a)) (.fork (leaf 0x1822844f821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x10c169) (leaf 0x12c8a8)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 5 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xf61cc1d833)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd45a1246)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be35c6785f)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb4d62234)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12a824)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62dc59893) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x145683504))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe05b9370)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a625c49883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11f80e)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xfb5ef3dc)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea354698c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1101a7) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2744a815) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xcad8e240)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x14622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17e2ec5b8b3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe45c124e)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21dc33837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9611421803) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822c456891) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e2744d81b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd9dac248)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1111e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x13a844))) (.fork (.fork (leaf 0xb215429845) (leaf 0xbbd702de)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x5602c)) (.fork (leaf 0x14227c4c821) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf15db256)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xee19c1b827)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee3d479873)) (.fork (leaf 0x111197) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd259d338)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15626c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb2d5e2ba)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4781f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe9dcc252)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61cc3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762dc598a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422744d895) (leaf 0x144681286))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xdf5b736c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x340580a012223846010) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc357f2fc)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11620c05803)) (.fork (leaf 0x1c62ac51883) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12e82c)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235462855)) (.fork (leaf 0x1e61dc39863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1101ef)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xced96242)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1be36c6b8d3)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c4d88f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc638a)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b235c6a899)) (.fork (leaf 0x108177) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdcdb224a)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xbfd782ee)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7506a)) (.fork (leaf 0x14227448821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf55e3258)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c69897)) (.fork (leaf 0xea1cc32855) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd5da4346)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023846e8d9)) (.fork (leaf 0x19a2744888d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb6d66234)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023e478881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xeddd4254)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021f43683d) (leaf 0x13583a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17a2e45a895) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ba2844e895) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12789e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f23a472869)) (.fork (leaf 0x16a2744a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xc758723e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xfcdf225c)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 6 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x67e0cf89d0873b1f5c3ec89ec8737164453c858e872f25f44c189ec87230e6c51f839c871b214c550884c87171f2c54d87c886ff244448c837f13b50e263ad896511d1081e10389d6869b0d344ec42038406275a049c09313a9082e10589d686ff0d6c1f2437d83de0d443b387d0810b021428889d880cf276c1cb839f00ce0ee40ee436b93a2056c206827e8327212c0c9885086d3086c33585f50be10d9e0ad83a886af06644e84355932a258c48b89b486a71b041a8c7db0faa07ba19dc59513950b1642d833a85870b0c16281d8869b065c419833b90be07ba18dc59913950c6604881de862f043c08881dc86271fb43f881da861f02444ea419793b220bc0cb883286170a5c181c2bb056e0762180c07f01b90a5e1428296857f0b0415f81d885ff39cc74142898512333217ec28919950bee1448cc885e70a2466342ed85123312127c24f17c10b7e1278bde85bb093c5ee42d9849e2f6a16bc24f17b1095612a8bd285ab09545e842d184aa2f3a167c25517990b3612a8bca84d309a45da42cb84d22eca164c26917610b1e1348bae856b09a45d642b380162e92158c27716990ab613b8b4a855309dc5a442a784ee2d1a152c0a9165509c61388b1a854709c458c427384e62c3213dc2731615094e57e827b04a62bba14fc27b15d5099e4e382668293270c0a44053938e014a14ec9690a1a1a3a14bc32f063d0a562e885d313d90a3e08389cc851333040008cc285072edc3018bb884ff06544e8427980fe01e213acb23164a09ae28789d284d32ea410d8baa84ab2f1c5e4815d93a205744ee4251976e28a45dc424f97aa089c5eb40cd8ab603344eb424b972a2e4c5b38a2316d103ae5be80eb16fd002e0058b8f16fa2dfc126800b04ae09dc5c7824b167a2d345af800b04ee02a45c7824b17222dd45bb8b6716d22d6c5a5827f167509365a88a1f16a5092e5bf8b7d1666284459a400b8506093c13b8b4f04ae2d0413a8b3104e22c84135824d04a20954134824b00163a0473f8ab08017002c55f424b84962b32134c26915ad095612a8ae484a3094457a424d849a2c12135c26b1625093e13b8257015209c41398b6316ca2d445a98b4d167a2cfc5998b35165a2c6c586827904a6093c5768aef15d22b740558ada84f32bf457b8af901e609e2141c27704ae02a45bc8b7b16ce2da413e8b5f169a2cfc13fcb2b16462834592427d96d22d9c5a88a1916a509ee13d8ad9041e2b6a13dc24f15b909e62d289cc84ef2d0c10f8b4484af02a413a8b2e815309dc13c825704a6093c57f8b0115f22bb45778ae915ba02a456d427984e62c3a13bc271163909d613a827304d62c4213ac271163d09ce5838003161109c658a8215162d09ae126825716050936128824d15e5094612a825115c50956134825515a909a6134826b1cfe39f4557426b80162af2134c24b1595095e126825315e10936128824d15c1094612a825115a5095612a82571cfa39ec556425780162aea12ac24b1591094e126824f15bd0936128824d15a1094612882531cf639e4555425380162ae2128c24b158d093e1268acf049e094473b8e75154d09460058ab4849f092c561424d849a093c73c8e771551093e0058ab6849b2b14125c9c71581002e4e18ab280130024531800a84930024530800a848f002452f800a8473002452e800a846f0024529800a800f002451d800a800b00144fe8006844f00144fd8006843f00144fc8006800700144fb8006800300044fa8002843700044f98002842b00044f88002841f00044f7800283df27244e289e883bb271c4e189e683b727144e489e483b3270c4e389e283af24b400541d5924e002a0e8c9250015073e461800a839b230400541cb8efe001a0dbc77d000d06ce3bd8006832f1de400341938ee6001a0c8c7450005063e39e800a831b189c003418b8c4a001a0c4c623000d061e31080068303187c00341798c3a001a0bac61b000d05ae30c800682d3185c00341678c2a001a0b2c5e90005058e2a1800682c31504003415f8a7e001a0a3c53d000d050629d8006826f14e400341358a6e001a099c535000d04a62998006820314c400340fd89e6000a07dc4f1000503e6276800681eb13ac00340f189d2001a076c4e7000d0366272800681af138c00340c789c2001a061c4df000d02ce26d80068157129c00140a9894a000a053c00709460012052c00709420012051c007093e0012050c007093a001204fc0070936001204ec0070932001204dc003092e000204cc003092a000204bc0030926000204ac00309220002045c003091a0002044c47f0011021e20c800881030d4c004407b84fe001203bc27b000901d613b800480e709d4002407184e60012037c271000901b6125800880d705ac002406982d20012033c167000901960b2800480c7058c002406182c2001202fc15f0009017609b800080b702ac0024059814e0012023c0a5000901060518004807f027c002403d813a001201ac09b000900ce04c8004806301dc000402f80da0002015c069000100a60318004804f0184002402580b60012011c023000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x274c3468a710d15041e083810a87230e444ed43a5874a275a056c21f01590ea61d489dc8a5f1a244e942e385c62762000c0010e9114b647589da8a5700143c1448184921202070c0e1139514a62c889ca8a4f163c4e545258e02275a290c6fd13ad147e41889d88a3720cc4ec44ef800613ba11bc2371189146610d813885c30b844ec42e585ca2762175c2eb13b10d6611b835885d30ba44ec4515844e18a2289c21500f1036e06d89ca81cb03944e540dd81ba272a06fc0df1395038e07189ca805b083c016419b833627421ccc39913b50eae1d589dc87670ecc4ee43b1876227721d7c3af13b90f9e1f389de87c30f844ef43e587ca277a1f1c3e313bd14460ae89c90c11143e10d85f083c7078c4ea41e183c227520f2c1e513a90fa61f489de8a0b23b44ed44fb91de276a27cc8f113b513de12489b489eb1c0c4eb44f38d0a274a278c8e713b5041608289cc8207040c4e642098412275a276c5b9139913ae10a84fa89d316f44e644e78b662732272c5bb139913762da89cc878b1c144eb43bf8b6e2732164c6fb13ad0aa6004848684e70efc1e289ea816f0b2405b8b9d173e2e545c9824b055202dc5ce824b17262e545cf85c9139a2dfc5c18b6d04e62d440668b528553272c08b8b7d17062db4139824d96a203045a940b789ba0aa45bf8b7d049a0aa45be84e509ba02dc1398b6f16aa0a9c2548275054609ec26b829f15ce280c57444e585522df426e89cb16d22db405b8272849b2d9c5b6824d04e502de5a880b716a5138e6c084611b05031606480c503b1106e4e584c308350e261c489da86cb0d940ec410982122732270c9df07ce29241f244d789ae2bea154c2a9170d0f561ea8e4689bf0f5472244dd85522e2213ac275164d12a62548b3689b727643ad8899105d13664ec83370eb620da155cd31055634ca268cd8110c2360a259c00503b9129e65382311949103e63c8c5d18a90f7e69887dd1a650c7618e8a17064d0eb620789dc8587056c1d842b3858610da156c25d13b10a964ea81e503be0ec401e837a80a3014426889cc84fb277c1b8840d04a109de3e8876d075d09a61a884a703dd06760ce89d084af258c4ae89ec84ab140c28284ff13b2272c19980dc84a30f9c52183de8487217442c89ec846308c4128824313a1094639889cc8463275c11889d4849f071c0e281d881d70bd443089d881d30eb44ee40d5841e12ca054c9dd07620ea403a876d04cd002e12884d9049e09541388bc504d20ab4152800b0152095c13b8ba517262e9c5a8827d01d22d4c5a88b9517262c8c59280d50ade272a074cb2b167e03ac5a98b51172a2e4c5998b3501d216744e640eb969a2cec5a58b6116ea03ac5c542a5854a2d6c159824b16e10ab6159824b055a2dd45c6800b174d13665f18bec84a330045ff84d917de094226cc27117820b5416f82cb97c62faa138c2cb09b20aa45c68271055a2dda26ccba305522e1c5be8b7f17422e545128b92855309c45b98b7104fa09ce1298b5684e3094c1528b5c84a70aa426c84db04e209cc26b825289b709d459444d989522ce226bc4d7139a2bdc2688af889af2bdc0288af8800f32cc0038cb489ab33b40028cee89a733ec3c58cfc8997132c4e68db5069636da265cdb5117636da263c4c713b638644898e16898f385c1fb8e1887ab0f5472184951c810f564ed83d4898b398c1248e64856339ac0048e6c855b0a945b082b10952095c59e42a5855a131413a82a4898b12a459d42759646274c5928275010a272a258ccdf0eda33820efc1df13a912be4e98967095b180434244ab82a6068c0ce44a99666024c59a419997262e542ef85dd03dd06566958d3d1a7e34c46998d2514963472030c9d1032a01840cc44a78eaa1ec2252c895112227b2251c25905c5128634589d2893f1804345449d8ff6140427d43c39bf60f0c6fe449b892e1b0c1ce4499905a276224bc6c50d920d4224ac97913a5124e4e685b7025212462e181ee891f05640ef448d816a2732028c05113a10dee1dc83bb03b90de61bd837903b1122e45d89cc825327342db81290b65122641789d8890b10fc1b08436839b23a44ed418f831e07344f643f787ee277a241c6530c9e27b223fc6510cae27b223dc9d70c5619ec37e446b93ba0dac4ea44658f1a076a1eace411c860f544b589d888c7277420583e488c321b443481ee88bf28ac0cd41fb8a96268c0fd870088bb3074619442f804e008c4ea842f13b9115e42a8a75109d042e08589cc88ab277c1b6840b0861112641b89d8888f277c1b68441881a10c221cc9cb02be05042c744358c5617dc2f8443393be0f7c52a83e288630f7c4ef42399c5608e4716420594660812217c9d102b6066c20689de821b04344e6442d83de1d5441b4107939a283c083442b92a22a4c4ab44298642293418e4093812614a44e644279aa635a2212cdc1046e370a20ece4d0839108e4e68233020d0f3e1e78e56883b0f3c72a42e785ce276220dc9cb0e2a152c2c9425f84be1d7c4ed41798c7e05e431e44198312060431d44178a8e13ea1fec18b030e18ea173c2e7147e0ba21eec1ef06a21e143a587ac87b737ec1de8dfc87ab39042228e4287a31ea454d87a6879f39441238e52874f059c0b4863a874320141d043a58dfe2a4c382439b8736272a1d1c9d7037a080a1d0c80303b5)) (q (ReplayFast.packedGroup 6 0x12842fd461f972a2e4c093812d03b9143e28781da830f061c250461d9af2363a30dcd8f1b4118664ef828b0ba1185e4eb8233040518560268596874708bc1d1461386a207bc3b387d28c230ccc18f460f8eae1eb206cc63d01b2190a306cdf31c050c761a3831c8c1703ac0ee460989ae132c1e785430596107416f46078c0218ea302c3b513d5101e20389dc846b08d44f545f38646291418f45f1988e31722f7c6550c7517b63d58a950f5917ae4ef840d086117a62858838880f0ed420383b08bcf0b140f7876710a9179627f84ea8bc707340c384f88bc313a453a83be81db1ea407687b0885b27641a682c50a1610b22eec9cd0b82147427645db93b21d6c4bb84888ba317444ef45d9898624443d445d78a4613aa2e9c9cb112e130c4e5850d0e3614a22e8c413086111164bd844513b105062798141094116fe4ed8601122a13ea26dc9d912ee136a2dec0bb017a07622ddc0f10c7516e60e181c10b1904c62ff890309e104be098812f13d50b261648a870a4916de22389d08b6b18b431581da8b6712ec06a45b182ae14622d5c9db09f213ec3ab85ff03dd06ce27d81b30399058e4ec850b0a5e058c28d45a987e60f8224ac445087e254a014c0bf0929009e013802901c5169e0dc81388b4b0dcc1ad836d13b616864b3894e8b3b27442cc836a84d709ac4e5445f846208b4292436593a2117c1ab436386c60d922ccc229047a27aa2cbc037017a00b22cac1c3038207622c9c7270e1214920aac1550a310dd61bb837503b1068e0d181a703b9164621f8436892b08b4109820c888b125422289da807300e4016458f8aba13aa19fc33f113227622c6c291052607622c5c8c71192076a2a4c8c706ab1da400042499116092438e83548a83272c0728a0b01bd0a061f9828107c914fe04180e08a7b37746f742f39ba236b4179453b9b0e366229ccd5d1aed14de6ae8d708a6b34dc6a54007800e348226acd0d1a4112c66868d2685db0bb425844d398de3212263cc6f191513166218c58894f310c62f42d785ae30ca15ac2b5181d11f65fa8c0e886b0ad4604441797ea3022167c2a309aa34e2151c00709a6348a003c41705460b3c0038cd6882f129c68742a3882e0a8c2a08c9c882f0dfc29f8c8686ff0dfc29e8c7086ff0dfc29d8c5a86ff0dfc29c8c4486ff0b5c29b8c3485af0afc29a8c1e857f0ad416b8c0a84f3085400882bf04f10ad616682b517ed02e61bf89de80f3085405c807f037601e2200c80509fe08543368523082d0d3e10d88c90cf610d2122c98f0c2107ce12281f280af091402b426d869e09b21eac47d0801088e23e822284a7094c2a4427b84a62e0c13d84c717350b3612982cd098a2e1211cc23907a9151611c854489af135c2a245899bf238222c3cdf71c1116166fc8e068b0737dc70345819bae37a22bfcdd71bcd15f66d282fc8af735fc6ca45799afa36522bbcd7f1b2515d66be8d928ae7354c6b545719a5a35022b7cd2f1a8115b66978d428acf0b7468c428999220a222b0cc930511156e6338c7c8aaf30ec627400b801630aa2a9c00b185115265c182cc84a715241298b588a932d545b742b19cb60ac216fce5905610b5672d8e5e8597396472f40b7816e304a14fc0b71821002e05b800b182909c614f8bf8816f152416582df05aa02dc1388bc28a930a7c5fe4547853e2fea158ce5d05610f3e72783ce87ab38fc1ea45459c7a0f5226fce3b09bd150e71c84de8473385411c44d79c2608e2265ce0f09ad12a670684a885fb36cc17e42fb9b620bea212cdaf084a132c6dd4425884a371a26acd1f09a7129c68542dd99ba0b7216cccdb05b10b4666c82d08963335416744a7800e129c2698cd30962338a269c4d519e1129e2698cfe8513328c14442c799420b1a153cc9f054d0bb664d82a2800f150417680071932129c6544007800e32da2a0cc830a7f31b429ecc570a77310429ccc310a6f306c29acc0705af0ad45f942cd973209ea15ac4c70a6a0b5c1668bbb172e0ad229acbe317c9131e5c084c596aa2daa13acae904e90bfe573827485630bfc15884c51cd10ac61588e7085ff0bfc26384c51ccd131e1588e6e847308e471484c71c3d08e611c8e3289af135c71384c71c39135e11c8e30895312a471284c71c3512a611c8e2e85fb0bf42658dbe85fb10946e542fb85f6132c6de42fb884a3722179c2f3099636e2179c4251b890b7616e82f3096233aa179c4d519f10b762698d0685b30b6416e84b119d10b7626a8cf685b3134c68242d185a20b642588ce685b3135467a42d189a6340a167c2cf05a212c467242d189aa33ca167c4d31a010a2614482cf094e32c2167c007197d0b1e17e82c7094e32ba163c00719790a9e17d82a7094e32b2153c00719750a8e17982a3094e32aa151c00719710a7e14f82dd016e2efc168429f97c62fa213dc27b05b20b3c1638bbc84f72f8c5f34275854e12a413a82a304f60a7c26b437386e6277226cce21075a388a245c8c90bf219ac28741fb846207ea09cc21b02aa04e21cfc33309b10ab64b389db12da25a4156839e869714d41a5848a8a6b21c4191413f84360d7c09f8138815f0854057809100f1127610a849c8a67032c0dc822f08ee0832243c21b02ae04e2208c9dd13120d9c4ea434592ce231c4a7425184a2277a004c41100120d1423684868a63) (ReplayFast.packedGroup 6 0x199c1a245c58a961c9c2e283be8b7f11044ef45a987e616fa2c9c59313ad152640185488b1f1994281858e85030a044ef4039850e00e2161c9df050a16a213cc9dd08a60b0a006c00d04f10f260258686878737ec6fe83c3079116c61b885b08a37146c4ec42c98592275a3a3c6650a2e13f42c746518ca2306223ec28308f914fe29f89ca8213273404781088e8b25a44a9474386de0dc40ec47418cce253a39fc50d0e751cf625f87ae8e771d6c4bb88388e7317d4279473786de277239ac9d30a1a1c6c25747339b420bea398c04d00591cb606881d8837b06f433c472b868e0ca2066c0cf0a25030606080cd139517663ad85d8821727340848a0502150cfe19f857e8d0f02c434347238e4613444ec46cd9b160dfe3668d9d06fd172660b847f1831046608c85c913991ca620689dc8e4b062c0f747239b020be46c14721803e00745ca8b930c3e04644e586b313991a466ec8ddf1bea162426b83cf0d2210742a186ab8d56132a30dcd790c360bea38ec3db13b914ee1508d1c88cb34c45258d3285e714ec17944458f1e1192095c44513a5038607089ca824b1814092812b06f51c6662e8c728d53130c3544635819e1632304c9cb16d218d2255cdf30c110ea625589d0815b0c5c0564273875201d41d841138226045413983168cef0fc433b44b7896e03521e4c3c913d50f6663486bf18d50d5e1ec83568e27363c7018da11be60bec385c6cb1bc51c1e388890d09ed1c1628481ee8e07104c140456b93ba10341d4456993ba10341d843cb87962772172c56b0ad2076a12dc9d904b60b92380c09310950b964ec82eb14160b9237dc09501161bec4eb46ff8e1e274a135c70f0a1a14a2042c08504d51bf6345800303b91bee38685b50a411b6e36d89d08287050c4e9870d0cce1bc64b484f28ddf01140ee46e793aa079450781e28dcb27440cd8a0503391b7e0a0868a8dbb08ec4ea468993b6076c2c586888da71b4c4e946db808a1b6611d827e8dab158c4e646d38cce12ba081c28f006a040a2f9c3df1a7506de19982bd0be503b63d880ed036e07ba2e0c6310ffe254a0dfc1bf13a912462e084908d07044c08a89ea829f053c28c463584960b3408b8b7c8c670c0c30845b38abe18b426785b28c13380c26585428a3f2764341851e89b313646fa85890d5618222bec54b0789151e26c863489531364304433f867e15f2179c633067e0bca212c4d909510dfe19f842485070a0c2a342ed8c5e0bb2168c62f05a109d6141827506fe322a16cc62f05b1159e3178566853f0a0c14f4271850609c215ac27505060ad205bc283016d0a8e141862f04ea0a8a003c275050618bc00342cf84ea0a0c31782cf1a9510d613a828308691b4613a828306fe321216bc28304ea0b5a15fc28304ea0afa166c28304ea0b32125c28304ea092a2abc00b0aad135e26c84d68473136411c454589b21512265c4d90995160631985808aff18cc2bf42fb867e0bea17ec33f1b4e0bf2366c6331ba51b2e3198dd48d9315442aa81da8d8f226c27b425f8eba097c4ec423f88b210241a4823f08da0aa2362c1590a31082e0ad81e48413275c1048a2104151b0e4ec81db0d7a1d3c24446c1881e30f462346bf8d961b1c0f740e181c627fc070451b8a3e2a5428d46bd8ff21fec0ed46bb881a055c13f46b9939a02d408446b78c8a2a0c31f426584ca2152042c08513a51ad64ec833305cd1ace5ca85c9172509365a88b53049a153c4e546b188ee0a5a2a9c58b0aa6076a357c9d70d5b08b410446ab9c0a37b46f846a98e3618f2353cdfb0d1637f2352c2750506301416b46a387c229641f146a19156221234fc9d1045a1a760ad819c8d370aac6928d091a21194660b865086970f3c2a1841d0d2102ee45b834b064e02ec2c646998f0a1e240ed4697879a2772346c70d13a5154e4ed89650ea60732005c2830aa61a5c60186950d1a002a34bc29f00151a563108bee8c67277c6e683731b9d0a0e14189d289b313644ef462f8c5e18cc4ec433f9b5636a419f8693913a272a348ce6105611a3613880b68d17240c48081ee826304c44ed4117972a045c5c946898ea20732343c03700591a162e285c713d91a0e5378448885f27340f784cd0925010e217804300591a064ed89d3013e028c2ff85ab031a128233fc40d07d519f648983f787ee276a2e6c9d1009a274420a815b04fd060627981810a5d172e2e685cb13d9183e1a8860f03dd19ee1a881ef0eae1ec2311c6230f61195e3ed86568cf3114c21b4079812201e233bc3ed13d519d64eb822d040519ce1a18210826704cc0af84dc84f7380c70283db1bd637c2080c137020213720dacc17036a3062129cc05082d092e129824b04f5075e0eb89ec85ff18044e9427585fe132413a4671982e193460c466f9bf6240c6fe4621982e06ac60c40e993ba03a452083b08433274c10c86210bf6062432146618bf61934321465f90be147442841478892051c24440018e9e000232ec1b903760762056c08f0159196e3e68a990f9d196626687cc8caf130448c85ec8c7317d40ed46379ab2358231ac9dd1bda0f6c2c18df31c061822319cccf04be3342318c45b13b90cfe6d4833f1b5518be667875d19a118161db86048c53215409a884a8c4f1d6c479462598d21b1c6354211842e08444f5462394d21eba310c9d30432))) (q (q (ReplayFast.packedGroup 6 0x277a056c01d01591aee1ad83f50cfd088638f82208937126c4ec418d831a272a2d9c7890b65171635d89d085db17144e6405380a2014a0a4c6030291099e3b6826683af075c176480b85721d9235cc9cd0d061ae23fecb9517261ff430f4753862e0a3a368c6d105d9046619f8d8f0ea504164e681190209202663f877283cb077c01e81e48fd331cc26344e998aa19a2153cd6d1ae909d613a82a684d709ac4e54493939a124427484928c1b160c306445d88ba129a0ebcc3d0da1065e38587e882c7274c0cb81d70302058a151c9d1180a188415145299b1614a2400cb95023e2e4a396cb9302421cb23fec00500f510be6348c6b03d610ba0f6cc6918d60f640f681eb09651fee022828e8fcf0b746f9452985f61c2a06bc0d70a5117ce2f987e68ff3349425547f78d9a103a3facc8d0f711e0e6fd87831bf91fce61085dc895734ec3f3441d9af20f3c6c782d50e660ac438584ab08391fae6b08d7484d3225c134466d8af6363c19f87330cd91c4e69e85750bb60cfc6b285831af21c4a3e7c45d18911f1e22e84c489bf137c20e448992ca1222389c71309511de600281988ee7322415347538e66160c3858df31c061d06265834a8e5b048c4f546a58e5a0832336c5830e16183630684a884d30d441344497897e1eaa058cdfb0fc637f201cc04b016200e206ac76103b6133c06a4353892e0d4a2c7c70d13a514d60ed82ab8a46163a003c007054614d41558d0889ab135429a451b90be146a335c9690e8112b64e98977095908be63487cb18d5058e0b181ee840708bc06582028c2f22d43b943a393ae032c30b433b81960e8a06bc0d706750d563a983548937143424d442f8f960772050c0a1085d12263ad84888a8f1d4c2a444e994ea13a2134c5ed097e09a22a1c21f03dd075e335866d0d85073e0e781d689b3150c20e440f8f9e0b7426c85470ef10a2620787cf05111a463e7869081831f1c06086a48fd31f3c2a344a98f9e12a229ac40f0a6909d606087c704e915ce2078572884f103c21342b581820ad2003c0c10f8e001a21ac0c108691b4606087c70da10b5e06087c705ad0afe06082be84970304125445d8f8e11722abc7c70aad002e3e3800b187631421e7c7cf079d10763e7841c8fcf103c6a747e58f8e30e22eec7c7186d176e2078d508937225c2ed435389360d4c1ce459b8a9612442cd4327863e28741934105811e04120a6c14d0a310b3e4e6854b116a177421742a38f8e103c06082a30a6a1194167434b8f9e15141a540298cba00a23f1c783043e1a2a3f0c5f90c5d1f7e3e380c1086a117434a82d6898f131c153476f92ce1d021c9c953154a1dba1c7c38f07260b8a3e9c7f50e8911962328d1c8f9f2774724845b1c95103e6a2840f1a8a1fcc6a3440f93b20af46a3431b98c6103a0c6c33b14ce0c6a0c3c18d030d1f2e0f689d48f8f30b40df8c2e8d83315463086c08f8b1c2c6f947c398c21ee463b8c8c89a7134c17647c198d207ac635471983da30f46358c470e311efe1928a4906451ef64eb84770efd1eee1a380b506491dee06089cd16fe045c15f46098cfa0f8a166c0c1139a2df435982be849b0304166860881832d445a9824d01822732334cc4918ba1dea0dfc1bf0cd2275a3dac7491a5112664ec88970a1a12623b2c333016a0c8a332c6630cca076a166c2cd04961acc5bf475d87f60f8a163c2a718e63222034c06903b9011e171804705d505664ec850d0f6904fe0ac813e854f1d9415342898eca156c631828918ee159c6468571058e109c3a485751a520cfc69e85831aa21d7425442ed8eca0bb23dcc765058d15863b285608f6f1d9414442a38eca0a8a003c765000d0b3e3b282ce8f6b27644b484888a9b153444688848f670214275866d13a503264eb822d040500b6064804b00591ebe21e84808f4f14b40d9818d03dd1e964ef835b0f470fd41f247a192d21fbc4a8478f8516104c219478d86a209a426085ec8f070f2c34b81dc86e70dcc4ef47818d7e274a3bfc9d70d5e285433a477d982e195460c46258c4a274a3bdcc75187a13123bccdd91bbd1bf634b86fc8e4b036439286428eef191453486428c07180c4e947758462139a281c9d30a0619b427947738cbe179a1a6c34d13b11dc600281ee8dfb0f2c37e47058a46139a1a6c705069915ae4ee815b0ad51dbe403894c8ed72744116836a8ecb325c38f8c94816f02dc6028c0c8ec7274c4b384f28a1f162c28746118572184203dc5cf0baa07ba039c54b139901be037807305d101de03d807705d10c064e581d90b7a0c021b3c9dd08a60d9a296c9db0a5a2a5c27d46698cd2274a3b0c55d0abe076a0d2c1a9034a27aa3afc8810f160c7a3aecd650eb3380c6bc8df31b1e1ccc385421393ae02fc109820593ae081410343a38746275a3a6c81103991b2e1b783710e5918664ef84770c31156e2ad8c6118a918be4ed89670399160644487f5110915fe2b28520854b0a944ee42fd85fa1602168c2fd0afd0a9e15382d0853f0a7c61240b7816e309a2c0c6cb0b010b763658de485b30b6431782dd1a351d2e16c8d168e930b6468a42fb9b460bea396c0cf0e59153e060854f1399116e22d89d48e3f1c7c4e94565818215944e640ad803e02b22a9c55313b50866109821882c7058c4e9473f912e1cfa381c70313bd170622985c08d0f) (ReplayFast.packedGroup 6 0x16fa196c7db0e790c3e62a86d085b722d428e885685a70d241a181a4805b07642c6802c8173103405c42af93be0d6c20683e684c7342426a422b8a8a0d2c26c881b059506d61b689de835f0cdc3494195982e30644e881b5035d06460df80c913a9046e0d3804906c904164e6837b0c0a0114115811b051d040e6f6856713b903a62b280bf074901861458851061e274c03083730fde19aa030c10513ba0c3c4e9806110a2104c2e9810300c2277418789d310a204143f7841d08b603a43358667180a0f6c6f6870d1c6a104c4ea8c5508be056c2b5836b1ada09cc1318049009e013414c853b09a20aac15281dd16fa34c432e824b18fe11ec37d8c3d050613dc70587030b16155c05b8c0d1b2e34246ed8c4b105e156c3608c47079e1fd462e85710e9234a469e85730aea0cfc2c184d7056213642658e031be61c2c3998d8f1af21fb42558d251a221dcc639871918d1040e4e6804f0dba0d1c3f7841d08b603a405a89cd13ba040c1478111062e0dec13083b2823316d4412410593a61c3408c89cb0a1a049408c89cb0a9627341a38565061e274c030885108260412092c9cb112e130c2934105939a013c4ee87ef083a275422d815b0476041c07482730209046623889dd13aa056c209830f13a621443f7841d0c6209cc03080e90c3e104433584d11ada31542b283db1bda199c71a85630aba152c2af8d9706ae2da470586190f46376c1268c7f104a2fbc14184330b6a094c05b88330502119c0c88c4d0d82002c684855b0ac21fd43a48119009e0a6429d8b7d1a6215c469480c11a7a19a42b987730aea344419f8d250b0612ac0ca411988260a046848b69049a1e8c5f7825313ba00246cb815b0c6215a41db827301d2187c20383db1bda11ac41e859d04522df41968341024a030419286690232355c16d82d301c60d6426482ae88e32734027883c86af25941ab41199c1618644048118888b11142a642af855e17b20b2c897098605943a7847082cb154438a85b50d92059431e447183221ea21abc58b129d04666b684d102310c3e030846f0f1d018642889db13a61c34300897708e21b4c281855306e6231c2da89db1222276c4e986670e6a272c38686d30a16180418789cd009e214420989dd0b7e15fc27a823106ae036442681ef000a0d1c03044f58c3213d22a9c66713b625dc30089110e9a253a238c47106da27721abc23107ca05ec1ab4471882611bc218430f93b6274c4bb86010e1a2144281830f08e218b431585b50d7a1a1a238c30f13a621443f7866b06e6274c428870d0cce20d2187c9d30e1a276c4bb86010a060c3c316862b1222154a187c9d310a2209423885d106da2772154c30f03bd091e39682470b91090612082a882a305440ee4717889e1a0a321c1a3034108f638b823c863f16f418f42358e1a18043214225844a08d242cc60302a9214e13887f3180a3032428c9dd10a20dcc1ad89db12220e2430089d290a30a2c40d841308611d164b4842c8bb321743a24211912e1762106c211041921364e985fb0c860624298411f88ee0f8a082c9cd020a047a26ec4e514fa137241fc89709860f4241ec46b0476275241dc9dd02b615a241bc47707d506be0d781dc906b186440f431984760c623a9c231045a20d211ec895047913de2b188af09ed1d1642c82c509821d4a27bc4450b0110763338744835b06b44f5419589ae1fb420e41199a22065469587e50ada35e42b9857b023108f64cb896109ed002622c823d001120d638a854b07491ce611d836a8cc7198c39c4535862614d2419c67d07c9018e031806b0dc920c64ea823b0e4920be129882d8d2a1fca08ac11506b120a60a985688ea7120c31f431d85160c72392c9d508a6056c0ef420b93aa114c10546538e1a1994290425388fa094c2ee4061939a01843a945fd8eda212a074c9dd02a60eec07444a5882610c2121c9db0146029c2fe872509e103e6329848301e203e412184a4904b199c386881e904327340878108903f148453e84f48aff08042bf481d98e61ee240dc47913bd1ab63a486ac8e83272c2aa8740823f047c0ee47d393421f4a1d6c3ad13bd20664e58b690ef5126654e8498902f34f42b944d59a3a0f7c26a451f865a0d0c191434d912e12e41e842d585aa0d32289c3030a250b563aa851e82b3225c0ac42b185aa0ac240ac8511532213a294cd611be635d429445e98bd2274a396c72d1729204e4bb814690231a0c06f451b98aa09d20a3c50b0a3503b60a380ed08910bee6c582fa8e5702d4395480f8e9634a23d7cd8d05f502be0e180ae8bd314343878180843b08743d7450990be17a216fc50910be20e2165c2cb05bd203611882ce8f6f37b414447419396225c25c826a8dfb092c20b46ad9a52150669e87e48a7b35b429b4513865e0c9a26fc0910a25136e35689d6884b2e540978b92847337846f88e05099608e416a82b109be10946ff8e0107b6376429e40e59a1212c206fc0e501be150404284da8d2335ec6c744a5894a08da258c4b107be12aa2edc85f10a516266fd86fd1bf9159e16e86911be60f6c70185890e810b663db82d88ac315842b343cf8f6e159a16ac3cf05a90b2e1e782ca8ae7176c2b947ed8bb6359a3f2c5db1ac90a7e14f87e4816f02dc3f247b9991e1ee22eecc230bb9122624489d886ab1fb41aa478f8f1e)) (q (ReplayFast.packedGroup 6 0x21ba177c9d901060bbc19c82e8892f0d4424b867a8db327440ad86d88e271d242b88d29084e1c4a27ccc0d0fe50d7e27c89da827b0d7c09e442192ce17044ee439388b6201c21083928bdb1c342f680e086770cec4eb46ff98c231da332c8f711fa27b22b2c66f0a5d145e68e83df0ff1120604589d30e1e199427f85ff09e5080610089de877f1df4240420186f21862050c09d0141032e06589d08143027c05041f98922145a0efc3bf09ca024c0ef414f8e2a274c332860109fe13ca065c157033a05bc28c4069819627744e687c913a2186445a80bf1396277c4ea8865040207f40fc85650bd610343c5863507ce1b140a7867d0c061bfc293816f04a6130c371863b025219541be80510ed500f64ea815b0e7a082c392803d00d1145e387818c8397072c28b486f90de2742439c9df081621ca22ac9df0516115243ac78b0fa121ce145843090cb21944ea486f882a09fa432c865017e272a432c9dd0f9208040fe81f913a217ac4ef8527081a19341f3867d019e163436286030dfe05bc261863a90c7134431b486193a6199c250485f9b020bc46c1450597de05ea27cc4f9150a1412323c6010c8d21464d087ff10a11ff661e851a8f93277c36589dc8bc317844e643638c5e360a09fc0cf027e03441b189de8ef31f043fe43d98f8212cc1ec418d8a0e06322e2c50703dd131e2da83ad92221804354413f827e032c4e6413f93be2774263878b040207f40fc8565017e032c31a828b1396086c45a89d5027e1b144e986030dfe100426185b303b61da40a787c90fa20eb43ea87db0c7620243268526829f01442e2413d827a053a2ebc7210ce21de40ca44e987e619fa093c1b113d5019640285d680bf049c04180da80b3019402f8058898f08044e885eb13b909d631587ba84a7130c31e4005818230f4262824d04a613a44e984c704ea08bc1ec80050329198e33189d290bb27540ad82a4829b04f40a6416b922213c2089c11307820f1c341416782ce05ac25040f582520efc07a81ee90b718043a6485788de1af2428c5a513b906de11781b6823304644eb483d86b6138241bca870c7507563e481d50fa1118e1b984628097274402587388bab173c2ea860e8b230ae42c840d3817e034c2e945439396174c38d850d14f204920dbc3d913aa000c3e081dc833f1fbc0db89d880b327440ce8a09033d00d601a805903c1120633885430329093e1278436842f085c240452f89c6000c305415393a625a4286852e80d301a40a981dc875b19f41d683e6906b162c3b743578fde0d5a412c58b12ce0b021e4c2930791207e14288368f631e2c22343a58cfa0e923bfc9110ae51bae1fa82ae86570d0c19587be8cb31f6c32c46878dee1bac16041e38126078a000c699000112a66b08d7b0af60cfc2c18687095115ce2b989da8a7b0dfc29e8d8c85b7275c32e877e82c3273416d851d02c213923a6c5b50c791af64ef840d06da0f9a34ec6670e1e117a335c9df06e210c22a9c8b10aa5193e142875c8c63114c318452793a2103434e45178e9a1ec2275c6bd0cd5121627e851709d5116e22d89dc826b058409a84dc87ff11bc242429f853e305c05b827117de28c460c43358cfa0ffa076c33501d903e632780f882a305444e842d593b2225c16a427584ea0b5e16b85268c0b0b5c30246d3907a2742252c4a513bd1236455848c8d1b1a3436946dd8dba276a39cc73913a11e9620687a48f471e8c4ef411f823e277a409c82513ad1d763ae89de843b0cf410e4147828e27620acc15913b11fc640989d8847308e44ee4615875a246a1bbc37703821b12160c9551542253a057c2c1015d08f648b823c89bb13744e6428d851a1852376c81f13ad0aae3f882aa8c17182c6c040178036005c0ca401d804200740ca41b593ba06d413c4133825204cc36b86ed0a5d077e11881de832f276c6ed81968dab08ec36a845e905f162c0c3852c84af095c4a9444193be253c4ee83730881194e32989d69053089c27146318c621704552894c80d3067439e80688767275c2da8652875f27741d98a2f075d084e4eb847704251cae145872a89df1f6c27743318caa18fa020c33106560692019c0410066078202dc05b007e0782246c8b7116a12343df42e384be0b8a305cd830e46182a404c9cd092207bc28e84e48f9701ec26e47bb8bea1aa23d4c07700de0eba3a6ca670f5905461b2819d0092054239ec19d004a09fa395c3330f751c664ed860112ce06ca380c9df04fa0dbc0ec46f18cce259c4a8402d84fa00b2057c07f015d1b4e04286d28dbb18044b384fa809b076402681a08d2735ec2bd833f0b06135c15884d909961a1e7018df30e161ccc334c2a71b210fde48a83f68c5f219c43589ec8c0b149c3b945ed810a13ca2e8c9dd03ba0dec41445c98e02043218bc3170992038a2c0c0850d1a13ca2bfc6f113a515a62b489d28ae7180431745698cce1c34257456780fe03822abc67d07c9046e4e884130235154e3c385808a9b05040c381ee8a07274c4bb85030b1502b63e580ac8a8b0a0c4e88c05181a20ba293c24d050630343f984e88a170dc41b785bc8457132c11544f78986244432344f586661caa238c9d1033a09cc0d142df912e0b7a076c899066603b21d2c9df081a0db4270435593be10141f783e286971a641aa43418b7e277219bc9df06de) (q (ReplayFast.packedGroup 6 0x10344e580510bda27644b389df0cce0db420689d5128623240ab870d122218042b480950d1203f422f80748bdb220c35e843106ba0a442f689d491071c344888601023a14b40d9854c8bdb0d9428cc9cb066605bc0bb81731145055e4ef845306da103402886bd0862055c4e684cf0b160d9410a816f0b6216320abc9df0572183421d840d06da1af41fc83ef13960ccc05a82410d06038403f888302ae146430185ec914716c418048a18d1616aa27ac28b09e9190e29681b30a990d76149859683cb079432141bd86ba06f241cc9690fde20e20afc15f0d1d1716333888c80ef117403b459b8e1e17142cd48898e1e22220fcc0a503f122262da8888913f01440bd83648c37315430d489d85ae1a543e7489996fa092c4e686b3059a225641b87fd06c618845f782d7111d1c4e3fe87df0fea1c4a446c81b08ee14920b3c167028207ba1b1c7cf06c5221662e888a8f570a2c4424745891e35642138744837b0ae40de47459c6a123c0cb8d590a8106f621f81bc8d8f1c3c4cb89630d8d156644987d70f550d7e2ac835e8acf27643f7874486bf268435042e386be04ac171445191160b5c62e436398aa3174446856686930d8c271424188a20d24120469b901e1a6a445c2c707b201da2f8cc550be2275225fcd11097d175e3e785d705ad1b8e2678534824f36046c1867b05ee0bc4093461b8f9e186a1b1c64b06c518ee3718c7e823b030c059863a820b27341bd811d020912fe3a484be8be330f42f8888a9123344469284ab0951223e62a8c5d13aa20742b383d9111b30f43e3488b80ee0f6416344a99ab212a234bc6010d2d222630084f68fdb24443f647a596fe092c61e8c4718ba274c4e680050fd220040f6410d939a023c087810c8a031e142a4449d893a140442288388d431ffc350437f86fe377a34dc5410d361e9230dcc5d00ed102e4ee840b0c35221e1ad89dc86330c644ea47458e8a2762442c9df082610c20b5c16b13b5198e38685b30cc6076a224c7650891220e2c684468d8b27444ee836d081a11bc4ea8453107616dc1f38293056716e41c083850d8a0aca440c67d055d003e0078595027107e60fc89ca8d432234350487f81661eb2394c37304a21ca44ef45498ea21522244c897091121f62378692897f15043d284b988ca34920b1c9d313b214344b484bf0972058a1f4c67713d6119c1f440258d3e00943b546979222094a349c9df0b1a111a2eec9df08ee1e3a126c24d0bba301420b41039bb235e42bd833f13b637b46ba86690d261ccc6fd8dfd0cde040c34b837e80ef30f403b487b980a1bf203bc53118aa1f1a037c07700de0eaa198c4c106610dfe1bf852f1b1521e64e68b7d0d6610d2438c8a5110e221242ec7c70d2a11f242bc9dd08160eba2edc51d0bb5189e4888626907b27542ca88308813070420448298c9a190225dc0930a46275425d89cc8ffb131436047ed898622343d547e588b6114c378434b8696076a3c0c66708de206c412424b8496177460286fc893312644ec449b85ae1f3c3c08bee89331d6c4bb849909351f7e25384c50ab61b0441e45ed8bda274a3dcc85d13b90ad641b82b48f4b34fc3f247739a7e1fb23a5cd3d0fd91d263a58d2a8adb1d242b6456798ea1ee2298cc750ee50a7e14f8c4a89d30a7c626400b853e002a05bc0b71895131605b8c4c894f02dc00540c18182129a23ec0c109890b5e0608c48849b093423e4283849a0a0a125c24b08f9053e5248530817721c405d407580ea275201ec03d13a104ce16b87fc8203040409940138026159a045c08b029d026e1ad84e88003026c000451b85ae146a368c87913ad0f461f983d08b1f1b444ef4145828a163a008c1c700211a9635289de89030264240477f90ae277a383c9730e0d067e3ff819e8ef31dfc4ed464f8c9e277a2a2c7a513bd029e04f80a685b331fc1268283016e15143bc82d90fea1f7c41446a18f0e1a8243cc5550df521be1b9886e90ef0d3c0ed486f8bd6277242dc70d10b51f7e60289d1139a2dfc08b87de90cb10040ed483d8fea0b6241bc24b050520a66268c4906351fe61b6867e87b308bc00b877d07b11de60058c4d0ab5186e4ee835b04c115fe4e9850d0afd17ce0b985268b93347469285f2832f376c2bb833f0c36065a298c5b90cf10a3e14788b70b9106264e9870d0bf614c40c4864489671c8440084b303310f4633e84c307a10236118822d059101f603e808d057606ec066475d93be10343ae45538ac626842a946d187ea1382312c4d30da218943bc4567939616f42b347e186e609421e5cdfb1bfa24041e583be8f0318844e8431386260b7a352c40d107906964e881a50dc91836237836d086d103e4e8804f082a1b62008c013002211cc352432d9bda35e42bd8d91067e1ccc207870b06fe18346c5866f09c506be44b832c817706bc44b80bb1395163e301858f0c89190641b8640897716e44184095812a022c48884bb0e99181e4e889d513ba103403a43fb8cfa0fcc1fd89db0e36181a053c0a70f01127e4e9871b093d123e3f7841c88132754229848e86830dcc1a042a988b60aa2201c403081227aa20fc37308b6107c21547c98fc2276a33dc8290c1501d64e889dd04f20d9c03a803c86c70d8c6c0426193ba09841dc83ae8adf0ccc18f456d8ada15bc2328d28882f093420b433982b6) (ReplayFast.packedGroup 6 0x1c4c2bd8c7f0dee086429941b783a61ae2075cd791bda0cb433685171b02360c68880eb10d206dc3f4426d870e07ae22d85fd075d00e620680390e0209420bfc9d90cce1a344b386010e1a0ccc1c7891109f615240bf837306de0dc442887190dba0c7c2c6854d042a13043a6417f93b213d4199840d09f61a341c789d508d6056c3d48333091a1a3433389d502b610340a5c5491222259c300870d016a05042798861029213fc2bd8227062e10620a4c09512221d342c584c10f4d02a6300870d13b2199c4ea823b015e0ae427a8967094216dc15c845306da056c20685b9052216341ff8139041607ac0a4814b04da02a20bec21d081a09041b682b913aa02bc05a85bf0d7a1a4c0a7829107de003c21d817d02fe1ffc1af8810867b1e241be8351067913ee3c58787064d0cb66ac8d6109f635d404e832c8b3f11e43c5875f100e10ac1b984308af70df409d86e489f735e42bd833f1ab237b46b084a90cd235d42c487330e461fda1e3c0930d710f0614a85cb06f90dd61e383c10c3d036e0bb817301b50b8e2da85b30ca507963ed811d0fa104ee26085ee815b13042dd40918ce20efc052837c80672754019805b015901d64ea823b08a6056c206883d0b2a023c04881e502761bba031c6db00c60772037c2e309f500f61bd827680572754229815b0b2a1c9403a803d06ea00ac03744b5834e1e92221c67d07cd10161f6840507cd0cf625a87ac842f0fc4221833d042d15ce33e83f50d5108ae2378e351c1608aa25bc62d096d08961f9881e841b089410640ad815a218225cc5990a4d0f1e30f83c70849121611f840d107613841fc8112889b259c33388610a9a0d4c479829f932e1e64383400b8016156c61e829e879721ec30d438f871e1a921e2cd091a3a0f7c356438986a6188a1aecd110a2d0b96028836a843b0fe410e42bf93b62444315862d0d110a5e1f986a48513206c327423393b618044b3870f1222025413a868883b30a0c6068233086a2274442413b83b20de409d813883eb19c43be81f483f3272c2a580a303f109be15f885c837b1d2c25c8772834f2e542ef8b92833f3474407862480af015c137419b88e606f20c9c81d0f6903a61878262816702cc09940c798d6029c63440b38efa0012058c91113ba189c1c483bd06b620ea04dc88b1a21009e4ee8b690506064c5f7824d098a1c34063809b100620142da80b30fde27644e5868d0666356440389d505ca365c70589df1ada199c71a84a700a21034235858f139a2df46ec836b0ed60d941188c7f01d20f140cf8297004e167c68e8d0903da02c433d8b9507be0b5c3db419393ba031c04d87ef13b2201c4e589d505ca277c206819305160cdc335856e8327031c4ef840d0c9e342428c8dd913aa056c0c9809b0fde0b946cb8e0b1ada38d45b4828300a2347426683df180a1dac0cd8c0d18fe069c11981ed016219ec5b48283098a35642538ded051230f4623419380a2277c4ea89cd0e72277204dc9cb018e275417289df12ce199c4ee840d06ba1c34300846b139a026c145878f10e6018448885ed0cd60dcc28589d9023a13ec0d985730c661cc426487510c7a216c1fe86f30899026e4ea80c713ba0d7423589cd16d20a0c2538bef049a13142ad89df081a37b41728d971c1635b43338e3500a2347426684cf14d630143b586b7082e31fc4ce89970326180438689df13ba10344b386670e520a1404d86a30c1216a40d9854c832734241ef83cf0ae2064c4ee89df05561d6c2c587e50ee21de20c9cd59084e0f2c1b988c7119224ec2c584e10ec2121429186a71096064c3b681ef075e19c41c387cf0c361ff46ec888f101e189444843cb894e13142ad83cf0ae2109c6f689dd1c16277c71a87e50ee21ff46ec87f50f6a15041968d751ac212ac6928d110c36306432883cb06921c4a235c9df00a21ce21aec0c713be277420689cb13aa0b94028835d0a3211ac416828b0f560d0433586090a161d0c319821513b21d6c3e484cf069520b623580c713be2774206864f1a1214646ec805113aa37b41728d971c1635b471a8b69050634741ef84cd099e30141b2876b181a069c63f8233016219ec416875b0556162c3bc482d9ab21c4a235c9cd00a227544ef873913b90d164ee89530b4a116c13942e593be259c333805113421ffc4a7834511920b94046846a8eff2734083823f02251dc64ee82af06b60e1c41d46b78cce20d42ae89dd011a0daa323c805104918961ef85408bdb259c33384408b1f0e3c157451993be10341ad858e818f27744ef89d5018e07040e1887c846720b412641f58ee20652008c9df038a07d4119801110f9017e02f89ca889b12140f740c396d2105c4e587c70c4902ce06180b30d6d10de20681a0846b11fc11a41b58b6a191a0abc44d086d031e06389dc8207358408140fd8cfa1af2063c0fd02ae031c38689110c0204744ea891113be103428c81b5070e1dfa063c15701fa1d6c4ef836d081a1af4218864f0b1e19f43c580c713aa1466229836d081a1fbc3f8875b12ee0d9c41d876d0d1604c416281ef06a214aa063c0c710fd055e07e89df06da1464028815713a9146638689110c0202544ea84530b22140c1c440fd9396276415c833301fa1a341c7877e82af277c1b6840d13961af4218835d052214641b240fd93b2259c4ef866706da))))) (q (q (q (ReplayFast.packedGroup 6 0xc43a6405780521d4448886010e1a1f6c3ce83530f361a3c3a683fd09fa183a018c6f30dc21c12017c401046500a64e688b5002a196c3b6884903a20eac26e8021852a1f8a006c7ab13ba16fc00687ef001e273445a802113ba007c20684430eb60aac4bb89d50f16151c28c802f0556133c01486e2805f00bc3b683af0ad6104432f81310fca0cf42c5402f939a0aac3ad89dd081a110c4bb806f0bc6162c2d940298b161f22006c70d0c02275401089dd001a16fc14982910052003c4e687ab116a14643c5840d07ce259c22189d90cce0ccc018802f0eda0ebc2b58459089e015c160852d0fca26744cb88f9120623fc42383c109b900be4e6878b13ba14644b38667002a1f6c3218549139a199c4648761005600ba037c9cd116a00541a8851d026a0e3202bc3ef07f215244e688b513ba23243b08057100a100429187b309ba139c097823101b6149a02bc58b0b6500e63ff89a10c6100c64ea802113ba10341f3889e805f1f543ed8967094215341a9829f09e100ae4ce872f0a4900364ee89d900422754229800d00ae1aea006c9dd088e277420689d506ce1db44ec845304f2259c01084430cce056c00789cd0f160a2c2dc8293052222d42a4800d005e1c7c38487110e1e009c00a81d50fb61f5c1cb80390062157c0ef806f001e0a2c4ee89d502b627643338021081a110c4b3845306ce1db43c585b90a920034017870f004e273413c829305221c7c00a87db0e2222d40ea87090fae0e5c01c80310abe0ae40a7843b04e6087419989490d7a05841f783510d1600ac2cc8227026208c411483d304be139c1eb82ef03c607cc05381f080df14b445088ff039e1cbc09440578b72164201dc8b5071500e64e688b513ba10341b3876d09762014425403186661a242c5821b0a5a0c0401d87e2801b273445a8291052627542dc89d90572277420683330c0617e41bb87610b1a16f410a800d03b6024c26784e7046200aa017c9cd0062009c26784cd080200ba018c4a10a92273445a80150fb61f5432186bf1192078c10587610ee900be2c586428043003c4e689d500420aac3868601012a162c00d402193ba103421889d513ba103401089d90e1a180404a800f139a1e2c14988b50a9200bc15e83030436076c27087710a4609b2017c9d90d1a2774199858e804300844ee840d04a1008668489d913ba1034199800f13aa1a3421889cd13b200847058e351bb22774333815b081a37b46ac870d0c0202545be8bef0496244441b878b05160a4c1488d1d07be22d42a4802f057a0c441818d97043635b40ed87610802148c3a3802709ba139c05682310d4e0df439e85270cf6198431d8712805f15244e688b512ce27740ad840d0f5200bc2da88050802148c2ae802709ce08c4370836b0e7a254c029841100ae099a017c9cd116a259c300870d0d2e009c017851d09ba04dc0af402f8e1a244430080d90eee152445a8967081a02541be82430c961984324818b02d21a7c12f806f069e143c40982e90742148c4ce8997127618bc40a402193ba103421889dd081a0d9c3b689670c021c343338141094224443c5828b116a15240a481e501160084013801506fa1e6c20c402193ba1034300896704f21b7c0b54015916a1f42007c9d5016a08ec007897700420f243ad80390cce1fbc4ee840d02b6007c28c80150042003c01c866713ba007c28c89d502b61fbc3ad83c912ee1e2c14580b106e60dc442887430b4a107c3d08319006200bc05780a900a21ce2054c9d5132e26744ee87ef0eb625dc05a80a912fa27544ee87ef0eb625dc05a80bb0fde25dc3ed8353073a1e7c384850910c217fc1be40bb8fa2210c1cf87bf0e7e0384077873881531f242f180ed01521efc07080ef0e7102c64ea800f0042277400f878b016a1fbc20684e100ea06140c1821101bd005600a83410b7e19ac30487a10e8618cc3e485e30552085424c87f10062009c057831d067a0d2a057c8b70176210422440a9869a0c4c134407593ba103427083f907de08fc38b8484807300e41b689dc807300e42df89dc807300844ee8291079210344ea815b08a609cc03a4021801e1804386809513aa140c00dc9dd0fde18044bb87e5016100563f7866712ee2684220400f93ba006c1e489d9002a0dc4181800f0cce214405a833312ce0dcc160875f0a9227543a1807f042a1d94206823b0db2149c07781ab01c2222200ac01b13aa103411d83e70a4e05ea007c9d906da2754057801b02b608ec35e869302fa00540078409101605bc07b8436803f0a143ae401b93b227540bf82bb0036012c3a1401b8e1a180405489d90cce05fc15d8039012a342470589671c6a2fbc13884a713aa08fc2068c551ada356411d80b5022e21cc1f384310f160c44182858d0a92365c10d81db187a0504045801b016e2da445a855b049a2dfc410877b0ffa311c060826f0b12223c2b0856d078a109c0758dd90ee210141ca83f1089e06dc09c401b8e1a18044ec866702fe0aec04a840d08621e2c2a4858d0436076c1f382bd12ce275427980fb003609b43b8401b97de02a44b3870d0c022764333817f057600e404a8873081a10c43c585490b1a086c0ed808b16d209340a083111b2e0f7c68e89111a120af46f689d508d6382c3468e3504e2056c6b683331ab237640a5801b0042007c1a287830c16) (ReplayFast.packedGroup 6 0xf7c6848d1d0a322fbc13884a70e1a10347058d971ab2004445a80431c6a015c2f586f70f160a4c14883e70042016c4ea855b02b608b432e82e5187a35b462a803d0dfe15842b88427032e0f1440e8c5d188e092c1268b7d16d200dc2b988590b1900f6635822f06a600f202dc271187a02da02bc011001a277c4ee881b081a27540ad805b0cf61f6c02b405b801a276c4ef89dd13aa35b463f80431c6a14641ad881b058635641ef8d091a3a2fbc13883db1bda382c6cb8ddb180a3154389800b10a60f3c1ec8571084e30f40cb80b70f860f1202bc8b513b6277c1ad87230cf60dec26684310f1609da021c9df0d8900466ac8997133a00344ed89df13ba0d6c40d82c307be342468e851917de09c4253870d1c16365c4e68b7f049635b4262855b008631fc2f586f70d820a4c14888810ac230f42b88c47084e004471a8021032e0f144ea865d006e16340aa860304a600fa021c00d13b6277428c8bef04e2129c5bf824b098a156c40d89cd016a35b46ac89df06b60b0c1ef8d091a3a0f6c6f68e0b1b2e376c1e78571084e275401d8e35187a311c36087f5078a065c254867b0a2e1df4688887b00ed00fe40c888e804319ec26080208023277c1ad84050bd60a441498217016a103415c843f04820044127851f0896083201dc35b057210fc0a786108043276c1ad8d811b061c8c33d860b10ce0dec04f80210c7e051433e8390807307ac1d84037857601e201acb7f17de092c5b4881908a100c60fa8604805f0d6c2068224805327340888045051d009e4e680b513b2043c041810b007e1ad2010cd811b06138c4358482801b00344ef401f856a1fca00dc4e30c920d22007cd0906b90036006846f0cce11e44b382c106e6275400d89dd081a231c4648477001e1d8408c808d100a0dac4a982a10821003e00d806113b20034237866708f2259c16089dd06e6119c4ea89cd001e02d41a3804f0e561dfc1c9883a80370034237866708f2259c16088c708ee006c00f82ab0231007e4ea89cd04760034237866708f2259c16083730036123c22d883b13ba056c20687ef068a1c34300803300c5006e4ea800d08de199c23c8967058227740ad840d118e23241b9847713b20ccc00f8761116a138400d802102322014200852312a60d143d9845b005205dc0b980db0346017c013823109d900a60ce823109ce01441b24027806a11c2010c00d08de199c23c896705822774206837309c20ccc4ea815b149202d411d807513ba199c0138739010603fc238803907260c9200dc00d08de199c23c8967058227742068a4906e62324463801f0ec2155c27083df13b20ccc6ac8d1d13aa056c705847718fe38d4233846d17de006c38686010d1a0234138880508021d1c62a8c05033a1cf44a9834516d204ec22d824d10761f7c3fe8375070e01ac34585710fea077427884270066016c12f875716fa0ba41df81d903ae0c540cf8d130b92365c6b68102803f0034237866708f2259c16089dd06e6007c4ec8333139a02d44ea8075081a13840104027833a05dc0b980e6804306140c1868d01cd007e4ea89cd04760034237866708f2259c16089dd02b610341b9870d0c0202543238953068a116c41d803300c5006e333878110b602ac37d400f93aa273411d80b513b20034237868d0666199c23c8967058227740ad840d06e60c5418684210f522084031883a801b003c006837313aa006a009c59902a1003e4ec8333001a0dcc00789cd13ba10341b6837106b6142c333885112ce0b04009828b0c660c8414688b70e621824264870d005e18043bc863d004e1d4401885b4802700344ee836d06e6276433389670582265c4ce88510a160d6c1b8836f13aa056c2068333001e273445a80570042277400689670cce0d6c1b88373001e27343c5858d0a9208544888013004e133c266870f03b617e43214013922200344ee805706da007c3c583710b1a0dcc4ec866706b60ccc00780290c021d9c10a8549139a22d44b382c1133a14b40e6803702ea004c0e881750c2a2484122851080271f3432c86130f361e6428e859b09ba17540094037939a029a014c00d13ba015c3c5854906e2163400789cd116a276419980150fb61f5401485f90bfe1d841a888090a3a1f2c009402993ba199c006836d0f16003c4e6837306b6244400a8967058226743ea87db0a5a01bc36b844c804315bc31986090d460af410780430b2e00dc3f2842b00a225f405480290f0a01942fc852d004227644b3899d132e273445a805112fa02a401b83330a5a07340e887910076152c057403b92fa014401b89cd116a276419980af139a0bb434289ed015a1392010c03b0eda21241d584dd11f20082032c9cd03b61d84291806509ce095411885f2805325f44e688b512ce152400a80290ece212429684dd0bf217fc03d81db0ec212443d980e2815f1a340c180dc815b211411b40a9939a1f6c3ea839d0e121c9c340810103dd029e2d9887680df26744cb83530fae259c03786650e122182037c7d5139a22d407a83510d9e050202bc00f139a22d400689dd06da0dcc4ec866712ce0b044cb899d10a2142c1ad837106de27540ad840d0e1a18043bc89110b6614b43a8875700ae2444300870d12ce163410a874d057e143c260816680af15bc31982bd00861f94215897d005e009c02b87950c7a)) (q (ReplayFast.packedGroup 6 0x1e2c14882930cba00dc0408805057a200c1d085b5043617d43dd80d90c7a1634264807f019a01f407187a90126137409685cf03ba089c1be408193be275400e8c3d001a276c4ee851917de01c445a8011011616cc09f847706b617ac11682e50d4a101401b8b7d0496311c62a8c5d1a3a0f7c6848271016e02c436085610ae20a4c148865d0f16066c6b6815b081a382c6cb873d0f72020422d83030b4e05341c2860b04ee1d143ed87b503da2072040c9df003a11dc00689db027e0ccc19189d5187a277428c8bef00e222d4008808b0b660d6c2f5822d05ca1a94202803716fa092c6238c5518ba34741ef8d0904e202dc05886c10ac215c414982910cba018c0cd8d6d0cce10347058d970f72116c22c844f092a08340408d8104b61d142178192806f0a4c148865d0f16018c23b89dd02b60ccc206835b047e00dc2c6821b0b4e0e841c283b1075e09dc22d844f0eda1f74106868310aa0d0c1788358803b00344ed89df13aa277428c801101160f7c6ac8d1d17de09c47058ddb18fe00744ef800d13b6277428c89d5002201c440986a507e20fb40458c7f07be34240ad8d591a3a0ccc5f7827107b610341ad8ded1c16365c6ed80b5047608fc36c86db0dca0b946b680ff0f7e0ae461e80b701620f3c2b8842718aa03bc2ba833f0b0602441158e030f8a1ccc30e83c50fea1b0437f83d910a502462d9862b074222d44ee83db1bda10c43c5810b0efa19c4048837d0772147401c401d96fa301412586fd098a1f7c2b8842713ba02346ac83db1bda365c6b68c3d00390236237843f057202342db40ef9b02360c30582f705e206b2038c9df00e211dc63f800d13b611bc4ee851917de09c45bf824b098a02c46b68d59002234741ed8ded1c16365c6ed8c050dfa03bc4ee800d0116276a077cd0907be0f3c2b88427187a007668486c1188e1fd41e280c101760cfc6b085830a2e02bc68882b1003a01da038c9df139a35b44ea89dd047e08ec05a8b7f001a276c0ad8d5900220ccc28c83db081a0d6c6f68e0b1b2e376c161803b187a03bc01b85eb00c60abc202858d0372121c09e838507620ebc22d844f0eda083434183430a3e042408386b9057a0114049884f03ba0bc4038811481df2fbc1258c4718aa317468e83df1a1209c426280b10d8215842b8842718fe1fd41e280bb1ac2145c68882c701de1f041ec852f021500760568017003a132c3058758817703046ba833f017603b62c1873301d702bc3e280a98562008670180d28023277440d8021133a265c00889d5001a276c4ef85190cce02f40ad89690fde0d6c1618333081a365c6ed80a90d8a03ac05a813f16fa03b205ec9df081a273402286d8804330f400689db13be206c4ea8d6d13ba056c0108d590022005c1ad82c30cce14645f783db081a37b47058d971bb6043c2fd80250222206c199835b087e00ec15c89330cf202f42c084a30b2904460858d811b060bdc17882af080a1cf41f88598821f277c40d8d6d116a356400b800313ba0d6c161851917de0f6c6f68e0b1b2e138c087801713be0d6c161851917de0f6c2068e0b1b2e02d401d80250215043e087881b06662774206835b087e00ec1b382b9127a251433c80bd0eda115c2ca846104b20baa087c10b045a17ac37c86e905ca1e2c094837c821709c405b80b107be342468e8c7f10a60f3c36081038ae21fd421383c50aea1874080c33f0e6603ee2c187c501ef02bc70180f58596034e26580ac804300444ef89dd081a273402286d913a900464ee881b0022008400689db0a32277c1ad82c3133a265c4ea815b12d21fbc3338333081a365c6ed80d313ba206c0088021001a276c4ef835b058626744cb89d502b616cc15589690fde199c199870d081a02d411d803b01d6116c49d841107621db41bd80010c7200ca069cb7d01521b1407680d301d503be5f7824b0ce20f2a054c5b3116a0aac4b487ef132e267438689dd08b624ec4be841107621db41de80010bb6076c2da80a906d217d4073882310561ddc1a8852b01f2059a076cded13ba0f6c2688d6d13be0d6c40d82c307be347428c8bef04e230f405b80b11a1231fc1e7857104961ff43fa87b5102e15d419f85831c161b1405782cb015a301426586fd1c0601e43e28d110e66349428b87730c3903ae155870d13be167c07585fb030203b425040eb916a197c30b8351099a1f443b480eb015103b6413882b071103ae413882b0c45039e4268a690311038616e858481bf0b746fa40dd8e1637d206dcd7b1b2103066bc8578817735e46c840b1894e156a057ce3509ad02b671a84d881570fa44ef40a98cc6274a053ca6702c5026643e89de811b0db40a7402b8056275a045c29713bd01ee12585d680f317c44e9407586722742037c48913b101ae10189d680cb0264045400181320002031c469042d017e2aa84b680b71a8c4ef4057807a0302021c69b033d00f612682d6804300444b48667001a276c4ef89dd06b6206c16185190e1a365c4e680b513aa00ec0108c7f0bd61bdc01b878b05260a44440884d0b1a1974243860302860504413878c804334744ed89df13ba0d6c40d82c307be14645f78271094e2dfc12584c50ab6342436085610ae238d46b684d11c161fd43da8817032e1d2c28b8d110be2301437e4011932e267400689db13be27741ad881b0586) (q (ReplayFast.packedGroup 6 0x27344ee823f081a1e1c4ec83af10761db422d844f092a00a42028682806b00d44ef89dd081a000400689db06220c54219406785a2344401d85170a5100d64ea89dd02b6277c20680ab1ab234741ef800106be2da416c8571084e31fc5bf8837139a045c00f84c5016a00344ed8887047e35b403e830d08ce009c705851917de00f418d87f518aa00d40cf80c100ce116c41d8273019a1742033cd5918fe2dfc41b835f16d2007c262803d06361fd40cf89db13ba0f6c6f6866713421c3436a88870ffe27646ed849512a602f44ed83f300cd02f66848d110a2e35846ba80db05a2160c05782b1015a132c70187c505f61ebc6c08d830a6e21a417a84d5077e02f203ec00d13b6275400089df110e27746b683db1bda02ac6ac8d1d07be0d7c5b482d90ae2109c63f89cd022e2dfc00f883713b2376c62a87fd0fea382c16185191a120f145f780351a22030428b8d611aea036c168807d007613543e282fb1b02360c39182f5032a02f2066c0450efd02f660281d6815727644ea89df001a276c04689dc815335b405d40918aee1a4416880ec811f160c075408b815e02a2040c0d30561019e4e689db04ba0ab403381050ff501fe060853705a21ebc2c187c51c0608aa03ec0c10a6e0b443d780fa80e319fc19483430ced00fe34a84f88007049c00180ee803f092c34a801e8053276442a8629051e00a401f804993b2020c17c82e6807f01443e88351044e077417a825a8077161c07b40219bbe038406e827b003b02bc07a40118f8a0082000c9df1b2e00346ed89db13ba37b41ed851917de09c400889d91aae13440308d1d00760aac0008477103631fc3f7808b023234243a783df180a05640058b69079e09342b887fd084e1fd41e28577067e160c1158e030f8a1ccc6b6861c80030034008803b13aa276415589df13b6277428c80611a3a13446ab8bef04e21c341ed840d06b637b47058d971bb60b0c68483df0cce1fbc4b48147007e00344ed89df002200ec4ea89dd081a10cc352801d13b21fbc28c806106b60b0c1ef8d09055634742688d5717de09c41ed8ded1c16365c6ed8d6d00021bdc2da8c7f180a1d3c0ac8b69001609341e787fd020500064ef800d13b6277428c801113b21a941ad82c3081a10cc3c58657007627544b487ef028e199c45a870d0002039c2f3403f8d4a10cc00e878b05220a4c247865708b601242da8c050e9e002c0ac8b69049a105c3fe85610ae2109c03887f506c631fc00b822d007d01c61e28577067e160c05782b1015a132c70187c50e6635b430e404980c222d4376822d05ca039c1be403f8cba1ee2000c99d13b225a43f78147047a16cc45a870d13ba10341ad845b127625f4208883b0eda0ef400085350bea0da43bb816901f20d4421682c503de2a54295403b93be00344ed89dd0a3200444ec806109a2355c5f7827107b637b47058d971bb62dfc1258d6d007611dc40d846f18fe1f7c3fe87f5007e109c2ba833f0b0602bc15880ad0996380c3e287330c3a022c1e2403b801a276c4ef89dd06b610344ea8d6d139a08ec0ad851917de09c45bf824b098a02c400889d900c234742688d5707b637b47058d971bb60b0c68483df00761a942198291052600743f7841d08b61ff41d88561070a15c42138575067e160c05782b1015a132c70187c50e6618741e287f518fe19742d382a90b1900fe68e83df0ae100ee4ef800d13b6277428c801113b201841ad82c307be342420689d51ada2fbc1388b7f049613140588d1d09a2355c38683db1bda382c6cb8ddb0d4a10cc440878b0cae199c4ce89970fde25a400e803b0ac215c42138575067e160c05782cb015a132c70187c50e6618741e287f518fe1bdc61e80e7188e176416a803e807709c412584c50d81007614989dd081a0d6c22982b304f100464ef89dd002200344ed835b003a11b423385190bba0a2c20683e507da2754130801318fe1c0c6848bef04e2103c5be824b098a02c41e78c050dfa35b40308d5907b637b46cb8ddb0ffa1fd42b684270aea0cfc2c1822b1c061f14399861d00f212fa009c40d1b02360c00982f705e201242ce40139b02360c39180ef05ee0bc4009401d93be0a2c252401193be277400689db081a0d6c008801d13aa056c3f7803b045a066c23b85eb083a0a44149845b0cba1cf43dc403b801a276c4ee801113be275401d808b07be342400e82ab1ada134468e851917de09c41ed8ded1c16365c6ed8c7f023202343a786a5180a0fdc005883f079e2da42b8824d082e1ff43fa87b5102e15d419f8583015e0ac405684cb1c061f14399861d0e96145c03c8d108077277c01d8477001a276c4ee851917de2dfc1258271003a00444ef89d5007611bc3fe8c550fde199c4b4840d02b60d144e681171ada134468e83db1bda382c6cb8ddb18fe1f7c3fa80711a120f7c2b687b5102e15d419f8583015e0ac405684cb1c061f14399861d0e96145c6888035112e1a941e88755077e0f2a038c08b13b900ee4ef89d513ba273411f823b016a007400689db12d21fbc0ad80110cce1c34206835b007602f420e834508b610441d884070ba21db41db821f011e2084086803303c222dc1a180510bf6079c055835110e90076199800d13b6277428c870d13be10341ad89d502b601c445a85b3003a08b409f84770bd60b943528881080a) (ReplayFast.packedGroup 6 0x272c4ec80ed0a1a225c06b404193a6029c23a806f13be275449989a11286272c4ed80cf01be274407389dd13a208ec24c82b901c219e435e840d088e024c11f8527087a0a4407c82d30082032c06287be81cf274c4e5806f014e11d44e689dd03f222d4229815b01fa1ec407885c3099a077a06fc36d13b9033e2808a93134224cc24c82b90e1e11d42a7854b0de61b244e689dd0436122c2fc832b06da114c33c80df02ba21843b1843d010a1b9c26f80f480df01bc4e989d5014e11d44eb833b139a150c4ec819b13b901be4e580a708ea277c4ea89d313b6274433a86af00de275c19d80cf01ce2772078c9db0b5607bc3ab81ca819f03440678200814f27744e980a71396274404980f313be03e44ed86c48053272c38789d901da143444b874112d2049436180f1005103e628084c68127199c2a88805080217944e68093106103de240882e81eb07a42c68403086103ce4ee89d101ea277c1b689d113aa056c206846f1396029c4e9835f00de0ae40708679087a03cc1b689d11396152c34e860681e7273439c823f10620694079832a81eb14644ed40ed93b2225c2b340df8876112c30640a793ae11cc06f89d313a227544ef83a30d5e19d44e680ed014e2772076c9cb13b601bc07389dc814f275c23989cb0336276428688970fde136c38f80a7073503ae4e587d506a212440c640e785720344067837913a208b4239840d0a4e1dac012867900da014c21e8055044608840b9816d0ff216c431a406f93b2143403740e3881e2772070c43b02ad037e4ef828b08de274422389dc81bb358418784b081b714e429e40d9854e036a069cd6d018101be4ec87ef00dd033632a80aa81872d9c5be808b10b902f639081f480cf035c16240279ab2342425f8d11050602b405b8bef049a1b042b0856d084e382c4ef89d907b61a941f680b50086187468e8733081e019c5be8d7508fa009c6b040b59b02360c42f800305ee12e2057c5390043376c01089da8157170c26684ee8087010c05540ad816e02c2055cd110c3a349439984ab0fd6019a047c1bd009102361a380c50851012606081010092218c30e40678aee1b3419f806681172d9c43c89ca81071c8c3c140679bbe019a030cddf01be018405782cb0d5602b2040cded020101fe3ad8911107d011e5ca8b9300e20484091861d0e66011a03ec61d0e660bf429b82f31aea1b346f080df1bda018411c401d8d9a007203cc6cd003a1f9c6ec8059007500766ef80df00c2001c00e4075878a003c6b0804880e320040d3867a80cf037c031c0e1011501866f6858680b30f6c4ee404f9bb6276c4ee8ded07b6013a010c5770d9a0cfc010404f9ab200e2024cd6d018235d406d8100808f27746f683c3011d011627486c0802315dc255833f0b0635840578691002100e668e8d6d007100fe4eb81b9019100e6688819f1a4a02ec01bcd6107be12aa008c2b10e66004201ac0af010100ce4be847e805700fc126402789a6039200ac4cd002900361ef874a800f37b44ee8e031c0a37ec6fe866f1be20f341bf4001800e00340008552801b277c00689db13ba0d6c2068001000e199c4ea8027001a276c4ef86c4804f1f4c22d841110761db4003896902b6273411d89df001a276c030870d000222ac3c3802700a201143e8837b0fb6087c01985fb06f9009e4e6823b06d5004e4be848e800f00344ed89dd000e0d6c4ef400793ba00ac20a80010cce1ffc4d0870d13b200344ed89df000e12544ea845b08221b5403a883b05360e041f24007804e1c3433380011342277c4ee802b082a00344ed83db1bda301445785630ffe35644ec8ddb0502138468483ed07e20fd45f783330c321e3c1388c7f059211ec18a846d13aa3154005823102b609842078075079e35b439e801316fa10bc12586fd0ffa1fd42b68427006a0e0c41d88570072116c2278265053214ec28e8523084a012469887b503ea11142a08c3d00f22da4061861d000e344407287eb00fd00d64ed804706f6077402c83988057277400689db00560d6c4ef402b93ba27543338001134200344ed89df009e00ac00689db13be009c4ea804f07ea2fbc13880010ac626841f986a116d2093426280b1180a105c4ee840d0e1a199c36a815b0e7a27646b683df0b6634241f883ed05ca149c4578d1d07b637b46ac8ddb027e11dc0cd8c3d0d82311c2b08571084e382c2188291052600dc32e8c55111e2df415283c5089e1164060842501de02cc30e8066805700ac09583810b8220ea015c00d13b600043c387ff1342009c38686670daa056c206873d05ca22bc4ec83330ac6164c015808d006a1f640ea82770eda1da41c1837b08220b8c041852305c20be440a404f93ba103427040358ffe0924438839704ad009e4ef8027082627544ee89cd009e1b62014c5f50eed009e333800113421c344ea86d5139a02d40138029060e2082014c02713aa277c00689db13b200d403186670002268438686d5115627343ff80b5110e27744e6847706220c1c33f83ed005203341bd4029939a277411f815b081a20ec01c844f078d009e4ea89df001a276c4ec80350cce00044d0870d0daa22ac4e687ff016a0d7c199888713ba056c4ec8063139a11dc11f802907760ed41dc83b70226009c23b840d139a011421181a1061206c4038402783ba009c339853e8053)))) (q (q (ReplayFast.packedGroup 6 0x273435980c280330f1400c401b912e1fbc4b2875b06ae005c2a8849c802f018c4a6400593be272c024835f13ba274400280350a32276a005c0d302022fbc5b389cb0c3a36046c1807110da00c2002c9dd006a274c62a8c0516ce2fbc20b89cb00362dfc03d8c5d13aa001423b8c7f1116206c233846d010a0a0c4e8802b008a223c0058ddb13b6365c1ed835b081a382c1ef8d1d1a122d9c14189d1180a00ac26280b1008a15842b887b5102e344400781bd1ada030419f89d5047631540248041139637b405d8037008e358c247826308b6075c00b87b8800b27744e58041009200d44e9808513aa008470589d1081a002c0ad823f13b60d6c1ed83df1a3a34245b38283180a00ac26280b1008a15842b88bef082e006c5bf807b111e1ed440b8c5518ba08ec3878ddb1b2e37b402a888b18fe0094440869f0dea0a9435284050662113c1f8872d000900864e8800b1ada10344ea823f006a276c1ad83db010a0f7c68e8d0916ce0a0c602802b098a02c402285610ae22fbc20b89d31396006c5bf807b111e1ed440b8c55098601240208ddb1b2e174c4ec8d5911020f143638039133a382c21886a5080a1e2c1f880b50ab2187439980211aea35840078059048e02ca01cc9d113aa08fc1ad83db16ce0a0c602802b098a02c402285610ae22fbc20b89cb16fe01ec44787b5102e315401c8e0b0d4a1014051809d014a0fc405a8199000a010a02acd091a2234743da80788073382c4e889d5047e0d6c1ed8b670506301401584c5016201142b085710f6a205c5bf8c5517de1a9420283f1016a010c02c80bd0165006e4e980490016021433389cb0e1e152c20088b50b66006c40d8477111a164c1d985af0b4616b440187690f0a106c0ea889b11260e5c425401b93ba021401a89d30092274445a89cb080207e400589d50476130c4ed815b081a1b9444082e500aa09d434c837d0bf620a2005c00b13a200d44ed851913b9002e4ee89d513a230140458c55139627343598b6716fa007c24d8c5d010a0f7c68e8d09001601142b08571006a274c44a87b5102e150c6ac80490082276c6ed81f90072206c043878b098622d4387808d006a276c1ed80410092272c6ed89d3010a27340fc8c05011627445b38b7d0d66007c44a8c55093631741ef8d1d1a12002c02285610ae21ed440b85431ab200e47058997133a206c1e284c317de22d420089d50a961c3c6cb86f70dc216d44408c7f0142222c1ee800f0ce20ff41d384190bf635840eb851501b2098c00d8733015d02363a982e50119021e01a89db13ba10342194039878a034c6cb803914922754333870f0a96274422f8e0b13ba37b420683db02b6149c0808d6d0e7a015404740399b2e34244e889d51c1627746f6840d07b610cc01c8477010d02364e88881011a149a047c67b0c3902360bc833106f9021e63f888a810b2754042840f13b9021602489d3139a02144e5854b0ba502164ee89d1006a276c28c8d6d13962fbc4ea89d10012056c01a89db13b20d6c1ed8d591a1230140058b7d16ce2734359801f008a15844e98435112a15b421380410092104c62a828b0cce1c3c6ed8d971bda102c70585dd18fe076468884bf0e92021440d846703f600dc39e8465085e30f4013408581a6382c62a83e1011e04041f883ed01ca18740018c1703ad019e4b389cb0e1e225c3f7850d0e7617a4033400784c6358429c80db000d01e66b68517011d0036007800d1a1234446b6808f003237ec6fe866f1ab224043ad87ef05be06bc0f740479ada011a02ccb7f18aa2d9c20b8c3d0f8e27544e584b50a3500ee3a185ea800f0364069873305fa00ec03c805910363764003403593ba00d404389cb009201fc4ec808513a902263688824810b2744206823b0096149c0bd81710b620c0c270836f0e86031426f80850ad1021e4e5804900d5020e145840d0cd60232036c71512ce18041d68401012a0afc3c0878e806b272c4e680490a0216cc01a89d513a601f44324035939601ac024401981a60cfc6b68d091a22003c6b080d91aea01b401a87330032206c047856500f101f64e887150c5617dc3a984f70356149a036c0d90e6635b46ba80d3067e00d440d808f010601e2035c9d30ad213fc07c4063954a254a02ac4c3019900d66ba800781a6036419f87330f8a161c003803480a711dc36585be80771f9c01d881b00c5012603589d713a2277c23b83a300a6275433a86af01a201244ee405393a214644ee40379ab2344425f8d25006e02a2027cded1bb6013c26880908093274411689df0bba1a943b5840d0a4e00941f8805300da0154111822080631ed42a080d300920404255861d1a4a1c8c0188d1080d7275c035847713bd01be6ec8ded012235b43c1807d045e0a8a035c9dd13aa01ac03789d713a208b4064820901a2274430c822d13be1dac206852709c200940658089010e014c19a83d500a9032e206817302da0fac243863480df275c037847713bd00462a08010814f275c365867480df27544ef89d713a219d436589dc808301044ef86c4808327444e989cb13b601bc3878041014e27743338967074a250c340404193a6029c03789df008211d41b089cb0e1e032c049859113aa114c4ee40cb8082277c053806f13a60d8423a89cb0aa21bcc4ee80cb057210fc33c89d4819700a428c89d08127) (ReplayFast.packedGroup 6 0x382c6f689d30e1e0f7c68e8005037e34240038bef0986105c00581ff103611b42338a4918fe1b441e78571005200543c2806b13b6376c1ed8003012e18ac13a85f50232245c48587930f2e19145bf807b06361fd401387b51116205c688800f037a02a46b08d590a1a049424780131072260c0c7400393ba0f6c0048785000a06fc4e989cb0da200a41ef8d1d16ce0a0c4e88c05005613140588d0918fe0f3c2b889d5003a1c3c00f8417081a0d7c6cb8ded0d92076c02283e50ba610043fa852707da35645bf87b50006109c03d80110032026c692401593a2002c4ef8a4913ba1034419800907be34745b3828313a2301401584c50162342400e8005001607fc63f83cf0ae2272c00389d3037e206c36889df17de105c26189dd081a27540ad835f1b2e382c6f682750ab200541d089cd16fe01ec18d87f50f6a205c01886c70986180400b86e50c82260c019403193b6376c1ed80191116344400781bd015235846ac889704d60594275402593b2126404987ef13b615440ac85190e9e0092014c35b0b4a191c4ed4027980a2d9c5f78417139601ec00ccc5d18a9002e4e5800713ba277c4e8840d003a01ac4ed800b0f1610ca005c00b13a2272c00e89dd000e01ac44089da8017272c00289d3003a130c38781bf0016356444b8153087209a2005c9df13aa277400389cb003a274c13a8015139a012c5bf800907be34746848b6705062744602802b098a02c4002806b13b61b042b0857107b6376c1af8d971c1637b421380190522197463f87f5078a35b4005401993a2272c00e89dd13be001c03589db06b617aa00ac9cb0986274c00e870f001207e42a584010b6603ac0ed8769002a0f72003cb6705062744602802b098a02c44ee89df081a272c00e800906be365c7058ded13aa274c38783df1a3a00140df8d090a3218844ed8dd912ce009c0ff881b18fe0b0400f83cf06e6149c2b884e10a0a105c3e7831b0fea1ed440b80070f12006c30d8d590031001e00483df1a3a2d9c14189d1180a00ac26280b11a120074002802703fe31fc1e785710c42277c4e589dd081a274c28c89db12ce06fc40d82c106e613844ea870f003e149c28284170f9e0c6c3fa87b5102e056c39e81a908da119c07781ab04fe014428088c90d9229242ab83a906be365c7058ded000e007400489d3139607e445a849706fa299c0554007939a2dfc25986051a22003c0de8c3d00ce0c3c6ac8006804f274c4e889cb003a277428c89df081a2754013878b07c618241a08030804f272c00e89dd13a627540028027005100c64e8840d02b605ec38c85270dca2032014c9d10a32276c4b3850113be10340ad870f0986244401483730e3200c43728065035606d2018c4c30a022734167840100fa1b8406a402993a214644ed89df081a056c0df85bf07ce0a4c148817b0cba149c3728065046227342da857c804f274c4e889cb003a277428c89db12ce277c20689d50e1e00140df82c1003e0dcc29383e702f500962da8028804303dc4ed401d93ae001400e81c5038e28dc4e8869313b900764eb801d08ee277a00ec00513ae27540dd81b9139600744e889df00fe276c2c68433081a277200ec9dd13be00744eb800513a227540dc81bb0096163401d401d93be274c4e589cd0d662df46ac8c8113ae00240028b6713aa06e40dd8c3d0b1a007400289d513ae06e40dd858d146627444ee89d700b6014c10381730a4d00765f782cd00ae222c0078d61004a00246ac89d316ce0a0c61e80b717de093436089cb139a1acc5be803d059a223c1e280d907be347468480ad079e15c421380d30e36130c00281bf12ce12bc48889d1180a127c2838e0b08320d440108d97003a10cc20689dc804b27744ed835b0bd6274200ec73305fa35646ec801d00c21df407480da80431e1c3f640098012274c2a189d501c62732004c00913bd007e11d807308bd00766ec89db0d4e0202004c00908de002422a89dc80132774012846708da206c6028b6700422fbc20b89cb13aa007c63f8d090506274401584c501620f3c20989d313ae1c3c00e8d970012376c4ed8d59000a06fc1ed840f02b627345be86b303f6225462a8e0b1bda102c39e856d1ada07642178427006e30f42328026804b2744004878f13b5008600489dd13b614644e8401f8012276c2ee89d0803b272c1af89d70012276c2ee89d08013272c004835f13ba275c00289d10c321cdc01889d4801327445b38283187a02b405b8d9713a6259c1458d59000a06fc68489cb082600d43878e0b0012206c0ff82c1180a31fc1b988c9118e118c01583cf13ba1b243608c470b8a1fd44ea8c55046215b4012840f0236317401083a90a4e109c31087a3139a2df46b685310c16141435985751a2212fc06e806e8013277420989cb13a600d414580050f1e10c46ec89d907c6382c61e8d9706de020c0048413051610c41b7896706e601741f181fd03ee1a1c1d689d502b606ec32e804d02ee1cc2004cc7f13aa315401280090c420d541fc8d6d1ab234245b38283015a02dc4e589cd0d662df400f86c10ac21fd42b68427188e31744ec8005180a02d401085311a2212fc069833f0c3a1ccc00e8d751ac20394269830f18d214140e48526806b277414589d708ee0cdc00289d5006328cc2e6865c804b01b44e6840f13b9008660289d11396)) (q (ReplayFast.packedGroup 5 0x1bc44b3800d0b420c2c4c1897d0d0e265c37482870512178430485c70469004e4ee800900261034200866713b602241d689db0c02259c4ef89cb139a152c387866700061b843f083e30c1216a438c81870a9a0474249401393be1034327401193be003e1ad82c2801b002400187ff13421dbc39489d0801327444ea8009103627744e9800313ae00144ed89670c02277c20682510e5208b44e5871b050a047c05386090b5206fc38c854d097a0fec32a852680171c6c41284ff095d00264e989dd000600244e84007900e001a004c9df050a275c23b802f0bd621bc4ed8967058206fc05389d4800f1ffc358400593be10341ad82508007001c001846f13bd000e4ef800907be347400e8005000e07fc63f8d0916ce0a0c4e88c050056131405883cf0ae2272c0df89d30e1e206c4ee835f1b2e000c524800b0e3a382c2a28bef0ce2105c03587cf06361fd43da8817001a30145b3800b003a001c52489d113ba15145f78417000619c4141802b000a07fc63f861a801b344400781bd001a17ec261829d01721062006c637009d002e4ee89d1081a272c004801d000e206c52483df1a3a00140ff8c7f1a122d9c1418c050056131405883cf0ae206fc4ea89d30e1e007c0ad835f1b2e37b4001809f13b6376433789671c160b04293873d06e6193433d83e51832141420b87cf06361fd43da88170c36344469280111ab21d0400d4007800a275400389d113ba07040e18098800f277c4e5801d0006274c3878005037e001c4e5801d0006274c3878005037e17ec005857f1ab1002e4e58009003a27744e8840d06b6000c375843105220f7c68e8d0916ce0a0c602802b098a02c43388bef082e1f3c18d85610ae200144ea806b1bb61c747058ded06be365c213800b0096197463f8c3d0fea01dc03a400793b6001c2ff89670f120082003c9cb13b6001c6ac807e800f001c4e589d3003a1c3c4e889db000a27544ee8967000617fc20681bf0db20144010805e800f27444e5800513a6002400e89d513b601ac3108967000637647058b670506301401584c5016237b41af8d97018e0f7c68e8d09139a2df404580070d661f3c1498291063619742b08c3d18fe15c422e8895058e109c3da800c801700241ef8d1d1a122d9c14189d1180a00ac26280b1082e1f3c18d85610ae2109c38e89cb003a0d7c6cb89d3139a2df43598899026601d2003c9d1139600144e9801d13ba276c3878967000610340df83410c121a02001c9d1000a275400189df0b7227741b6846f081a10c2001c9cb003a27744e9870f13a200945b3828313a2301401584c5016227744ef89d513960074004835f1b2e) (q (ReplayFast.packedGroup 3 0x1034001800506da09444ef846f000b274c4ee800313a200144ed89df07e61a92002c0051036272c004870f0cce259c4ef82c1118e232436480070cce18b4005400788ee1482002c9dd000600444ed80090cce272c00289d90e6900160018007000a27744ef8285065e0c9c15d82b713a21034335800d0a26008c369400d805a277a003c9df0012199c4ee800310a20a144ef89d1081a10c2002c9cb00121c3c33389dd000600144ec850d13be12b400789da800b277400189df001e000c4ef89cd13a20a144e5801313a227744ef840d13aa272c00489cd0a96199c0018069000a08b43b5800713b60144394827d0a4e) (ReplayFast.packedGroup 2 0x13a6000c00289d700022742002c9d113be00044ee840d08ee02fc0c8800712ce275410987bd040a00fc0dd871f05fe163421984310c120dcc0d986dd000a1532003c9db13be27740008477081a10cc148829305b62752002c13b0d3d000e4e889df13ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804400080a000004060000000000000000000084000000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804400080a000004060000000000000000000084000000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804400080a000004060000000000000000000084000000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 86, 91, 173, 174, 182, 205, 207, 215, 230, 234, 243] 0x804400080a000004060000000000000000000084000000010040000000000 hsat ?_ (by rfl)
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
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
