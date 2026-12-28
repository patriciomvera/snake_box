import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14e86c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1121cb)) (.fork (leaf 0xfa1b43282d) (leaf 0x123896))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1d434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba35462895)) (.fork (leaf 0xf21d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1de2c45782f) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x181efc2a8)) (leaf 0x1722d454839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x10d1e3)) (.fork (leaf 0x16224447889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233464851)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xe21a433829) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12620c09803)) (.fork (leaf 0x1622b448831) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1518f2)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xba1542681d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2b44680d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ba3446684d)) (.fork (leaf 0xde19c2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1111a7) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a631461883)) (.fork (leaf 0xee1a433863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x104177) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x5702e)) (.fork (leaf 0x1822c4578ad) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2b5)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac31823) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2644a893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17a2b45588d) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x121812))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c48821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63746d89b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc598a3) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xba16c2a81d) (leaf 0xda19426845))) (.fork (.fork (leaf 0x103133) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19623c45883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3384f) (leaf 0x124898))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ca1d432845) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1722844c889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc39867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1887092ac)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619431843) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1cc29833) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762bc558a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1101c7)) (.fork (leaf 0x1d21e434865) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646a899)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2d459833) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17aeee2a4)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xbe16c2781f) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d6394718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c437851) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x10413f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4d88f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e42c839) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xea15422815) (leaf 0x79072)) (.fork (leaf 0x1622bc48831) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0x1ca19431845) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1b43584d) (leaf 0x122894))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c62cc51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x15a29416825)) (.fork (leaf 0x1722d459895) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16ced229c)) (leaf 0x1ea2d452895)) (.fork (leaf 0xc21742d84d) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a23346584d)) (.fork (leaf 0x1da1b42682d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2b452825) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x17e2dc5789f)) (.fork (leaf 0xea1b432845) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b22644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x108175) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1857032aa)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xce19431823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ca38c52865)) (.fork (leaf 0x1a224446889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e234466851)) (.fork (leaf 0xea1cc29833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1d62b4558a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21a433849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1776e75cc)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742681d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023846c8d1)) (.fork (leaf 0x10f18d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3746684d)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622a453889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde19c23827) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e43b869) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x6704e)) (.fork (leaf 0x1622bc54831) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2bd)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1b432863) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43582d) (leaf 0xce595242))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023c4748d1)) (.fork (leaf 0x10e1a1) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x2022043c841) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x172ede2a0)) (leaf 0x1722dc53897)) (.fork (leaf 0xfa1742d81d) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a23346288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2bc53827) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023045c8b1)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d638c5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c63897)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x18bf102ae)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe619c31843) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13625c49883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62bc5588b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a232463889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1101ef)) (.fork (leaf 0x1c22844f899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be3746d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xde13c1780f)) (.fork (leaf 0x1762d459833) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 62 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e6f52a6)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842f85d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c434851) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d22e454889) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21a433865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b454831) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5b8af)) (.fork (leaf 0xda1a432825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235462855)) (.fork (leaf 0xfa1d439865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214427849) (leaf 0x10d1fb)) (.fork (leaf 0x1de2fc588af) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b43284d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16bed029c)) (leaf 0x17a2d452895)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19226444809) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba344668cb)) (.fork (leaf 0x1da1b43284d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1a432845) (leaf 0xb5563234))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1422644b889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ea1d432855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1558fa)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619c32863) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea394718c5)) (.fork (leaf 0x14224446889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234466851)) (.fork (leaf 0xea1cc31833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e2b45582b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1111c5)) (.fork (leaf 0xf21a433829) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3583b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x18620c21803)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x176ee65ca)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1742a81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023846e8d1)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3346284d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1171a7) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c631c61883)) (.fork (leaf 0xde1a433827) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x10a177) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x5b036)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2b9)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xea1b432863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23a472869)) (.fork (leaf 0x16a25449815) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b234464889)) (.fork (leaf 0xe21b435865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844f821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2022043e879) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 56 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x150870)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xba16c2681d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1962ac45883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x2023045e8b9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b22e44c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x15787e)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe61ac33863) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13625449883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61dc39833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762bc5588b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1181c7)) (.fork (leaf 0x1d61b43584b) (leaf 0x120890))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1021f43a86d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762d459893) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1538f6)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e23c4580f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c436869) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722c454889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11e88c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4568a9) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xea1b434865) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21d439865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d63346588b)) (.fork (leaf 0xda1ac2682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xde19c17827)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14f8ee)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xba16c2a84d) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba3546685d)) (.fork (leaf 0x19623445883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19a32c6284d)) (.fork (leaf 0x10716d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda19422825) (leaf 0x11b806))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1722644a889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023fc778df)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15687c)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xd619431843) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a228448889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61d439833) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x112a23)) (.fork (leaf 0x1d62ec568ab) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xe21a432829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x19222424809)) (.fork (leaf 0x16e2d459893) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1528f4)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc217c2781f) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13e2444788b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3344684d)) (.fork (leaf 0x108a0f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x10d19b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43b839) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x6b056)) (.fork (leaf 0x1822c457831) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x63e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1d432863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1101e9)) (.fork (leaf 0x114195) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x129822))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c4688b1)) (.fork (leaf 0x15629c51883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f636c6989b)) (.fork (leaf 0x20220438841) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(finish h)⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x173ee02a0)) (leaf 0x1ee2e45b837)) (.fork (leaf 0xc21742a81d) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x116a2b)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12581a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215429815) (leaf 0x4e01c)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18ff1862e)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1c61cc33863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec35863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca13424845) (leaf 0x114a27)) (.fork (leaf 0x1822844f891) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021fc3783f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2cc51833) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1548f8)) (leaf 0x1822e45a899)) (.fork (leaf 0x1021842c821) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e63ac71863)) (.fork (leaf 0x12223c46889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca33462845)) (.fork (leaf 0xd219c32829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e26c4781f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c456831) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5789f)) (.fork (leaf 0xea1a432845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3646a855)) (.fork (leaf 0xea1cc32855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x110a1f)) (.fork (leaf 0x1de2c45788f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d636c6584b)) (.fork (leaf 0xe21b42682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14e8ec)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15226444809) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a2334658c5)) (.fork (leaf 0xda1942682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219422825) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13225c4a889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1d432855) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15587a)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619c32863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d2394718c5)) (.fork (leaf 0x1a224447889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c234466891)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12781e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1d62bc568ab) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x10f1c5)) (.fork (leaf 0x1d21c434867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c456831) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x176ee62a2)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ba1742a84d) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023846e8d9)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1161a7) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19631c61883)) (.fork (leaf 0xee1bc34867) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4d81b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x106a0b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x5a034)) (.fork (leaf 0x1622bc56891) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2b7)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219431845) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17a2c45688d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121892))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63746d85b)) (.fork (leaf 0x2022043f879) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762dc59893) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1706d929e)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xfa1742d84d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x10a133) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19626c45883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3346584d)) (.fork (leaf 0xe21bc3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x118a2f)) (.fork (leaf 0x1ca19422825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1b22844c889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc7c881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x188f0a2ac)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe619431823) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61dc39853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1151c7)) (.fork (leaf 0x1d61b435863) (leaf 0x120810))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b23544c859)) (.fork (leaf 0x104a07) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xda1341680d)) (.fork (leaf 0x1762d4598a3) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x153876)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1be17c2d84f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d639471863)) (.fork (leaf 0x15e27c4788b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c437831) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d22a452889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11e80c))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2844f89b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c457831) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x10e1bd)) (.fork (leaf 0x1ca19431825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63bc768eb)) (.fork (leaf 0x16e27c4c897) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63d479873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f636c6585b)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2d459895) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14f86e)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xc21742d81d) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13623445883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19a32c6288d)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d452825) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ca1d436865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1422644a889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc39867) (leaf 0x12b826))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15e29c4782f) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x185703604)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe61ac32863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea39462865)) (.fork (leaf 0x16228448889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1a233448851)) (.fork (leaf 0x1e61d439853) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1101f7)) (.fork (leaf 0x1762b45588b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d21a433829) (leaf 0xc758723e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x15222414809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 54 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x152874)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc217c2d84f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11718d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3344684d)) (.fork (leaf 0x10716f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e43b859) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x6a054)) (.fork (leaf 0x1822c457891) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2bf)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xea19431825) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f63cc758db)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b435865) (leaf 0xced96242))) (.fork (.fork (leaf 0x107145) (leaf 0x2023c4748b1)) (.fork (leaf 0x14e29451883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b634c6585b)) (.fork (leaf 0x20220438861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf616c1d81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1736df2a0)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ba1742d81d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19a2444688b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a23346284d)) (.fork (leaf 0xde1ac2782f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1dc33837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb215429845) (leaf 0x87)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18c7112ae)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c31823) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a626c49883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b635469893)) (.fork (leaf 0x1e61ec39853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d62bc5582b) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b232463889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1121ef)) (.fork (leaf 0x14227c4c821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xba1540e815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 55 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x154878)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1021842f821) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac718a3)) (.fork (leaf 0x11018f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c434831) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1aa33462845)) (.fork (leaf 0xd219c32849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c456891) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1b434865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1d439855) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10ea1b)) (.fork (leaf 0x17e2c45782f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b43282d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2e45a895) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16c6d129c)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xc21742d855) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1922a444809) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a23346588d)) (.fork (leaf 0xfa1b42682d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1a432825) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1722644b889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x184f022aa)) (leaf 0x1f22e45a839)) (.fork (leaf 0xce19431843) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16224446889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e234466891)) (.fork (leaf 0x1e61d439863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1181c5)) (.fork (leaf 0x1d21e434867) (leaf 0xc658523e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4781f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12222408809)) (.fork (leaf 0x1131b1) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 23 1 3 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1776e72a2)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846e8a1)) (.fork (leaf 0x10e18d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x19a3144684d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15229c52889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a632c61883)) (.fork (leaf 0xee1a433847) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e43b875) (leaf 0x12d82a))) (.fork (.fork (leaf 0xea15429815) (leaf 0x6604c)) (.fork (leaf 0x1622bc56831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2bb)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xda19431845) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43584d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c4768d1)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6585b)) (.fork (leaf 0x2022043c861) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1508f0)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ba1742d84d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da344668c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x2023045e8a1)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d638c6586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x85)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1578fe)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625449883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61cc31833) (leaf 0x128820))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62ec578ab) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19231c62889)) (.fork (leaf 0x1d61b43582b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1822844f899) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x10e1d9)) (.fork (leaf 0x1021f43685d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x105159) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17def42a6)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x10aa13) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e6394718a3)) (.fork (leaf 0x15e27c4780f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c436851) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22c454889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21a433865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5d89f)) (.fork (leaf 0xda1a432845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1622bc5382f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d63346584b)) (.fork (leaf 0x1da1b43584d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f636c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2cc52895) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16f6d729e)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xfa1742d855) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15623c45883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x10e1a5) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca1b432825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1b22644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc33837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc778bf)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1568fc)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xd619431823) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62b45588b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x10d1c7)) (.fork (leaf 0x1d21c434865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235464859)) (.fork (leaf 0x1f61ec3583b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a6ed2a4)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfe17c2d84f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d6394718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x10c16f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca334628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14227c4d897) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x72064)) (.fork (leaf 0x1e22c457891) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2d45683d)) (.fork (leaf 0xca18c22825) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1111e9)) (.fork (leaf 0x13e2644b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x122814))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c629c51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f636c6985b)) (.fork (leaf 0x20220430841) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xda19416825)) (.fork (leaf 0x1722d4598a5) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 57 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x151872)) (leaf 0x16e29c4b837)) (.fork (leaf 0xfa1742a84d) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2b44888d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19631461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x5602c)) (.fork (leaf 0x1622bc568a9) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2b3)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac31843) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e23a472869)) (.fork (leaf 0x16a2644a893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e635469893)) (.fork (leaf 0xe618c29833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62ec5588b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c4778ed)) (.fork (leaf 0x1c22844f891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021fc2f83f) (leaf 0x130830))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62d459893) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1816fb2a8)) (leaf 0x1822e45a839)) (.fork (leaf 0x10218428821) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x14224447889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e2344668c9)) (.fork (leaf 0xee1d439833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ca35462845)) (.fork (leaf 0x1d21a433865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c456891) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xea1a432825) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b23544a855)) (.fork (leaf 0x1ea1d439865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622bc4782f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xfa1b43284d) (leaf 0x123816))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1622b41882d)) (.fork (leaf 0x1722d452895) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2043348baa87ef2ebc24b849f013612ec107431f9742051428b81ca86330c7c18c41bf934606fc4d443f3974a2d0441143ef843a1f6c37d86f287d7051425543e58fb608ee5928b0c82732e9409c823a87c71ed43dd83b087c3087437d87490de50f7e13c8c0704e5073e0e78ba087bb2d6c58f8ad117090f6e435886d17790f665928b2907750f5e5078a1517790ec64d883b087ab28044fd8bbc878f10541fd83b3872a0e5c0fd41c18382262c1d8c9b504210c6618c81fa875f19a45ce80eb074b0414083820e8727253c4a9820c86f72e9411d8bf7046d0aee15d841517390de60488ba516822eb20e0cbab130e07044c5435f871a0e240fd435b973a10841abc07d01c50d3618d82c086970e4c1c881fa86930dbc1ba820e8663417483642b5856a3a62185c2b51d2d0c2615a8e94860f0ad47494305856a3a4211ac2351b490c0e11a8da2860308d46d042ff846a367a17ec2351b3905260a48d9685f705246ca42f98292364a17ac1491b210bbe0a48d8e84bb09746bc42ed84ba35da175c25d1ae90ba612e8d7285cf09746b842e585623462171c2b11a2d0b661588d1485a30ac468942cf851233da14cc29919cd0b3614c8ce4854f0a9c66c42b3854e335a133ccc90566099c65d42c9856632da163cb9b11990b165cd871c857719a415d42c385ca2eba160c40d07f50af63508b7110c10aee5ce803b01c50ae63cf87010ed90ade36e86df17790ad674680011d1d0ab66bd87091af90a5e4188833106a20dc1088943128e2ef20e5c1cb17410a4e51c8a3b041909a65cf876f0eda24b419d803b1739067e0cf876e80af0cf402b834484c71a045d6425d9ada08746b741499b1636340a3c1470e3205245d24147828e2e82126cd7b17e235f20b9cda71b5205cc0bf8b9f0e8a2e8211acd990446366a077c0ef1a85002e0058d531a86093400582af0562354c11a8d091a3234ac0058d551a6634f2126cd1d17d2347a11acd4319fe2f7c680400b856a09741588d1b055e34341568cfd053233b414b824d04c609a41498235001641ac8348c7c8017002c6454235846a3262149c293194509a61348cb084c7098c660424d849a334214bc29719bd097615882af05120a641538d2f1a62347c68c8d091a16340467c8ce719b20adc133825d197232ec65a8ca902ae329a15bccc90d6a331215acd331a810ace1598ca50426329a159c25d19510ac6687821f1a210abe14482ad19f50a2615782b10512099c12e8ccb199a331465c8cbb196a32a40aa8ca685630a9c66d42af853233a2156c2ad054e0a5c66e42ad853233aa153ccd30006335214ccce1042a338a14bc24d0512333a126c263049a32fa131c26904c632ba134c29304d23282149c293052e41a48338c7a852f002c6444293846a325a144c24d04ce32f2126c263049a32b2131c26904c6327a134c2690512419c8328c788513002c6434269846a3252133c24d04ba32aa126c263049a3272131c26304ce41948318c7684cf002c6424263846a324a12ec24d19360974131906120be31ca131c00b1901097611a8c8e849b093412e906320c231d212ec00b19050936648823597323232005cb9518fd00260048c33001508b60048c31001508ae0048c2f001508a60048c2d0015089e0048c250015001e0048c0d001500160028bcd000d088e0028bcb000d087e0028bc9000d000e0028bc7000d00060008bc5000508760008bc3000508560008bc10005084e0008bbf000508465cd8b971771083e5cc8b95176d08365cb8b9b176907ee5ca8b99176507d6572800a83df2b7c00541e79446002a0e4ca1f0015071647480068383238400341bf91b6001a0ddc8a5000506e6397800683471cac00341a18e52001a0cec6ed0005066e375800283331a4c00341978d12001a0cac64d000d064e32580068323191400341878c86001a0c0c641000d05d631f800682db18f4003415d8c26000a0adc61100050566306800282af182c00141558c12000a0a9c0070c0e00120a8c0070c0a00120a7c0070c0600120a6c0070c0200120a5c0070bfe0012093c0070bfa0012092c0030bf60002091c0030bee0002090c0030bea000208fc0030be6000208dc0030be20002080c0090bde002a07fc0090bda002a07ec0090bce002a07dc0090bca002a07bc0090bc6002a07ac5b1001103c62d6800881bf16a400440dd887a002206dc30b00090366184800481af0c1c00240d5860a0012062c301000902b617e800481570be400240a985920002053c2c700010296162800081470af400440a182ba001204fc15b000902760ac80048137055c002409982aa0012049c1530009023e0a880048117053c002408982960012043c1270001021609280008107048c000407581560012039c0a9000901c6053800480df0294002406d81460012035c0a1000901a604f800480cf0274002406581360012031c09900090186038800080bf01bc000405d80da000202dc06500090166031800480af0184002405580be0012029c05d0009014602d800480970164002403980ae0012012c0550009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xfac5d242b985722e7a305c27117fa09d20afc223097a04ec0ec813102bd066e0cd8b9e837f06fc5d6443388662eba304c7951741181e3cd8ba08c0b20ac5d24603904e2e92300c829174917fe4128ba48bfb001c44d45fb8ede2e7a1ddc3bb175517e600088a8845308a4577422b84562d5a2ecc22d0bb1039e0738b9c8bef26345d545f5934a2eb22f9c9ad175917c64c48baa812b098c5cc80948bdf000416545ed93162eaa2f5c0030ca1125e24b8bae8883087409443b987722eaa1dec3bd17550f0e1e18baa844f089c22043c187822eaa2f4c21500ed03860708b9c81d703ac5ce40e381c62e72072c0e5173903a60748b9c8bcf084c01341d183a22e82186c0050619127e24f8bae892b12545d7449b89362eba24cc499175d127624e8bae8bcb088c0af453d845214f20e6c1cd174106be0d78b9e835306a45cf41a5834a2e7a0d5c1ab173d06b60d68b9e858b051c16245e3843a1bca11bc237174908ce1198ba4857f001c15f423984722e921b1c363175117863b58b9e8bbf1d945cf45dd8eda2e7a2edc767173d175e1168b8486d70dac5d4436186c22ea22eac9a91759174e4d18bac8b9b00245c845c9901a2e8a2d4c2150cb90bae00485e085b32e7c3a18abd0ed50a9e5cf87a5158a1daa05bc2eb016e35846b18d591aae34cc5ce810d1a86351c69b82a7018734740618d1e816f0b646a185a9173a34cc69b82a71a3a02dc68f45bf9ea613247aa41a7834e2e7a063c0cb018e07ea2dac41b13fe0ff22d9cb9f0a1606e43e083b08b63377c3d38de08b5f016c10745ad954e318454f45498a92331a16cc2d91a95117e22f90308b57117c81745a985b2353229ac53519e514be2978d028b4f0c445d445a3a016148c80645a18a3a14445dd45999e020ddc78145979c6a20e471b45899ea626dc7aa4587942e2eb2062c33d018a0cfa2bfc35f082210022bdcba1110a18c43cd4577800a083a2b8ce73054239c22b7ce431c8a38d471b8e29181238822b6c823174915ae5438a8b161915a60a284b286830d145e883408acf0b841dd4563974a08e411884b300ce13ca0e9c1d31741157e58f8b1b17791576331866517562e7420880e28aaf2ebc5928b2917560b8424b455197520c4421880408a9b26cc4d78bbc8a972ebc16e84bb09350e1e5ce80eb17a2039a1b3cba50cfe0fca171c51b02ce138a167c7490e9e0832150c2a1111e2e92158c28104e10abe105820903f50a2633f86c884bb0f344db8baa849b0d9c5d442358eba1d7c10641498426185a077c7590ea60832069cf01070e3c0a005c24d0a9608d40a482991b12097417182cf00160a2415782b11ad2355c6b58d1d1a6603bc68e8d5719de034c5ce40ef99ee342c0778d1f1ab21abc68040ef9a32341c68b8d2d1a7a03bc6a742cf859e349c6998d3a85c734cc1718d3d1aa2002c6b5454b82e636ca126cdc71b8a152c6da824d1b6d152e14c8d8505f60c0c176c1731b610a66176854b05b2354414c82e31a7d152e6b382d91a96350c6b28d5917da355a16cc2991a6634ea153c2671a450a6613382cf1a51099e16c854b0a9a0a64153854904cd153629a8cf48a9714bc6824549975215246628637198515265d08cc5009e330a2a2ce7f000e3a022a0cebb000a3af229fcba91d920ca4765453b9f1a11cc7c74539975e4004282900288bf2ebc22f4537a09a08b482742e5a0aa002482b42e3859e34b4172852f055e3422167c2e30a6e14d416745378a5e341a29accef174633c40408b9c8a672ea475782f71d5908c61188ba48a6304ec0ec81d28a5f33fc1318d008a5b2d6455d8aa08a57204c5d144c3828e098c40f823083333f842618fe2832f065c0cc86ca83432e8426c81a10f2914a671a8e37108e2e8a293caa1189e2aa2020cba90692083c02083688a332e7c0b884f50351142e3b48b9e81b3033421883fc80af0d1402b8baf093e125c06c850a8a1b0e9401980e48a17026c1074507806603b227ec143046113de24c84f3897612f410744f1817202f40fd44e99282252c10840a18116028425844e786920cfa270c9871755137655e8ac1175e0b8419e44db826210ca26cc793174113465d784bd0262126a267c2a307bf058c1ef424b9c6a092c71b44cd91da083222fd02b205a117c5938baa89971e6461b87968993271c4e08210898b23bc51c8aa0898319ec14944a597e607421b2c3651751128e6f28dfa892726b461e89a6805300a45ce419d931e2eaa0cdc19d033512464df8bbc891f405411490168917300c1384489842222cc4c7448787fa307c1fc44858e862a92241cf251e7512067cd82271f3911de81b847688f720b45d2445188a2410223bc451207d0efe1df8baa88e7286c5d641b9973e1da40dc876688e31d345b68aa6877f0efc60983c088db2a946388aa288d31e843d28bbc88c33f8425f8fe288bf40ac2c2902c88bb270c5de4451a07608ac81e444f92d20a4a21ec969087911365b28b90887f2e945d6896307e62d040df8829034608420cdc19b0ecd10f64b3820c83ab07545d0443b8332084221ccb9f0ece312c3b24435966e2cf45de44338936304c24e4427975a26ac63589a4838b071410842419c6a090471b41c183822eaa1b4cba906d230541b2442396ea23c4551436986d22ea220ec22b0b65104e1518278880f0c5418781fa8103) (ReplayFast.packedGroup 6 0x2af415c4727864e0c840fd472583fa07fc0fd47238502058c13947219bbe1ea46f046eb9f9e11843328fd91fd61baa38fc4f30961065625c81948e3b38d44208e368e370a1413f8bba8e330e9407246f58dea178a387cb1118e22c3a383c8310e0d1c3604080e28a572e8c14382810a561c045cf470b9ab2355c0898119041d1bde10686f70bc51c1e41b8bbc8e0b3d2c7b0470380f217a237fce9b05863a720c8c17d04dd0596024816482db06440b686ca8dfb10441fd46f995622aec5de46f3859e2a82378c2d90ddf310c28546ed84ba083a375c66d0a76114431d82ed08ee0c0a0cac4b71775061e0c381950d95133e14084ce8dd320d410846e7854a2eea369c32706420aba1ffc3ff183a0fea366c73d0e82083235ece131c511aee33185a888772eb433f85d5037e10ec3674513896e144c25946b7906a19dc300461b8c360522244cba50e2a20cc30241c1975607041d88667091117de1d88211116617da171c4ef05c51ad633d85a88a1f143c27146b38e861d6c1588b9e8d6309fc14782748b0b2cd42c28baa817f02ec05f81fa8d5f01c403680e88d5b083434a81488d57080433946a590ca1a8e39f88608d2f2e74018811901c906be5cf81a917de06ba34ac7550ea20832349c61d02911a46224844703f51a3e13186c8867f0cfc60883428d1b21943a688608d1716142be8b108ce70304339468980aa0164074412983fa04a22a3c5470d1112965d084a5039d1a262c28b0c852b0a541558bba82cb00ac05f81650bcd1a1e430820111022e92103c207040a07ea09fc13f08811a1622d845903f51a0e0ec81dd041d1a0617085030679159e5d58585175e2eac1af840d0acd19ce14d828102c609ea2c2c585175d0cbe34c85a8865b0cb419781fa87bb2eac4ff84e0845b2814116886d07b903ae5ce80eb17b60392338c20f09e604dc258463d973a044c31cc07f01cd18d67df8fd086133ebc7c183088c573d647b646299e5e3d22313cf2f1e8518967838f1c8c473b7477845459dba3bda29fc5450a7d188671d8e4e8c2f38ec72a46159c1e38922b8ce0f1c550bf617e8dfa82e705cc6ea45419b763752299c1731b9d0c166dd8dce85f30b4431a8f5a85a30b443158f4485a30b443148f3085a30b443138f1e85a30b442b88f0885a30b442a08ef285a314cc16882f9060a3a8a299c5331dbd0b4630a82d10c4a399a30ac6130c463942309c5390c4238f229cc50d0c2e389a286c50d0c2a3842286c2fd0c2637f217ec2ef05fa379a177c17305de37420b9c2e702e636f205cc01d00362e7405a850c804f003c0068213008e101c0134077842a02e403e81ff00ed14de436822d14162b445978b84886f224c39242c996f6275a04bc437012d099e1338d47059214e46af42e784ce0b9c29b8d4888bf18e422f448f891e18f2336c6390c7919ae7ee8ff08cd33f7c7f746659fba3fba330cfb71f9919767db8fca8cb73de429746599e9e3d9a32bcf511ec919567a78f648ca73c9479e46519dfa3c4a327ceff1e2919361838ee8856b396c15a464b9cba0ad2324ce331c8d191e7188e468c8b38cc72446439c0a386a005c00b1be519060058df084cf19041338d248c83348469c42e5a08a0b92181d04305c90bee822904885db410c82440b7816e3762166c0b71bad002e05b800b1bb90a661668dbe816f1904176830305f602dc14c8d868c830b346e1463f859a3702172d04705c9114681c845088bf40a422f463da04e117a2d5d0250b5518ee81185aa891f3ffc24746399ffa123a2a4cffb0a9114ee7fc85488a6b3fd429a452f9f1614ba185cf89061512067c384810a763e52240c4811f4518d67a0862b9e5a18a678d86279e0a15c677785418a663b6a183ceab060d0c06754830085ff3a9417f453f9d420be2299c3050a7e150474f85331d6115062a08ebe8a7f14fc76642b59cde0ad217ace6d05e90ba673482e88a8b399416843058c4a0c142a28e630ae239d22a2c5451d05189672686239c72188671186179c1a18566fc86139bc60bf66e682ef82e636e2173cd5d059105ce29c817305fa0bbc6bf8d5b05cd05ce0b98daa8a73351429bcd211a690ace65a82b2866332cc15942e586620b9429b905285cb0b9482d4331866214e429b90508a730b9482c448f891e404c29c9008891f123c80e45498a92404429c90068a93123c80d45358a6a403c29c90048a6b123c80c452f8a5e14ec7cc452f89023e9a185c30b0a763e5a185c4811f490c26184853b1f250c262408fa0860f0c1c18485331d710c262a08ec6860f14fc76a430186020c1c2998eb6860f150476243018a7e3b4a17fc2ff060214cc75a43018a823b0a17fc53f1da10be617c82ff0a663aca17fc5411d810be629f8ece856b0ad417c85711cf90be62a28e8a85eb0c2c17a85711cf50bd62a28e8885d30c2417485711cf10ba62a28e8685a30c1c16885711ced0b462a28e84859b0b3418080b71b060be2166c1731b5d0b2616482ff05ea0ba46c042c982e636b2159c2d10a5e14d416682b305921522308c03b173905e67bf84171ef904a610e8179027e04a2307c22d16b22e1227ecaa70a462ea2057c21d089204bc0944091842a02bc048807689b72d045d28b4309f90b2e5d784bd09b5000600082d5088e0b2a226c21d02ee0504094400980121132306cb411686))) (q (ReplayFast.packedGroup 6 0x3860748be301c1226e2188404870b033c2f4417982f219721c0c381070a2eea177c2ef107a128c0f08dc88c6f226c5d685891755013e0278637174122967ae88a390763dc424048a19bbe07ac6f047638f461d8a44fc88110c1227647e83450fc22ea244dcf5307a63d52315c021003e1c2c5ce43859e020e1478143819e063c041c08ba8870b0e145d443098c560c22266c8f3099922662068baa912f180462486028b0b16145d14895897a04f4257481982d605bc0fd46bb90322e72194c3930d75045e1948ba882230654088811709e5224e5d28e1f0b2e223e7148e3e821b2e74699810c8a6314c45d04883806207740d840099122002243cc24b04822eea3f4cad315aa15320d1cba502ea068c21d43f3974a19f43f483f290eb25844b2820c87230e44439c2d3061e1db2438c02d10b9217e016833c8ecb13ac3b2456f9c8a15bc70f8e2884ef09dc5f1826e840708041018b0a90bb07ec27885e6898f131c5dd484d9c6a207c71b4709909a10720fbc4ed09cd07ce0f981f7177504ce0998709173d216e592885090b320b47e3442d885a089a42bc143095d1aa628b84aa8d4f1aa4353820c877b2eac16f83bc90ab1f94429cb41162d0ef65d583c317b60ef2428cbab10a20b845d74851975610841e1484f910215b2040c081173921364db8bac89cf0c4c273484b8552072a415cb4110562e92099c133175d2126208838f07fd211e34d86b48ec316745d6896316211bce37982031749143e071806b01c913965d0887d0ec107e6272850e83e3377c6f081f103f2083a3e5c3d905c22eba0d4c1a7012606a23e2c2db06891bae084810b1775196e09b84408b472214352404f809e2ea217bcfcf0cca19b422885a31fb23fac29d863b08ee2dbc3e242e785ee2ea2086c26705ce04346a1453386be1bf217ecba1027607640e842b3855a37245ce82b31a6614cc5d084a30f3a0bf214cc2ad1b962e845cf8db703c20a646e98de88b47168c375445f8b46117a0bcc1790cb50c263e58179061114d62d18534890305e4240463f855a18fa29fc6ff0a7d0bfe37f82fe8c270ab43e386131ca90c0637f83008c9b1bfc32642cd855a0b32422c2ad053105ce3e382ad02e502de15680b68a730ab43e3853885a31f1c37f82ad05a1210e3e382ad0a6521063e382ad0c26393a41ec2ad0f8e0bf2177c2ad0f8e0bba173c2ad0f8e0b9a133c2ad0f8e099a286c2ad0f8e143471546438016190a336c5a30cd9123e2d1848e8a93168c2a4453b8b4614ea330c7cb0cc119763e5865c861705e4185452f82f23dec297483b8f963eca416c7cb1f6920ae0a18440905305dc0bd81fa904f2e740608b9d082a014a412c1450471208e13b8beb04f120565d5820d102a22b42704183830606140fd48218ade3824709481f908a2104108481d8fc2089c5dd481b910a1d5c430481981d22f3c07348178be2316c2f6481592ba257c1064813973a105401680e2902300b419f480f85ee17ca406c37500660d0a040c0811745202e2e88b6d0c15201618b831d03f51fe63f28b4116151fd60b582b08fe32eac20883be8187030c5ce434d8b960d323f7cba1110a181a3f6c17d053609da3f5c29d016609d23f1c7c7055a0bbc25182fd0b62372a3f0c37106e62eea3eec34905e20daa33ac675175918b6316861902911f463e787d7174a080c14d82788f7f3c2c2cc45ff8bfe314c2b646f38fa22e8a320cabd0de5002e15686410fba37243e987bf00151f76166800a8fa707846da47cb9f5228f47d542ad975e35ec6be87cb055a2e8a3e5c133173d168e2d18ba88f8f0acc5ce47c5a0960b923dfc299016d17de2fb8baa8cf31a6c33c85a88f7b02cc15187228f0b02cc0b787848f7705c43dbc51509c51ed634f86330d251ebe27483688f572e7405e82810056038a3cec5b11b6d1e6e28a84aa8753030437e43a182de064a01fc3a90742038a014c03f0052179a3ccc17d02fe2a82267c0b3099d03be10680ef0d3e18cc0a445258a4a145c554410d9ab204346ab4797882210123cac69b0d3e08323c9cb9f0f461bc63a186f08d6f1adc5d24785808e064a3c1c9630efd064e01585e6830306040c986ca82af1bec2ed415582ae055436441758d9e05d4364477f96821c3a01ec029007a179a3bec51709c51de62828bae8ee7140c2828b9f059e11b2307cab90c1d0b5e16b876c8edf2e840248ba10a4205140bd81ca8e232e7c3a187668def083407787110ded1db617985ee8db315d42b946d78db21b5c5de476b850205c4139437d86fa083a3b4c5950ae51d9e5cf879f0e020ae461a85fa8e070234381409180fa02423b2c4e51775064614d81908ec71e7c10847618f4218223aecbad168219fc2e94755863a0c5c39247539faa3f9a0f4cddf03d237823a8c5b11b960c123a7c4ff0e8d1d260ca858108391d1e2c185d88e8b3ccc7a38f5c84cf34cc13343318076038a159c33100760aca39dcf0b0e733b8477a47379bbe1ee46f0405381ce014c07141e19bbe07846f04735973e083c3418031035d1bde14986f68927124c5d647338b3a165438744af895e30542594731973e1c043dc85dc8ceb26d433a85d48e5f3f0c7ea46ef8dde1782396cddf0f623782395ce0b1c251bd616786f48bf328e42fc41a38c02068c2b64729957a2a822fcc8ad0bf10a1e1438281173e) (q (ReplayFast.packedGroup 6 0x179a4dac9ff11e227e24d6cb2f16562ef24d5c20d065f19ec19749a998720702312c6230c49269e4da874e934b105419e496d96d608ea464cb251191178e71a896d1c6d08de5b682368b931c5c2f1449b893e126c2c285c8907f20fc5de49a3973e1e7c38085fa93430a8413b479d9b921e745d0473b9dda2ea476c85990e751e76421879c933f0a3c13d499d92da083a3cec4a30f3a030a3dfceed17523b8c77a87be933328642e649958f521ec4108459d8b3a165458a4977942e27e24abce351c7d25562c686d884fb09f4416c29104e518ee31d847685df15d42bc8bba8187255c06182ee855b25544ab80c305590bde4bb82f68567030c4ab82b28fc7255c06187e28c4b255431246138186255c309465392aa194a241c955090505ce06181728a73030c4ab853885a325544ab80c3105a0b42421c0c3108521060618957108120f606189571079099e06182668947255c251450d92ae030c286464392ae190a005c9570016381470e445192ee114223bc97708ed263e4aa8f20931b255c700498b92ae37fa4c4c9551e451ba641986e8805f00bc0134441825e11022e4c1330b9104d609a8440930f1c943394985800e2eea4c1c9570186210c25187d31079185e30b82e8834f2e7c01b81a693031414550433b982e0cea0d3cb9f025e140c0d3497f91021f24346497d86920cfa09bc61f042104ae09b812b088125ee281833a92f325644664977a0661f6481a49559e2e25dc78b8bad12aa3c624bbcbab071e3c624bace2f0add25ce0a387d9095d25c655e84708d2b1a54442886092db20e41248ba492d71d6c0b48ba092c304bc09f49579bea1bcc6fb4821974a38847168820929f030420a83fa929701641074949882a247a4a3c5d10b8e2c524a2c8591fb1250e17a8e431cad217e210885e92633824498493b884224ea4a0c6210a7d07de107803303ed24ee019834692730b8424a49379c6a091471b49358182058c14087d0926709247048e371263384c447492f92a22eb2494c5cb0321248e6ac8d570dca1b8c5de4921886202d41fe491f886202d420048998c92258c4a8889908010436061810c923b3854714837c9237120477c48f391de23d4106474191e61d0248cc3b11326266c0ba440388062fac20049178856102c1fe4913973a041c48947c785d238fc72946ff8aca156c1384433813a083a1e1c43316150c2e5d78131097a1252037c3bb00de0f0a17cc143015d0ab6416830b055a1bfc3e382f91ee50ba641682e88a7f20b429f42f5905a0bd2325c82d0c950ad641682b48e332e740d4871889c32eac59284e08867315458a426f975e1a44279843281970a6c1374045819601142f34913973a00c4075490b809e18cc0e5423b92b208ea484cb71120f258c585472b9c8615bc2cb872a8fdb207c5d141918fda2f8c0c849059bbe1f046f0471d8e3a2e8a1bece411c121852069cf011e06034c1be49038bf630d42ee413382662e8a2fbc14d02a217da480cba30cc61f7c2e448ff800a084247ecb71046f1f5c2d1408b974a0a7411b808b0461026e04d849e91ef1e7c2f046a9828a1aa2476c01700220eca475c7db0fbe0832274cf0109d23c0a474cba90a4201341b048e78a420faa472c649161514162828bae905b39841468e5e816f20b405b86db1ba502de05b8dec8db7377c6f08dcb180237221e0c6db0dc20842056c67f02e902ae05580ad0781035606d80d507810d5e5ce81fb017e0d5a1f5c59507d5238e34c869d041923865d4804d08620d8246fc1df03b62eea2facbad0ba631942fa48dd93e6045c1fd48db9552313454f4039807201640e648d99b6e15045cf8de91bd607846e4830491af0304140848b891609ca460c5ed082d229e2188727090d21be150829b0c0111764dd845c8c9325ac5d646458c92191471a8e371c5a38846048e1e90b71a6434e82928cc3350c061826682af064c5cf82130bce083401d81568cbb229c5d7452f8a5e198217fc52f0cb90ba617482fe859b0b346f6482d816e37ba330c82d0cc120ee4168fc8860f0c2c7ac8f7286030c0437f83071dd518461808ee689030c04772430b890220ea068cf770615033e06780d0833f18440cf47d9975a2d1c2ce8ba48a47148c5d4428d8fb20a345ce47d9973e21bc5d146878fb21d34432868690a70054460432982460ca23b9c4ed0ee5159e5928566908f2534331884685af0c841c482d690a32544429400995aa002240bc58510a11f562c2885a8ec316543b047b596822e942ce88248e831d043da476d888e0b5a2fcc8ef0bf11ace3ab86b28d57171c355432f8faa198c19745698b2a15a2191c3230ed90e4622c8390898f259442341999fc23f8c0cc84c68e9f205c5d543a1817a0e8220fc41f0e9d150631f85408c7318e45ce489d91e2234444e45ff8bfe2e92469c8fb11f20832468c4ff09f22eea466cb251621232e5a08b1091931f5c58648c796820dea3b6c4570ed923167ba830a87cb28ec1f248c38092179a460c6850ed903a630880e8917f254459288bd8f9e1dfa45dcbad12a22d042ea48a992a222a245cc69105ae07ea068c0d103f522de21785c1080522d606080ec91672e7406080e69163084c39248af965e175a455cbaf0e9e2eec0ca84f9093d22a61498852914f126424f81330a0a176a3b4c2010ed1214e59287cf10a5) (ReplayFast.packedGroup 6 0x224e08b88f1090d0fe65ce871b01d5017e02f806107f101ae499806b14c51d9e086863f1ba627a470a850d14562e8a2b7cb9f0e7e1d9a196cd330a7d003e5cf8ba102ce36dc42280b703c2372c6e989e91c322e8c7048e131c5e15bc17a89571126280c4c38267001a003c015832d1a85283e29c8a0e956f388442041ab83562e7a196c1fb065a0112541c3830a79106e20d8b9c911725fc0b18b9e83e32eb450b888a83d3377c6f081f1173e16c45d081e91505252e0d781a91295033e067872501951d1e2808746956716f42e08bba927f0e2c47247bb89ea1eea354c4ef0f75154600c801b003a1542024c32500910c7e383893f052d01265b68ab31746012451e88c912a22eb2024cba3156e2db44bf8baf15662e8c5b68ab714d223343ec87d70b4605f428d8ba505360514354831f05e6010c02487250ac52afe27982f109692ade5598ba316da2eb44a8885b119125de4a68976811f023c24c80930112075a04dc09b092d023e04f808f03ad2ad6034841c9567170c5d7851b089605f427184ec955b06fc37440f1854203c2521c88114852aa6350897e954b285c0ba4a9d961a2c5437987b495370de41184a9988560daa54bc2f30c192a56241865495270dcc1a0436d85e20dbc1b6417582ea10ea548c2f1095921a634181d68baf21a42eb46e785221b9a547cd590dc6355a546cb2503812a2e178820e951319fc5d24a878e3609ea465c7e511952a160be85cb09c52a0e0f2820e9503010c1b245d79416175a466c7d71199175e5ae8b1d0bad26ae17384b08f0f08f43f047539f9e11843a9447d88fa12d21c9c393135503c60a387870395037e06f80f10bc9089e3a887d313d1042e085822694ff04ec0eb4a7d885e0ff20f1c1e30bc929e6316820c94e719ec2e94a71974a16540a28230904b2e942ca882494df384c447c88f13951d462a089e90ea223f2536c2e70ba529ae09d84bd095d29a64a88bac92af382470989571745299e71f82f494cb28f454f4a63806e10540724a618cfe180252fcb6d1151297600d8019003a1cd252dcf0f0ca529664a0859717451c8e06087228ed702cc3b544e981a6087c2744a15881606524f8ce131125222e33f85d48eb32ea4776859913e1173650a8b451116173217dcaa908da1d6414942e585f60b9252bc8f116e62a8a52acb730d4224b2529cba510fe1f242444a0f8c2e283c1744a2985ea0c024d3c0371451199e33389a694a33d740684a21816628824e8c9d101a1293e05a889a949b05c446b4a4b8c223be2419cf5f01a112265d287151066122223dcc3f08f5031e063889a92af15c451543038352083a176c2ed06050df61be8956891311ec61f8488946b224c4e54a239ab20f046ab4a218502058c51149e384ce0c124cecf0f12b5263679f862693170e541cb80cf133924ce01b841501c5233e1d9840486fb38845d288cf12660df24c4c39106b607ea325cddf132a3782304c6310c110c063258300856b0ad4180464d8c961932228c2b50c990bee22882fa85db114417646539312194a4aec9891e71256e4c48f36859b0b344c640b7816e263217ace5905e923f66f5898a8cbb127c32e40ef91a603ba37bc8eb0ded214e35088fc8653046c194462f8022214a2a3ca3d0a8d16de4ad89e2840b114c10240b18b6e2882013c0b1004d067e099819e85af111c16b45f992ba17e2163c2e7058d00be0b7802e8a7f28d429f461b8c5e186a506cd591aae28343854a49871610441ff484f974a19fc4274841908214fa523c311082a25246118920948b21fc521c7c910c1019e11880670471290671f8616945728ac48e4a3f9e7e3d1a309c22307610ba630982e8935310441af83fe925b285c4da483f925a245423645f7935217da294ce351c6e14a441f49999122266251bc4a30ae128d67048840835b26dc3a741ab835a2f3c0d542998532262a46cc8d91315263e786898e94672e7401b828101c928c61498a1c945f28f42228a1c945b2e7c140816b034d28ae5078e3e945310541a34a27881a1002512cbaf0a06105401b831109a227361a483468e771cec4e649338946001449981f093b335646ab89d90e15127e5d7849f17de1262064c585093d00be064802e944314042bc8a2094470a8c13d4a2188320a2c2ec496182c2258250fc0370a0610544028346943b2db44644a1b8ba2171c5868b24941f165c71046218c4214fa506c0050781267640c8270848b38d471b8245133908160b08204919f388471f837d119e2132124ce351c6e213412482450aed281e71a8e37049209141a4483b90763f62310c5350c41281676c8ba91dda166431248cf8e5a128a164c2c9119d280e6db8b9f1742372c0f087cc93e7030415849f19dea277208ecd59023a355a4f7c50508d91d1678580d1131e1d123d4c7a9035d045608a81108f0b0c9c3c249ed9cae0bd24f5c037134927a66f4898a93cf05ac17c47c586de1f124f1c6630cf127860f687e093bb3c2c4c749db964a1f7c58649d984460f023e6c305094519e63e6867893af0dbc18645ab8946385229ac4a30c2911de29a85ab08ed274e7718ef493a33d7477a8f47139f3c2c4e6c98f1e651efe3df898e9397394c17449c9841e0d2418649c389463854714423b91d608ea4dfc73b131d26ee1a28bd3068508161028960804f00b401345e7805a)))) (q (q (ReplayFast.packedGroup 6 0xd6a5b1c72505f207ea5aec28d10ca09d25adc431019a0e2c20245cf85da173c1724b59975e0b84276844301360fdc1a4893a96af1c5c1f747ed82a61fb25aac32501b12d4e4a888cc96a31d5c3f48aa6969f3bb45d486510b31274677089d094c32d045304a9b8fb22d0454d4091816a0a74048816f04f1024605a829d04f205ac40c835f0121248620a83111241104e0b1841291d316c44f48ba91ba610c44748dc8969b05c42454b4b974237242d8892e96932b0c4f6444f8b0a150c227870e8a9f1f642a78b0a8f6f060c3db4b479052032a5a2c5e3126e2a024b7c41b07fd197e4b7865e8f3b1e7430a44d5822e141426a852695cf2b9c3764b4385e212ec5264b3f92c62eb259dce211c51193e3278eed1df12c9e086830494c70514593484b97420514425437d86fa272a497cdd313d11a8e497859c8cb7112432d441790fe1a8a0cec19d082e298a2f4c07d0bd1008e0108023003a2ebc2be8a2a8b5f039406285ae967311143b44a15851e0a7c5dd44198832285259ac0e50a1e252a599cbab129a06720aac3130f6d0486090888901de285c0aa4891911219fc2ff487d9c5a390a3d9c87d11222ef221cc6fb08710a2644482888f5b377c6f087ad0f662ef231cc3050c712c064318b00966303045ce4b2f808607740eb4adb974a051453882310fb22c2a4c2cf531eaa0f244c28ada91d32ea417988e8964f2c9c5d04aa5910219fc5524b2d8cfe285c0df4b2b84221ba433b882e96532e840268ba102822c9e29081ca94e725945394b2386be21ca4c0cf5307923d52269ca3d09a62602540cba90692148454087dc96430d24178824c920f0dbc4834b1d809e148c3c881ca8deb382437a484d926e28322bbc9370aee213258ccb1b166e1c3a2abc5030aad2c56025820e96271be456984708f6f13b43db465b825a196a3bec4ed0ef92c3e28284ed154d1ad64b486b4961328ec149843d0d692c1e2c2857d063d2c160608b9c8c2f108401b868081272eac2c083cf07710226049808900e10ba60618e090c2a04343a889571746185c17485e3109a00140f44b0190ee0af257fc59513432e940a28562927b0f941c94135825a04d2366c8fb0291172636685c8913f178c44f490785b60d0a461c4b3175a1f64483489f8b2e21345d28003126e083a3dcc35f081a1ee209bcb9f026e2bea119c95110922eaa0eac93d134217fa05ec0bd005a230a038cba103a62f640ea406580ca01c4119451f9742147c0a280388fcb1f9444f4a7d862229f211dc8f911f608ea2d7c50f0b5e0cfa4f8cba31c1227c22ecc2850bb112162818505090a2e7a57ec16f11ad2bee5cf87430ec61bba57cc5bf00061bb257bc4330276083a57ac2a110fe09ca220c20908812b465d786a917512b3e27a83130f6d19be208866e95970b2c5074ac186362a1218cc31b129d059e27a831902cd2a260ec81310361150e2c285431625097616f825d0771298e2f8808101c526362ca844511291f763ee820e8563206415848a385420a6c54486c88f73033444d45fb8e021ee42fd474b914626347af41918e4a06420aac67f02a91a4e3a5869294572ebc2228a0f975e083c2798ac08fc715f45d7456d828e05142b642a9855201340eb466f973a0e94565820e8cbf197c33785a882cf059c3be479d821a1e72061c7e301862e7a46dc5230a2a236a460c8c105860cf241ecbab024e053c1d889510be105460a8814f14451ab610686330d590b361668ddf016e21146db8db517fe37822cfcba5175a2d042cf44cd899a28aa37aca0f17450ba63b382e88247048c37a481390262e723b3c83d0ecd230e00888c2931720f456749339846262a496c94d1259225e5318b9c8ccf24cc5ce46058cce2eaa18fcb1318d62c32187c89717490006187800085170a2c18f447b974a11ec30245d795a2175a0b2c32702c90cbe4a9832e8ddb1bb47a94add95ba089a3a8c75111b12bce00e801903d12bc6011801f03d124e62c28b250aae2eac613893895df00ec0714aed8d0606aa190c321064e1c94190872710320be2574cabd0e8611b2028c36b00a20d8201ac03515d103460688f5d1ebe1624795862695d716141dd4ae986ea0cfa573c2230b7d2b962918aa68f3b1e743e6443383a6012c21948b98526084c45c8bae949b12d45fb84b08f83172c52642e388960b8a11ac235041a23cc471869280db1f04285406380da018c1194ac185be127a376cf550c6e1bb231ccd33173a350c25187e31bbe378439b8ac11419126e0b38b9e8753172c1d44115975e020403f84f3093504460888115021e13ca082c1050c711aa622185cb064a1aa2571c0d5015612c2389cbab082201f41dd46f58e261bd252ac94d14a9012e0e9804b03952b861d282430dd503c60788bf903992b7e208891e902702fc40981fa844f089c46c400185e6000240dcb6d10351ca63a6872895bb27a42d888d88f9b37245d08b9f1b6a16c43e64adb937a27145de48578b2a215a56cc0c114912b5e2c48f2a957f2afc1074107973a00cc08380e4959f1d9c4e54acd973a06a41d280ea959701fc35d4ac980fa1aea02bc06f00ad24f65d288810bfd0c7e2128746852f0c7c49e8296958f2e74210850e87bf0a041ef48c39052230a113c63f1742372c6e982269587384c4108e2f0e552b063d381e5174128ae10687950d25) (q (ReplayFast.packedGroup 6 0x99c31f80b7005e392c023829b169624dc70c82b513da38245614047804e00bc7258baf0082140c14080370622030420a8d4304ce18fc05b80c9004e00bc7258041147a350c133863f016e011c5a589371c320ad44f68e09158503267108a89056a27b407c8b4b02c6059413c8e090e4a385c16a8e2d068e281c721409191b224dc048830113da392c44b86670a1e020451282c305c20b7416a8bab12962c94136881914d201741ee83fe8123350c133863f016e236470c8e091585011e14080c107be058c0b28bad04f222fc0fe872516462eaa020c0271a86099c31f80b7173e36d43a889371c3200bc72582b513da3824561402f90b608da013c4511db2011c51e816717521ef420a8091123e192401787d704da09641358261021a18fc05b818f004e03cc0178865008e31c43a1885b1489009e7108a8901922ea401387d7082a247c3248431175e02cc01b82f90afe2eac5928733112a143c5d48431175e289416e8040819336d40648751145103262a88ba908622ebc026852111c20da44d0833506661ccc25380c8831f03cc0178865008e31c43a18ba510b62912017ce4b082603cc3de810d1c9618fc05b847b016e392c5d480b3050200bc0c789371c320ad44f68e09158511ee6da8751126e386415a89ed1c122b0a209c10d0c7e02dc5be82b513da2e047048e16831f2d2c47487250825024602386a508a23b6407981670f7a2ea455e8743147a108c1f888531c9611ec267802f175e140c140803700021054059829d167e1c944118091031e206449c87030e1a0f741618a24899f36d47048845016e002c70b8645056a27b4561810d0ea111ee7258c7108a23b643be847b1b920b345be82b513da2e047048e1688f736d45d287cf157a1d0c3c7878d0f02133c5d683f308f61e0c2e487fd100218743b847bd86222ea23bec845016e2e9470f8b7d056a27b4395810d0ea11a962e5816782ce24845d4441782fa1df20b3c04701e6114476c8b6902ce36d420b84511db203cc0238b69147a1cfc3eb8b71147628e455e8baf0d4e1a943c78a5702fa0c6c3be4417969204343a8416781660a040b187bd14421f445b888650e7e28f451d8a39157a1e5435284170f1e2e9452b81fd03fe059a5b4c0f310a62d245a5810d0c7d2d265b48e4b126e386415a89ed1c122b0a514c7cd1c32208448e8a288ed727b415a4047808e2d240798e09008e114476c84fd10a6190c7258b691c2e191415a89ed17022b0c14e876b1b6a04343a84b4992422ea2023c0f308a23b6402385cb09f9250e5a482b489fb1d0c56640479712392c7048baf01e602cc2288ed9082a172c2e885c717521d0c55e843106222a8426284fd080223d4475864911ca154450d854f175a2eac5a08ba51c420a745c3804716ee0da470b8a89140e38b44a182b4970f2e941c4838d06be1a443928b8697132ebc07980b308a23b643eb826d04d609845b68b8901e61cfc2288ed90b962b325c4c4150b4e172c2e3897117522eb42918027123e10c444c87f90aa2286c2a78ba517560e341af8691170f050c2b14acd957a1c623dcc67313d91c665b588f1154103ce079810d11b103ce0798e4b1b6e211405b89371c320ad44f68e09158503e670c882081e7114476c8719173e0a04059889701e603e401b8ba90f0a0c441b4833506de2b34136816b0f711c665d58ba906222e7c14080b3112e03cc07c8415006e0da419a836f0e3209b44908a5517590116016817b063a01125c1c2670c7d1986330863e8ce7386470a89748c9b18fc3a88b4b0ce636d2228c451108a02dc0868751126e38643268e0915852e065d28e1f0b2e21f25a2c07f01d92bce2f18af3120a15da554cb7315512b7616e834088a32ea41888db7021a18fc05b800b08a22d2c70c86450c9a38245614a89801619147048e16926f002c70c86448e3b140c5444451821a18fc05b800b171211445b68db70e9a36d4086863f016e002c56e822717061aac5d18e0910ca385c322864d170e2ea438e8937170210c45a24b819a862e025c3ce431c5a3884522885b170d2e2670c86450c9a38245614b8790ca2db43a68a4516ae2eb434e8b85887a1fe25c1c10d0c7e02dc5d28e1f16fa19345c1859717452e0e7218e2d1c12385a5c0ca0d1a6605ca395ce191c5a1caa228c10d0c7e02dc0058e4b08a219147048e1696ff22fc5d545c99b6a00dc6db8293131e17245d588f90842137429345c9852617225bbc0b7059a21145bb8dc896fb387c5d2800b0c8e19142cb8e0b1c2d2dee2218b4294b30b5c05f449b8092126a372c951175902be0a080ae8a730a04333451f8a722962155cd590dca355a032c11117422e9415581450a3e0194279490392062e7a078cba10542051c0784ad9882a0c6c1fe4ab7975e2eac170838b00ad296652c8ab68bfb171c56c45618802156c1fe45598ab215841fd408d90d617f203dc07b011a0e340ff838485d7166c1754b7991d6211a181cb9f05b613d41814ac9807600dc2ed484d8cfe285c2e948419282210438e884c91232e7405f8ac88bdf22445d2447d88fa17ba4c7c29312d90b06009800d06be0b022e4c20d0df61722311c98f1dda188a527c415149d212e5d0804d0a42212a5bbc1651b692dd65d288890e2e0d9a473c2f311cd2dbe03e87f0899313245d64b69816e043431f4b65806e) (ReplayFast.packedGroup 6 0x9c5d0800f147a2ebc27685171581003e0228027001e02e43a680c90f82043402340c99c96372c1668b7d056a27b45c08e091c2d02e60138dcb059a02e472580f301720322079cb7d056a27b45c08e091c2d032602287c1021a011a05cc0450b96030418d802708a23b640078b6d157a02e45d580c906362e842918baf09da110c54240c9955623c45d483a905820e241ef40b9974201245d4400f804e01146e582cd0532386449b80b9173e13d45d483131742146c2e58a8508ae003a05cc3011c122b0a022c0271b960b340868227126e061c0138dcb059a04341138937059603cc5b684511db22af43a684c510ca1f5c0138dcb059a04341138937174203240228a3d10b628ec4bf8861174a388407c86c7060208d417a8167082a02e408c8339159204cc2a582451261046642d80b30fae046c2ae8b091759011615180b30e9a2db43eb8acd12e21ca45d48523022e24344888415008a291c0268431123e24845d783650c9209645d6833706ea0acc2a787f9170d03260798b6d08a23b6455e874d098a21943eb8d33004e372c5d08d430192260c6da8d591aae18ac01b828102c61b8408c82d90fca216c4718123141a1c745d742d9804e372c166810d044e24dc5d28e2101f215dc18082f51c7e38a47048e12859719cc180895705e9061e50186730602255c17a417196da216c3f24167850236d470483051c26128c7148af31c7d03ce0138dcb059a04341138e19126e392c15a89ed1c122b0a064c10d0c7101062c28732804f009c6a182670c7e02dc0208ba51c3e2df40b380f30192009c6a182670c7e02dc0208b7d08a23b640b88ba50f9e1cfc43282cb018210545d288890f9e172c5d6831915b212245a0867f0c9211cc35b81bf04221d8c30f81870c6217ac3708a32859700bc40d8abd16da2d5c26288e282e3392c15a89ed1702382470b416791b21cac18089f105e903ce0138041174a350c133863f016e2df470f8db50ea21cac18089f105e903260138d4304ce010431f80b716fa382470b8b81060227b417a8e4b13e2214c46c4041975203cc2288ed90082009c6a182670c7e02dc17c842101922e7c46c8037050224dc70c82cb01922e7c140803705f210840b884f50a3206a4060816685972ebc51680c111e20b645d782e1173e2dac29385090596214c5ce8b65173d0b2e2878407068e0dbc1a48b35059605bc34842d99c960ad44f68e091585032616c80f308a23b6402080271a86099c27e88530182032217cc2d901e6114476c8041004e350c13380c105f210545b58bab13fe23c44ac80c1006e0a041598925175e1aa429342f9973e13f442980c885b303cc2288ed911e22dac02085cb09fa149c5cf8925006e0a045d482d916d623c429384fd175e2e7c28483f505ae03042108a2d173e0a0401b82e1134e0dbc59a816f06ad0b665d58b2512b20f741f380c10e190ace38684e0831f19144a1416786262e7c27a8a330a1e016418189cc81e7009c6a1826702ce0c2c5d480c1082a18fc05b82d90b8e08041ff864d11da0e5c49b82b305f20acc06080271a86099c0b3830b05b2171c5d48a4917562c941888bad082a15642288ed90082063c5b6885501e6104a17cce4b168e0ad43e687b8856703040138d4304ce059c18582d90b8e2ea45248bab164a18fc05b82010c9a24dc20a83ff072e23b41888bad0ab2114476c8041031e2af401b82810d560be440c870d16da21542eb874f1c4203e41808acf05ea2d4448e8a8f05650c2e31f80b70f9e1f5c5448e4b056a27b407c8751169624d46da42d9869a2eb456880411752059c2288ed9031e009c6a182670c7e0eac5d78503157a063c16c80370e860c44060841517560e341c482e110320d1c19a8311006e10542818bab05c20d1c14085d1160e0c2c1a4807f066622d219ac8d707fa2db411b8355098a0cd4471434d975a009c6a182670c7e02dc6da8751126e114476c80411752059c0c7844f004e350c133863f016e36d43a8893708a23b640208ba902ce063c0608415069a009c6a182670c7e02dc6da87511c3224dc2288ed900822ea40b3838d07120f7c2098e4b056a27b47048ac2869b0ffc1a685d108260f0c7258b41082d113e5d58a1d117e392c20bc2b501f227b2209cabd10ca2db411b87290d32245421c88f287bf0c442e58baf08861eda1d5c0b7143a22fc50d8e4b1512235c15a816313da2d2c07c4335843a2172199c07307710b6601b8311018210541ff85d114362c345d585850f96205c5d7807f0756140c18589cc831f2af43a183110182105432483ff08062eb42e585c70ba225a44a8896718d62a842d68bab122a23d44798baf11d6113c10e86fb07c21db417087130eea07ec16c816f03260d5450f4167975201040138d4304ce18fc05b88d9126e38641998baf173e0c440608415145a059c136816f07fe0d7c1e3818e82cf2e7c2818281006e03040d781a902cd0cce72582b513da382456142f98502030417c855b0fea24ca17cc5c707fd063e3248a1d1755059e01b8311082a225c28780590692083c4d382dd175d03ce710863f016e36d43a8893714520c6c20b8bae8193011c048c2811699011e725863f016e36d43a889371c320ad44f68e09158501065d48baf147a009c6a182670c7e02dc2288ed9082a030402080370502140c04880271a86))) (q (ReplayFast.packedGroup 6 0x136a096cbaf097a1274096808904da14ca474c4b3134213cc129850e9187230c259406380c603b2473cbab147a1a44583838d0e2521465d6895110a101065d784b300821272428cb6d175a2d4c51787d90bf9213e12b80ea8fcb2eb41de8ba516821f5c33f88810c02213c45f8bab16822db43eb838f127e2144465885b0ebe1ff43f2484f9072213c0a388bf175610445b68baf17520b5c59883ff04c209b41358861173e21943a6897f02e21a741708b07170a1c4c10e85d690c32eac16b8521082205940af8b2f015e07ec03e85e90fe201a410782df15c60f6451e831e90a322fc5d58b4116da1f5c1c7893f1196216c4018b088a2f145c42a47bd957a21945b087bc877b171c0608ba9062210541de8baf088a05142ca84af097211642898a7d07fe245c1cb8850852b051425784b90a42144c1b88375052a2682428c201053620a4543422b886a08aa3bec41105ae239a1decba9077a05941888baf0b8e030443083c6877b2e945cf83bd175a1d344328b6d02e221422fec5210ef9069e16f81a6877b2ea42fe8baa814302840af40db81b60ef20b9c17313d11b6e15086da8caf120c32b48e7860607ea22cc45911cd0d1e281834691b3238c521468582ca1a12461c7d914da29322ffcb4116a507461a487e100fe024a0e7c1d1039e051c15085fe8d0b1a1447381fa8ba719f42e948a383fa11244b04891888e1a443928a9a90d30c445134861841202ba42fc4fb1505217603e80ec884b13ac2c184250bb121562768ac0909b002c3228e09059921064338bbc8f7b282c45747879c1229ba337c787069111be39b89050f79069e237846715d902d65ce8b9f006e140c0d38311082a031200cc021003e00645ce80b50cdd04ae22d812a902f0c5c40b481b9072057a40bc0370a060b544d242bf8b8e0afa3fac9410fb91fb671483390f6e16aa3eecee30eb11c7614080370e391f463218624817f2e7401b841505aa04c405f85ae834f2e7c5ce8415006e140c0d380bf16690ba617483148f9b1f5c58040b99c6e02e471a42e9920a0ba23e0c0a70c191b165d583b10d891ef647f81e88f73143c1a447b795e228323b4cd33164e2e7429a88408c2f00dc21082e10c2e305c4bd46c58cc6254c3a746c380ce21a22fdc8d10a790afe22285fa847f08fc15f46238c463cca352cac50a1512562c084948b873884352403386220dd401942f58b560bd2171c3250b860b8a06dc0db093d17ee1c5857d0ed111ee4ee847a892317ec5cf445d975a221c43b86c50d86109c22e8491042119365d589510c991e6e3a68abd16da2a8a023c8f1008d12464dc84908f2701cc1df477d94d62afa17ace211c521cac17a47718bae1b1e5d5842100fa1b1a3b5ca4b0d591d9e7a983d11ea91bd63e38af301a9180e71086f51749112e770848086372ebc22584ed0636180a352c5ab0d491d462d58a368903105c24046f59c121af437a473f96de07ea39ece211c522e9453382f515e61cae70485348deb035457987c68db7220403346c797560b842be83ba89bf28f44b584df153d13be3bc84ef0a4d1ade5d18e090f9e384c59d457b97421e8c2bd46ad933a1662352ce2901a919ce30f87928cbf25340e046538b22162c5dd434785c20d1a327c51516f519365468baa880f3b84203438781020e1a2b7cb9f10ca15ba301cbaf175615f42068ab68a8b3b8c2a242af855e09da29cc4ad185612c2056ca170d42220405643f98a722e72059cb9d0dd602cc1fc436d8a420134218836c81e3180418780f10c05190e2cc8ba881a7034c5d446118c22114a05dc0bb0a6518fe10783490065185625e86148c7304345a58db6806710540194615827a12b218ec2e1063a217a251cdc90945120624086119dda3bd21b1c24d183a0d8a012c055004a07322ebc0bd03f517261b78adc8a370c9428d8a8484e30a3443282708b270614014458d8de608044b68ba28aef1f1c4df43e785ba26ea086c10d13d223f436d8b2681ab38245d187c707ce165c71085348157035405584ac8ae316342c987e08ad30d24019c033067d01b630f806c8ab7045c47884028a9f28444fe89f88a9714d43e9834c8a8307940e6445788ae0bcc3cd45198a2a2932284c3ab104113d65938534883b090c20e44cf85ba275a24ec49d18221262253c1450ad2230a133c26713d223f436d89e289472e0c6e988fd169636dc4f1418f8c86063a244c365075619145c0876a890b0d941d5864510421daa0b9cb8302e51206788895a88f73c444ae44539e22194a227cf0f12b91106308864e882f184477d44138902193a203c4811df50bd672082f487cf39044e542cd859a385a1efc2cd1c31002e166800a816f02dc70b43ab816e38621b2c0b70015030e0618570869b030c30a433981863852086c10d0a810cd6086863e84cf099c2a04027829e009a199c31316b10c665528bac862b1d9c37a430b8fba2ea2182caf717410c0e00a889085f320645b142d98b8e2d6a165c0171645097612e8baa8533238c356423b909a2eb211ac73d16ad08ce1888a4e844f1a6c32f4187965a2eb2082c1051739059e22984408247318c11d411992c608ca07cc2a3114502f618a80bc81e713b424240af82c202ba070c0e1173903265d68a1714e502e60a587ec808f285c43a89f8808b2c940e040278ec61c043b8400f808a) (q (ReplayFast.packedGroup 6 0x261a0b4c7d7175214840128baf007a2eb44a68a2f14aa00cc5cf8aa902720cbc3508b73053605a447d8a310d0e2bfa0b4cb9f0e9a219401e8b7301821a8409c829b175e00945d48bad14aa00cc4a68a2f033e14840a28311155210544bb816915622a8c0fa850b0076143c474833f050a09fc2cd858f0fc1067e42885950bf905a64fd86a116e61a3443b888707aa26b40b487610d0e1b6a0b4cb3716a504e6012803d175a29543508b73175e2e94554888b173e0a0440b80b51751036e0d38b9e8147148417e408997562ebc16f80da804b00945cf8bab007a2ebc5d686a1011228f42218445184e11242238b7312c61f5c58683c301322c7c3ec81451752148430b84ad11e2153c178841102ca0814051820f0d06239c0988467035605a426f87cd0e3207bc21a4089804a2e7c5d58baf175200f45d68b730fae104416b816501120514051819f160a058c14d88a305f21c9409c835f00fa0e1443082190bf908165d58a5906be01d20cfc16505ae14841c5898d0b2a08141038abf0d0a29643814089807a2dcc5d58025175e2ea45d6896308221f5c29086a1174a02645a088810cfe02241c5856d047607c417383bf0e3d04e65d5807f00ea1eac1af407580ea2eaa04cc7d7174a2d04440867f0ff2232c3008a391476200c3fe88d90ebe2c22044c03d0d422e7c5d782811116297203ac07f0f261aea032c68314fe083a012c03d10a61f5c5d6896316e22eac5d78ba9004a28f422284470a8e18d44848ba50fb20a6c0a2876f0e4a1a44118842105c201f403083ba80732ebc03784f3041e022424c40259752148401e8bad10a61a843eb896316e22eac5d78aa9160a1a345d282a1028a1dbc01c85850b061a2c3b0860d095e019420882f308fe1c942b1844d004a012c0fd825710b900e601e885316e21f5c350868d05422ea45548ba50ede14845d78b43028a2c145d68a1712c62eac20882d70e4a00e404c87d7007a2dc45548ba510a61a8434682a117522eac2908145175a258c50b8865160a00e43a688f113f22eac2088ba5175e0b8403a892b0b250266170831100ea18fc27988c30132126208ac145142e258c25384c1118500e6012804b0072213a039cbab092e04541fb819f077201cc0704075975601fc03783b9071201a403a807306f6094c392802d01d90266131809902710d2e05e8bab06961dc2322cbab08420eec439807d105118ee0bb80bd17560e441a586c7105118d651e84450ff101b6398806c8c071f4c49745bb80d20ee22d4cf470c86273a0b9c2670fa605ca1dfcbab00fe0f4c1df459389e619721dec66b07791436481850b0df6187421e44db80fa159a252cf3308b90b4638282d0893b0964176448f8956166c0ca406d80da084222ec3391e8e05e419582d18cca2314174894505ca3fac16844258cca25141dec2e91fd60bb4168c53b04b10ab61688f5f05590c1e7ae830686db18d47f4436590b219a21a8cf4d1ec50ce67a5865886573d2c7b1430386ca191a005c00b0c8d0bde005864485d3407c33642cba03e123a12cd01f0c75089e04085a881ef03dc3a441cf894a073a05dc0130175009e0a980268437058c38e41b98c062e8a0b8ca63174101b60368b9e82cf0c441b6412180260c0a08fc11b023e04820b0c01105950556221815480ab0154286412d8b761092094c32b0b25030e02a80c281eb1f7c11340dd82d6059a05ec00d0179026e2e888dc80b31dac5d44055821a0ce201ec7e5077a2ebc5d4809b006600f40018521028a2db45d68b5312a20f944648a2f065e28c430688f310b60b9c14d80dd0ebe2db43eb8b9f10ca012455e87bd0c3a1a4c3cd868d0a1606e40fa845c807b2eac5d78ba9013600cc02185210fca05145b687d708220b5c05188650e9a2cc414d849d165e072c0eb85a30f4e016402a869910b6240c07288fd026609641928443025200f429940dd82c62cba051cb9f02ca00c4051828114b9028e208816105020d5a04dcba90a421f941de8b6d175e2eb414d809b0bfe2d4c4a888c9145e0cbc3ec860d0526268417988b081371f9414d8bad16622ea42908145077a2db43eb8baf1756104416b849d0136059445182f9130e1c943be835f00ee01ec03e85c10b7a21843f884f301ea028c10c821b01ba237c55984ad01561b0c27d835081372e7c3a68865077a026c0b88baf175214843f2829b147a2eac16b885b046e1dbc39289a10fb234cc6da8dcb164e2d0c19a810d075620847108f2b175a3cfc0a2846116da1f5c80f8f691f76003c42a8ff31c12384c39e812d0dda083c385807b1052212c6a182e90882120c32a817905ee21644628f611e963bb43b5435186a214f224ec82904da0e341ff412d86221dbc5988baf097a04b4526868b02322264136835d0395026e5d48baf17560b5c5b687d7175a026c22482e10bae0034473409b973e0ef43eb84db10ca1f945d68ba90a422ebc5a18bab16da2ebc5838b9f0e9a0b5c208829b05c223fc5d784bd013612742828b0f02661e042ee48ff841e01ec03f806f0bae0ee41c781fd00d21fe456d48fd8e9a2db44b887290f1a0fbc47944db97521f9414d876f17562eb45b687d7175e136c47382e089b72db45d483110fca0a6c5d687d7175e14845a18baf17560b5c3b78725160e104459882e1025a083c03d807f00de07ec1dc893f00d2) (ReplayFast.packedGroup 6 0xb9c0364069975e2eb40348051175200cc0bb817b17560d7c170803d12c614840b086451052161445e8ba5028a01dc03d8a1704c606d2034cbaf1b6a21145d48051004a03045d5817702f60d7c43484311a86099c1d58e4b1c122b0c70989ed1e56003c76c841309062eac0bb817b018226a413285d10b323da4776891b133a2eac019802502ee05ec1af80c11e563cfc0be8ff3007a392c7e7852102c21184414807d0bd21fc403485fd1f76117479989bf146a2d0c11782451c42223a0cfcbad1682174a04dc48f149901465cf8abd02fe01440be8b6b159a28ec2628bad037a2ea40288bad173e2eac04d819e837b1e54496409b957a05fc478817d16d605145d7846d0a46258c5668a3b098a05ec5fe817701820d7c16b8411013620a4392804f0f22285c03b807d0e0607341318689036b13cc461419f807a2ebc5d68963174a2eac45e817b02ee0b5c414807d0acd042632a819e813705fc16b8829042a133202fc25905c901465d78051175223bc01e88f511d6045c5d680c102f62ff404d8b2512a222fc3878ba50fb2148404a81450c1a08c428984b305e612e4414821511e60a4c1f28a1b1016245c02f842f0e35026e5d488ef11ea23ac08b80c1173e2af40bd8bfd02ee05fc0be8bab06be1044299857f116e026c2de826504aa14843b68829042a17a403e88f305261fc419886fb07c216b403485e11166014c0a3878d02222b8c258820f06ba150204ac6f30e4a2a5c387406d8fb217ca028cbaf082a00f40078b9f157a00940bf817d08da148c79f8bad01823da47f9817b17fa01b404a8b250b12254445f8ba5012e17042de85d104ca3f3c3cc84611f7608645d48eed0b322d0c328834b1e52120c32a81790cca0ba417282590a763fac4a288c50e0a0eec1f480511dda2e940a2802517fa36d44228b9f1c96018402e82310b1e06d45d4804d06d2042408141b59a86099c28489ed00b206e44f18dcb037a0da419b80e280a320a4053836b149a0d8402883710222065427981b5047d0eee5d2802501822e7c55e817f1b6a21147258001129220a46a182150e06099c14981e90a1218744f680590776170a084c1090fc10d2e0a28415018205ec0bb835f0afe058423988290e0617a403e82631186044428384f284330c445d440978c161bcc3aa87250e1e1f041fd409580da105401e800f173e2af4012817f02fa11b42918f3f01823da47f9817b02ee36d44228e4b17563cac1af82e11c1202dc7dd834b0b8217441328fcf08c22ea47768599062219140008adf0ca216044148d43090617a403e82670fe20cc45618e1300d227b404a8b4303d2025c11782191c4238d471487c700b2117479987bf12820eec29a4097828a0b8444a85fd09660d2423a893a812b01a404a80970b4a167c41385fc8777278c6e587810ddd0e4602c80b509490d2e0bb817b17560d7c20a80c107fe2ea2036cb9f157a05fc0be846d007a2eb41a588bf174a2544592827f04aa0a1414684150a4603045cf8abd02f605dc0bf814517520ffc53e8311122e0d7c1fe81950c0a11cc52684af069e1f642c7880f11a21c6c4d8806d0a790e1644f86208697095420a80c102f605dc5d5835f07fe2ea217ec5790bb107be5af81ee85c71e5436a42d1900a21c20f2c13b03ca074a157c2b704210a96301810c84d33fcc29d4253848619ba102c8d30409086e46982cf040908264978a6e807b171c01e41f590f622345de41d58dba1be20d9c21d02822c74266403d975e08240128ba903662e9422c829b03ea13c43058a7104c620942ca8145007a2eb410d8a170a4211142b183eb164a000c17385f5084e2c0c4d883b1103e14aa0d9cbaf175a2d0401282090182182c14281b304ee0a44152829b175a19fc10d803d129a285c5d4852103aa17d40f8814705ce26dc29c84b9096e10640888195085620720d9cbaf175a2d040bb817b076600f45d6867f0436285c2fa82e704122ea429080250182182c142827f082a0c441298405036610bc21581950a71094e222841506221014217842b032a12d42c586530fc217ea01ecbab04a62eb410d803d12c5094e5d282bf175d00f601282090182182c5d4803d04ee0a945d6827f050a2eac1c5821b0a420c443cb842b04a6116c0a08b4104760b9c2588195175d094e5d5839106962eba01ec02517fa2ea401e8bae84170bcc23e420984122ea410585d7175e0e54000421b975200942e380c10436182c1298277054a09fc1428269175e11141ca83970182171c18885d7122e05040ca84af0aa509a606085c707fe1052129c5c701822ea40bb817b07660ffc20a421b97521b4c10480c10b8e02f41e34181830205b42ef4151955a21ba05ace1f0fba02d44a0862b02a211bc29a420792ca19e2102c79514f107d60bb820904ed07be500886d115d07464eb81ab878a0f2c5dd41a797560b8421081d080af2af43bc805682d33d4c7aa83c907a21c6a09cc7d10c4d02d61338e13174a387c51a8597069a1fd2024c8d10f4e09a201ecbab017a0e4431d82ae804b2eb45d7803d004a04e45d4849b00922e7c05a8baf027200945d4804905c62e7a05ac16916e22e945a987d914aa051422b82810169067e0bc82d082d32dc42ff4139804a00f45d68a55175e05a440b80370a0604e420a832f129a030414086ab043628c410985af07ea))))) (q (q (q (ReplayFast.packedGroup 6 0xc9408c80f913521e5c217842b03e20f443b240b5975a11840bf8963004a3da45d6803d174a2d045cf8abd1546025c6e58ff3117e2eac1c68f2b0b2e3cfc6da88451c96003c1888e09129202dc6a18b8104ce278c4f68e13146a11042418eed00b211747998d33016905fe5d6803d174a22fc5d5807d0026003445e856680db2e9433e8b410f9e2e7c3a1830f10021ff42ee87770ef60fca023c03d00222eb45d288bf17562ea416b8521173e2af47958b410b2e11847dd8fcf147628e463880251e7e36d44228e4b001e175c42a83111c123fcc05b8b8113da3bb45a78483008e19244b1896912923da416788f31a862a8c04b82671b96384c4f18a3500b211747998d330169011e01e8bad174a22fc795800f002238245a784831dda148442a846100a22e7c45e81811ed223c40bf804715d21e343c783f2808f2e945d6867d023623c445e8b1f163605042908b9f157a2d043e78a3b147231c400a8a170f2a081c03681a3008e153c404880703a607d449587c30bbd05fe4788b9f157a28e463882cf154605fc15181b283033fcc5cf8abd007a2eb45d288bf1e562d043e78fbb1f9e31c40c0867d019e1d0c18788010ffa05f20c0cff3173e2af45d68ba516823eec7e78a3b147231c416788f31546025c0128e4b1b6a211405b8b8113da00f45d68ba5117e3cac2cb8f3f173e372c00a8d4304ce278c7098a3500b211747998d33016905fe51c8b9f059e2af45d681b3142e01b20bec5dd0bb61e0441f40cf804a392c6da8845016e2e044f68ba50b2e3cfc5cf803d1b9600546a1826713c634cc7098a35072100561518b2880230144008817d03962e7c55e817d002208545d68051007a00940e68b9f157a05f40088215002a004c006802501822eb4028803d08220e3403e817f053601ec0ff80cf028a09e449485c10b7a0a3413f8ba90a422d0c0c085210fb21ed42598433032a149c215855a83030f0c4b38161059e1f6c1f085ad0a1a1e340c041cd97562c9445f8951063e2e941f286f30536051435188f312521494293804b1341072e01e8bad082a06d45d281ff053605140e5803d175a10540da8ba5004a0a6c06081ff04f209fc00a8013001a033c2de85c100fa01ec0348567175200cc18885fd0b1e16743f08899068210ac46841cb97562c943518067175200cc2fe41b58f9e22fc5a0831f11ca2eac03e87ca8303079458a417f88222eb401e8ba50f9e0c7c3e5417d80220054009800d004a03045d68051007a17445b580cf174a22fc5d589a9175105ee19f83410ef22b220bbc5bf00063d4c31b839b09ed00465d68051173e00f40128011164a22fc4a88ba5053605140bb80250182014401e8bad002222fc5d285d1019625445928095175105de351831f153a276c1f286f31252019c5d48521168617f4219803302e32af44798526812b00f405e8521012905864b4896702b723cc32040f984fe20b204dc3fd122e11cc217875d032a26aa04bc78d0bdd01260df813680232eb4028803d004a025c14d814500222dac4b183c30fb22d0402481fd026a09dc03383f507da2a02024cbab175205842eb4011804a030402880970536051401e8b9f175601a42088bad002201245d5809b02c22ea204dc097028a1f645d68b41004a014414d8bab00d2026c0fe882b00ce09dc2de8ba9028a0c4425782950bfa11e449d409b8bae2ea2024c3c3071e25a44b382cf01f207f409a813f04ee09e409985c10b7a0a3413f8ba90a42069c434842b013606541ae84af02e2075c2c7804881f32eac07c8161175103e62eb8ba8802300940608051012e2eac2e880cb002207f42eb8ba8812f2eb401e8ba51682005c5d6803d174a2d043e78b9f175601a420880c100a22ea40b083110a42175c42a821d0282025c2e8854307862394037896912ce226421e8adf00ae0b3c2398aa111ea056c0ae803301f20a2427981cb06ba12c204bc521175a00f4012884914fa245c1fe88bd08e616143ae82e7096212dc25c871b04e60a44455401796d6258c1e140118022005c18b853280db2eb433f87cf168221bc15088bd02a220043fe818080d30b845d74051975e00f40bd8bad00d22c9404b8ba90a42254445f8ba5012a05145b583e500a22ff40bf8b9f01821054188803313421f642cd86a30b1e1d8451c87df11d6285c102817707da0fc400088290e0613cc185861300d905de01e895116d60f943ca8b9f040a285c29088bf174a051401286b10c162d7414287e1067e00ec07786cd009e073412684910762203a04bc03d175a01a445f8e21174a16244a88b251e7e01440078ed9004a05f47f9817b17fa36d44228e4b1ed22ea42cc831100663bb432881b518e23f3c7dd84610a4202544d08b430b36091404b82550b7a0d2c79484830caa05e433282e905ca096429d8feb128a2314382899d123627b443e8e09016d025e5d485211f763bb40288033018205ec0bb89a91e52025a0daceed00a22ea401980c1007a2eb403488bf174a2544592817b17fa05dc290809513421f644a389a91e523eec04bcdb5108a0094060803d175a01a445f8ba508c23f3c02884151ed216244a88b251e7e003c76c817d1fe605ec7258097036a0a1413f859b0b1e0e0432884830caa05e41de8945118a1c144ce891b13da043428441b5974a05ec5fe809704a22682036c4b10966) (q (ReplayFast.packedGroup 6 0x16f4215834f0bf62eea047c5f902b501ce01e8071117e2eb2038cba900e62eb4290829b012a05140388117175610440088c27088e112402880bd0bae01a41af821500f6239c38987db08ca11ac2c1858111e6023a039cba5007a2eac2088011088e11245d48051147a175c0da8bac80e32ea42908071053602545d68145175610440088c27088e11242218051147a2e7c01e80bd0622175c034835f042a01f403d88e70e260f643ed846508d6160c2c0804b00e6023e3e28345011e18fa04ac42f0b820baa047c7e10cde078a039c14505362af40b081710f322a742ce80ab060901c65d58411174a2eb4008844708922ea40288a3d007a06d42eb4051804a01c414d803d16d603042e8814500a22ea42908f691f9e00440078415124202f41888a7d07fe350c48b8bad1e7e02a445f858903221c947f9880b04ee2d1c3588285017601840cc8f29046212842c787e1177601cc45080251c9638246da8845016e099c56189ed1c422e7c01e81b71b96278c7dd81b90882120c32a8179077a2514462870509021da477140738a7a13e45d7407180a200f45d288bf175901462e88b6b01822eac5d4841107fe0e241c68011175e11242eb401180222eba025c3751275011e7e18feb0ea60b2c2a482590b9d00e67f983bc802b2d0400b4011975a00f401c8951117e2c945d48521002a051401280c100a20a6c04a8279051a004410a87df12021ccc09984ab134204fc1798043008d00460128015053601440608bad007a004401c8951164a2ea404a827904fe032c2de85c11dda003c2cc86510a2e3fcc1888415117e38842c48521168636d44228e09016e05142308fbb1f9e28ec51c8c711e7e2e7c7258293059e242c039827f051a0c4428b8521028a0a6c5d68b9f157a23cc30e8aa30a161e04038804b0b6607ac4d087d90b1e124c3f0871b05ce2a62039ced9006609144d0887d0b1e1ccc4f687e112360cfc52d803b0caa043435b87c7137e113c38282ff0cca0ba417282590a763fac4a288c51ed21e543664039807a00445d48bab05ae10447958eed004a014400a85211686030414d8e0918e23cfc6da8b9f1c96003c28b80bd062216640348ff30e4a19440658279090617042de828d04fe00e410a811b0fbe175c699865b027e1c2c0d3813301861d0c0bd8b9f0e862af40be4039804a0a6c02880c117560b5c05e872504f209fc14680cb0622145c2908b431c12051451d8a3918e22e7c14982cf121601cc01982450072023c47d8a7702ba05642ed850b02661dec3d3813f0552175c1af857f00ee11cc347408f94722e7c16785bd0b822eac0348311082201446da8d33011e16043f08341067e1de43b9803b019d023e79585991dda3b640128e4b108a02dc0868ac313da246c4ce8033007a003c32884830a2e3fcc18880bd175610447dd8fcf18e2023c6a180b50e2601bc45c865b041d00e601e8521168600940288c7114762eac16b85170536030405e872504f20a341498a39173e0b3c0398033048a0514485827f019616f42e08f2b1dda003c2cc865109063fcc03483111c123f3c725884b1a8600e453b81590bb6142c09981e5027e18fc03d85d680733cac2cc8eed1db236d442280b704ce2b0c4f6891b133a00cc1888bab08223eec69980b5007216043f08341067e234401d842b02921e5443440c3908a02dc0868ac313da3cac2908b43028a11847dd8fcf1e7e2eb4425804b1a86091437680c30caa1f1c02c870505fe199417482e504b214ec7f58945118a3da408a83f108fe00e2067c7810a1502d67958bab08c20fc41af8f690cb611743858f33018615da039c0bd0e4a14840a2829b173e2af4479861d1546176c28581330f02079409f804b0bae01ec1074009967a0022036cf531eaa18dc1e689c103d20e12023c2d103f5005601e801108c23eec7e78c71004a3cfc5d68db5108a392c5d288bf1e56011c76c800f0a2e3fcc5d483111c1202dc5c089ed0826120c00a864912c63da44a48d4304ce384c51a844b0e76117200acb9f002a1d0c023803d00222ea40198bad174a22fc5d5806908222d043e78c7100a21a2c45e808f0cfe17bc0a3830f0eee02d43fe806d0ef201ca047c5211756104406082a3009a10c40b3808f041e0e9403f85bb0205005601e8bad174a22fc7958047001e3b640128e4b1b6a211400885171fe62ea470480b7170227b42098483062211847dd8fcf18e23cfc00a864912c625247b48d4304ce384c51a844b08ba26fc7994015807a2ea405e8bad174a22fc5d582d7117a03a45d6803d174a2d040088c710f9e22fc5d5868b008e145c7f98ba91c1200cc29080691db210447958fbb00a2050400a867f016a033c7b4869b047607c411382e7077209741e98670819f00947258db5108a02dc5c089ed001e104c24184611f9e3bb406740e989b607ea05ac03d175a2e9445f8f2b004a392c6da88450022011c28b8ff31752382405b8b8113da3b646a182671c2628d4225867f001e104c24180330a422eac2088b410f9e11847dd8fcf147628e463880c11e7e01445cf8293059e26fc799845d1ed21e5450b823b040a0b9c0a884b1121613cc36686d100fe044c0744047807a2eb45d288bf17562d040088fbb1f9e28ec51c8c71004a03040288b9f008e00340098215071a01f416788f30fe22ea405a85cb0a36) (ReplayFast.packedGroup 6 0x57e79589ce815f11ec09f80ab118a25140b9815b1e8e05e4332815f05da058c7f380af0e5d06660b1815f05c904ae40c812a83232dac08f88a8830325147a38173114a057c39782ed1fce058a097c6e904221c5441740fd82be058c17640fb9e7e056a05fc12f091a02fa07bc0fd01f603da04ac51d053e025205dc00d017505fe19a82a5007905f67f682ca82f73fb413441779fda15220b9cfeb04d1059e7e28fd482cb3b8c20b41639fe611da0b0cff305d1057e7f9845e82bb296c19c415b88a60ce20acc4830671054652d8654828b114c32a41418b5625d209fc9dd1e6904ee5928aea82732bbc5ce40898542071c044406580ca2e7a099c177175d046e3b3898481e31d3c07840cb81962eba047c08f03ed04562a5879c82132d9c08440c38b7a030a089c1fd13cd002650c8008821b2aec0f7410995aa1732081c2db03a101ce188840900e503e60c18154804b2c943e7802481e323042f840e985a6033a06fc95f13b5036e18987ba81af2504704804680c308d403040cf87120c8a066c2930029032e7e784610cca010a057c8a515ae02ba022cbab12a20112061c40f05061d1a05ecba50cee20d418740b782d624ca05ac4611f7102be314874a815728fc1a840a9827220ca04bc0971759028e1f1854c81430d7c2068404813b29845d2409b97522c84107409792c62d040f8405b80b62e92049c43110d1023e276831305ba0dbc1a24089809e181a03ac0cd0862121a039c42b07f9019623486a51779016e3f38b74808f37240238ba0809b1d5c5578ad314ad011e5cf8db50b6213d2021cbaf1f761184023403d866a18e2012cb41009900461ef882080172ebc012800b053600441408163104607fc01e893500862ea42908165175a1c9434882d705e62eac3068b25009b25445884043804a002c14d80110ba21c8a005c03d174a002c45f8bac801701cc5d58ba9007a2e943e78011175a2d045d7861700ca28e451d8043001623c44b187831636087c5d581f104761e540c383d3058e153c16489d48017010c31586371752004401e8ba500e62ebc2308fbb1e7e3bb47958fcf0b2e387c0128e4b1ed21aa47f9800b009a350c5c183031c1202dc5c089ed06022d3c241865502f2199417482e504b214ec7f58945118a1c1402c8a351c2634cc0b9400b974a2eb45d48043018219fc008803d0f9e01cc5d78bab0822087c30b8b410a420a0400582e700b6025c18885ef1332222407887150f161ddc418801900ea143c31e864900761b2c3bf849308e607242af87af155e08a42f581c480b72eac20880c100fe2e942908163011e076c0ef803706220b841a3837101260d3c559848680172ea40088ba500e62eb45d78bab082203047b480430c6e3eec5a08f3f1e561484140800b062223841b084730cfe17bc444878b0c7a1b2a005c0250d523fcc2308ba5007a3bb42908fcf0b2e387c0f08e4b1b96002c70482cd170227b41808b4f090619540bc866505d20b9412c853b1fd62514462870500b228d47098311125e2384330404380ca28f45d4801117562e943e78073175a2ebc30b8b410502058c044805b11e2258c3458a0f14ba07740218ba5168214840b186a90136023a02dc011174a1f3c5d48bad168201cc5d7808900ca28ec51e8bab0c2e3cfc290828102c603040b282d70d52016c17382f10e6a1a0c1078043013a010c5d28b4102c6045c33f809b039d0276047809715d223d4479843d042a067c0fd8473015e0504243825b03ad016e0128baf0d523fcc7b4803d174a1f3c5a0808908c23eec7768f2b0a423f3c0f08e4b00b6010c02684f30dda350c2588b830386382405b8dcb170224bc4f684891c262d3c51a848300b20422047cb41011d026e04b8ae880b72eac5d782d702ca1044290828102c60d8c04d81dd00620dfc1c1805b116a01f40fd8141025e12c40eb888309721404373409b975e2eac279820f141e12c406b868b0282192439f40898a422e940b1815f107219fc187886f0a6101965d5803d174a1f3c0398bad16820c7c472841100ca01fc3e54065807a2e9400a8ba900e62d041e180c1023216f40088165175610443e788e5175e2c1c290828102c601945d48011007a2e943e78baf0d522eac16b8165168223941e18b070c2e14840b18161043a0f8411a81fb028e19fc38982df0d06073c0e9804310de206c107406594ba026c04e8a0f011217f456581d9026204ec06f84fb00ca0d6426a80a280cb1004215835d0dce019204ecbaf1756297404d80a1141d026e5d580db11cd023e33f81ce80e72eac5d48521174a009400881630ba22dac060841113e60594424827d1352021c0a08baf0516026c18840519fe61c14462805080e328b44024061968210f41e140519f9e2ebc7dd8461084900465d7803d00a2004451e8071175201cc5d28bad12a20f0c14d8145017a22446a184470892175c5cf8443184e148459286a3095a0b9c1f289db011e0c7c379823100ce2a742788ff31f9e36d420a8fbb007a003c0128e4b108a099c28489ed1db2104c030859905e2098c5d682e70b123cfc5d2829b1c4211842908095062200cc31f8245013a090c11e8e090d6e1f1c77084170c22195405485871a66109c4d889d9069a25043ac844f0e0a0bfc33282e905ca096429d8feb128a29447a38a051e6902a6188894f0802))) (q (ReplayFast.packedGroup 6 0x38845d28f3f1dda194454a81350bc6214c72589ed1236267438282ff007208fc528408d80162e845d680f5082228ec5cf822d157a2dac3a187410f2a0124475854f16122cdc5de84690f660f6c04085dd0a161ffc01d808d0dc6038209ac895062200cc0ef863f0a4627bc2e44103806613cc1888895095e077c31f84a90a22040a033c311174a2254257863f0972019a096c13503f504a65d2813d0182001c14786b1047a0dec3eb826316321c3c4618b1f07ad043e5d2800b17422e7c5d78033048a003c2cc8eed0ca23b647dd8db5108a2d2c6e480111c423cfc2d8863710a6392c4f68b271236170c0a8873908f61c1417f803914a2035c7a3404b974a2ea404a8bad00162e845cf874301820c9428a810f174a2eb4025815503dd012e0058bad174204a407a8ba9175a030408c800b1742012c3ec8049002d012e5d28baf1752012a094cba9175a2e940478baf03c9043e48b80b5040211545248bab12a22c940008abd039a1b140e0896f0b6a0e5c1ca818304e208bc2718baf09d6065428c885705ce0d741d985f902ad02d65d480c1064a245c5d28095175a002c5d08b9f0e86046405a8abd039a043c37981ff1632039c5d5864d164a282c504870f0ad61ccc5d78b3d088611a411a819f028e25cc22b84b70972060c38d848a821f2eb40058ba1173e02d455e81cd0b7e03045d48119064a3da47768ba51b6a21145a58dc900223cfc0e287430b6209345d58f290c9a2c941d8841b141628242da8d330c0a1d3c5aa8473164e190c09b8d4305ea0014004823506022d3c7258a9503d6292c3568705118a14bc5d78443021e3f3c71084bd0e1614fc4e98fbb03b1043e28c880f166e25cc234819f15a615ac1ed87f70bb9039e0fe81ff018204641928917012a002c5d083a907120d7c0c18129175e110c0fc80e70fb2163c38d848b005e2db410140e788860c940fc812d0822145406081df036201fc13f810f01cd09360608325122e02541d480bb0712060c5d78443025a07e41178bbb0b1e06c604a8195088603dc25781b1028604a41af422f84fe267a07bcbbb048e0f3c07b40b59ed22ea44908d43045e3b64776800b173e36d44228b4b1b9200445d085b113c60bd448d800f175216643288bad018204647e78e21174a3cfc5d58f290b1208d454a899d1c961c140f588c50e7214bc4e78f47114a20ec05a83090c4e28147048768845f030419282c101d203e45d741ef80162e8407a82bf175d05565d28ba9000310541008515064a03045d781ed045e04fc0aa839700021c0c0c141e9908e263a07acb9f17562c940f74049973e2af45d68a170e820a4c07a867b0091012e16b84430a2a0c9403484ed01f2012c03d81de83cb3eec5d280330c9e09145d68bab0b123cfc7768599001e19447948a951db23f3c0058b9f1b6a21145a58dc9002238845d088531c9607944f687c70e7207844e782ff1e8e29444a280cb060e189c50281e91281023e20a80c102321454192806901d220345d7844301f20e3403b807b04c6161c04784f3027a230a125c285083d090e146886504e500e67e78baf1f76118401c423f9e8e273c39c823f0f8d090643f86a70d1900e64a28038847f382435e4239810609ba11ac7d716da168c42d8a1c829f2d043e7867f029d08c650487ac83a307444b7864c835b190c0dc41078692041c0718abf09e6083c60a82dd099e25ec1d681ac827f171407c40d7827e035c502422f8b2a111444a856903bd019e50a806684531b5c15741ed91da0b5431740438cca2514021405f9f9e118402f41a3933a077207dc47b01f606e40d141b1895e146409e8a8a835710841258241140e091443c86eb035610b209cc0810271007e01b8421175e027c1a3801f00fe069c08780ec813f2ebc1708347069204c40d881ed013e12543f0421f96f2083210cce211a6600f46e485c303d6210c6ac8d570d2e1b84124878684132e943e786e9013a2eb2103c42909fe16e417e4205806e0a040b5816f131107de5d087a30c1107d62f1878683df2af40e681d083d738845d28dc9173e36d40e589e30de907460e88baa83d3382402341e59c42382435e41e3973e1c0447b41e19e52112c39c8f29065616a20eec0fb139e07720efc895157d077605581a283b3273c0ec41db9dda1ce20e3c1c706f907667a38945114a032a0e3c1c70e42270a0ebc7751205053e0a9814f0296222409741d39682061a0e8c9ff0cbd073e39685f70c9507363398b9e80cb2e943e78bad017a2e7c444867f142e02740c3843f106220dc14b87630c62187c2f586df056e019462182a68397128c6e48ba1173e36d42d889e3138504566a189e31a661da439b8af3022a25020e4c3550619071e6a182670fd904566a185350f6e04520becdb5108a2e7c38281b91ea63d5431b8739138e11bc10441778ca2190a0b3c7d9078502d6335816702fa0bb412c81771fce02d41b641c587be0bda0bfc17f07bd03563a880d4816f02dc37f41c39e7e06da0dcc705015616240af41b7827e02ac7a380d0836b0b84281833b0d0106660bc81988367094c11c41a382f2231402f40af940a02ba0cfc4cb174105862a2862280bf25141b2816102e6017a01ac035140e0f9c12241998e0a19944628161128a05cc24e41819ed2231479f818082f725143978fe70cd605ec0cc41639e8e) (q (ReplayFast.packedGroup 6 0x4642cc8ba5012a3f3c79f82e1049602ec16b809b10f203e40578ed908a2002c5cf8db5108a2d2c6e48011174216c44f182f508262eb400484610b323f3c79f87d716da00bc58c831f1a662c7c776891b01f61ce418a8a8f009502be72587c7080e382429a89410a8a02ba041cbab1e52162411a8a951c9605e40f5844b0e0a231405a803880970aac5898922805b045c170809b0b32105404a889d005a1d9c51e8a510246058a016cbbb0b1e03dc081401d80762bea00dcbad00162e845cf801d157a07342df8ba50036012c7e78db5108a2d2c6e480111c423cfc5d481c50b622ba42918ad315aa3bb45d782bf08c22634022844516862eac79480f509d2282c504870b1ed234cc2948b2705ea270c1808b4f152a3eec0bc8665005a0284725402d9ed238843e380590e0a23144a2817301fa3f9c016872e803b006c5d28595003a2eac5d685891e523b642288ba90b32012c7e7800b173e36d44228b4b1b92004479f8ba10e8616c45d78461088a04d4315808300162e845d68ba517522e7c3a1804b0036165400e8bab175e111409a85e308c216247948f3f00162e7c6da884516962e842d888531c96372459385c31db2114400889ed08262a547dd8ba90b323f3c7108eed1236267438282ff0cca1ce44e78f4714a225140b980fd1fce1cbc1838627140a1cac4a040839ed224846a189e305ea104c54a8fbb02f21994039ceed1a660c540f08739139e0602010c4611f9e3da476c845100162e7c6da8845169637240088ba10b6224846a189e305ea104c54a81790cca166472581eb08961c140c081db139d00765d2801b057e2eba00dc04b00162e7c6da8845169637240088f3f175a07145d085b101063da40108abd039a16fc77680f30096020c0108baf173e002c5d08abd039a3da40608ba90e8610441ff838d019228f42248aa1114e2db46a18e4b0c86038400d801d0e1601ca070cba500162e845cf8abd039a09247768db5108a2d2c6e480111c9627b40f58a4b090a2d3c4f18bad0b7e3cfc5d485b101c103260648ba9062103ce7948b2705ea0c045a78a951f7605e401c88c50e0a01642e180a11c9503867dd8e4b1dda38842cc815102f200e4462870508f6274c4a08e090a6901464ce80508193012c0418021175e2e7c0058ba11dda2ba42918abd039a3da45d680c1175204646da8845169637240088ba5038a16c403a84871a86278c17a8301169e028472581eb01c21f640648fbb149611cc5d685bf1e7e0d3c4078f010762054479580ee8193293425e80c881df05e402c805081c32e9444a80c989d2283403940a1805e2db439440739f762e7c6da88451696372400881c5174216c44f182f506022d3c7768bad0b7e388479f81eb149605440bc8039118a1c1423d832d13a500b64528f47139e274c29f89211a8500860418f69175a03045d4811900962e9404a800b173e36d44228b4b1b92004479f8ba10e8616c476c8599062224840078d430012278c17a8413014202ec0348baf0496026c0108691147a0c74079852d09a62b4c7768fbb16da046c48d8e4b02a207ac0bc8739007211ec0d688c48043012c5d680c1175204640418f6912420c4420a83fd014201a44068baf04960ffc1c48ba5012a00843928811005a0d4c1a78355149a179c08884f304a22d12010c00b173e2e840418ba9018210541ff807306222eb408c804b174a02543a180bb00d20e245d7824b013600843ec858f17761ac43eb802f16da2c2a050ced9001e002c5cf8db5108a2d2c6e48011174216c46a189e305ea104c79f8bad17563ca42c48235152a392c0f5844b0e0a231429780388043092c5d28095026a008403f806701ee050c13f8812813713e45494083975a03045d481190096002c5d08b9f0e862dac0418abd0e322ba42628ad315aa0232041c00b17422e7c3a1804b175e2dac5d28ba90066105418880e105ae020c3928213102200b418e836f09ba134c55185270a460a4c08784f303be29343ec82e70191020e1888bad00162e845cf8743175e00cc5b58ba501820b5c0348083147a1124269801711b60c741a087d903f602841a783550c2a01ec04d4083975a002c5d08b9f175e092c1888033018204645d2809501060034009838d00ee01ec05082630b0e13cc21588530d62040c2c78bf70b42230a041cba5175e01a412582d7062200cc04a80c10106141418e85c9068207ec1b983710286019c2c787e1021e08e41174083973e2e945d6800b17421d0c5d7806904960b5c188841500662dac0608119012a2a8c293852315a628e451d8b43021e18fc27981df027a1f642c781290fc204b45d7824b05ae0c4420a80c1023202540058ba10fc220441a181fb0076020c02087df01dd04b6408812c81c3003c5d483110b322eb40058ba1173e1d0c0258baf00663b647dd8b6b018204646da8845169637240088ba51e7e2eac794858901c22eac5d685891e52003c5d485991db2002c5d08b9f00963eec5b58db5108a2d2c6e480111e7e16c43ec8b531c9627b42098a951dda246c4ce870505fe00e45288f47139e1ce459385c281c3038451e84d3145e25b42e48e4b1dda09144f6865112362a544ce870505fe00e45288f47139e1ce435b87c681c32eb45d48bab0b123ca400785991db2002c5d08b9f0e86012c7dd8baf1b6a21145a58dc90022) (ReplayFast.packedGroup 6 0x1a45d48baf062202545d58411001a088c0058ba1173e1d0c06082d70496014428284dd063a0d0401d8725034e268c1478b5c80ab2af40058ba10e862dac27e84c5052623ac2634051862210445cf800b1742088c3a180c103c60ae401d828d120e2b1c31f404b86220304074808f058203e45d74049912a185451e8ae480372e7c55e86f0801b01245d6800d1756006c45f8ba900162e840608415062224844a783fd073211cc5d6867f11122e7c5a08009117619d40df83b1135e26cc318816d0d96075457d4049801a2eac00d800b173e2e843a185b7175a2dac04b88a9076223ec34f862c801b03045d480491492006c4248b9f001a002c5d0804b1b9236d44228b4b12422e7c7b481c507be16c46da8d4313c605040288473090e0c42028cd43175a19fc4448fbb173e3bb445f8f2b16821f3c55e81cd0b7e165c79f85b11b6a17540df8175026e288c59581970e2e1e245748d3311de01544718a671c960c045a787c7152a03ba024cbad12c601245cf804b157a006c5d6800b17422ebc15f8b41030e04dc05e87ce8093012c5d6800b1742006c5d480c1002a2d0408c804880971044006801b0b2e2eb45d4800b17422e7c0608ed90b320c44228805117520c44208800d00362eb45cf80c100162e84025838b05b21e5c08f8473175e0afc222857d05c22d042f7871710ea1c5c5d6867f1112047c084874302ea08ec0f889f50d3627dc10681bb153e149c56987891576019402b40519ed2292403a884914fa22fc45e80691112002458f8baf0496026c0098fbb1b922e7c6da884516960f7c5d085b11a86278c0a08f2b1e7e3bb470486510ea22a54533817912360142032c6cb07621b742a6404b80362eb40608ba902321f3c3bf8b1f00162e845cf801514722dac51d8241062200345d7806901363eec45f8f2b168204246da8dc9111219fc0e98795164e3bb40328f3f1db211447258dc9173e36d44228b4b07be2e842d8814113da104c2cc891b133a05641258bad012a004c704870501aa012a032c0bd061e084440186b50435012e17f87390e8a017a009cba10e8616fc08d8ad303ed00360058ba1173e003455e81cd17520c9400d8bad0182012c5d680c11752046400d8b41002600340058ba1173e1d0c524810903de08b4032404b975619341d885b508e619fc45d401380162e845cf800d157a07345d4832500362eb406088bf168204645d5841100262ea400d8bad018204645a0800b17420034024801480270ff423988890cfe06fc10480e7049900365d4801b175a012c0068415064a03040058ba114920b645b5811f063616dc454400d97562ebc20a83250182002c5d081ed027e00340098215072e0f1c06381908097105406088bf0f9e04645d5877f00d2033c2c28333175e01bc1c680f8803b05340938311082a002c5d085c906de141400e833e805b22947a389cf0b31006e00d802d11ea23bc478800b17422e7c55e81cd022e2e945d68ba90e86030408c88eb009616545248bab0c9a2c941d8841b121e282c50486c50e9e15645d7829311e60f8437d8009028e066c2f082a7095e21ac3fd8469097e08aa025c01b005a23bc47a88eb175a03045d4811900162e845cf8abd039a1d0c58c804b003600b447880b511de23d4475800b17422e7c3a180731c96219411b802f11c625c41f086fb03ad01ce7dd801b005a3bb40058b9f1b6a21145a58dc900222e842d888f11752045c03a8d4313c60bd40f58a4b038a0c045a780b5175a3da455e81cd0b7e38845d28f3f0b3205440bc8039118a1c1423d89d31c120452025cbab0c9a2c944878a0b14121c3c3628b3d11e611a437d85e0805b3b642288ba90b32105400d81171f9e002c5cf8db5108a2d2c6e48011174a3cfc5d68ba10b622ebc230802d00020afc4c68f2915f2012c7b480d91a8628344f182f508262a547dd81790cca01ca025cba5057e2eac5928207088a165410080c10232045c04a8b6b11f623e4475804b14760f840418b17028e25cc07f81010976019a041c207088a1054060821d14760f8458b8973097206543f0842b1022233a025c8fb11f22e9415f821f175500b65d78bad01822ea408c8ed908a2105400d811700162e7c6da8845169637240088f3f174216c47dd804b175a03045d4811900362dac47d88f913be27d447580831db211445d4859900363bb43288fbb175e105408b800b173e36d44228b4b1b9200447108ba51e7e2eb45d082d7011e00b43928e0910221af45038a671236011c520873908f606b40ad82ff007206dc502894110a6392a016c00b173e2e844298ba9175a2e9400d8baf011e045c170809b04963b6422885991dda19447dd8033082a02540058b9f1b6a21145a58dc90022388479f80c11c961ac44f6891b015e10c411987eb035605a470481510d7a1f1c39c847b035a0bfc01c802d14a20dc40858f47073e057a057c01b1dda3b640058b9f1b6a21145a58dc9002227b448d8ba9175a2e945d7808f049611442cc86511f763cfc6a181eb0e7211ec0d6815b05fe00e40db8a05005a38840058ba1173e16c46da8dc9023a34cc29f408397562c944bc898f0cc60ca44cd85ec80973da406c8d4313c60bd420980831db211440058b9f1b6a21145a58dc900222e842d8841501b2350c4f182f5082638840e580c1122e3da47dd8461175a)))) (q (q (ReplayFast.packedGroup 6 0x2db43fc8a3b1472238c04c407b8aae2eba016c41107fe0e344d48727114e00ac0c983fd009e11cc33f86cb037e00b203bc503003d01d65d2810916d62c7c3e788890f2a02742a7870710062b4c55784c705f5014e51c8bab164a03040058ba1065e014c14c83b10c9a00ec3a7841b0e19014e51c875710b6186c1c94017975627fc59285f9147222b400b8997166501365d48001050203040058ba108222ebc0618077175e03045d48bad023200040058ba116d61aa402987d7009a2c6403a407787fe0e241c6881909161d5c5b680950d520c8417c83fd0056064c1ae835501421eac07283a3073a0e9c088830d093e134c59a40758fae1d5c5b58009110a1f3435082bd0a9e2102029c2d702261aa404a80c308220a0406088d715fa1d6c40c835f0e4a01ec03b807d04ea089410b86bb00a608840718111031a062425785e514ca083c2918a9080e72eb402b807317562c945d48a6900020a0420a803701821c343a7800b174201fc490807516da2324466888510b6246203acbab164a2ea453480010502105401b80c10e1a1d3c1d88003136e01d446b8afd175e140c333850f00ba13cc40c869105aa029c26889c880ff00041408415006e03040398bab0e1a2c945348b6b07ba0f9445681bc80eb00041408415006e03045d5870d164a2ea453483ff175a2dac1ee892d07ca22b43ca407397520c440008037082a0a04060807307120e3440c8baf0186140c04a850f013d01ce0608ba90622000401b841505021014217850f06b62ebc061850305ae206404f405780e6000401b841517520a04060800b1742015c3ab8b6d00ca19245d781b5175623244668a3d0fb2036c287813480af000406088d700ae2ebc40b881900ba0fe2039cba500de2eac45f8bac80df00045d48617175d01965d48311000200dc20a8281018210145d68baf0232143c0da833f006613cc5d5834f06a628bc5264057800203045d48311006e105414083ff080a2dac02a8bab164a143c5d7833f0a0600cc27985af069e0d4c5268615147a1a8a02acba90002185c5d7404b922600643f18aca8073159405b402d878203aa006ca95033100060068001175a0086005814f174100060168ba5173e0034000800b17421e7c00d8743050e03045d48bad0232030420a892b124e04e427082bf175d00060078ed9005a3f3c0058b9f1b6a21145a58dc9002238845d28ba1001a1e7c11187430b622eb479f800100722eac7948b250dca16245d485990622015414e8d4313c63bb417a817712362a544ce8705175e118402585050b923eec31f870b05fe015c01d89a310ca34cc7258021062a14fc5b58a0502c218a43138a51060e05ea02bc3110b92081c2228ba5051e02545d584150b2a0804060833d067e0b0c1b983710fc20bbc033819512aa091c0a381430e120ecc044819d049e179a02acba906222eb45d2802d000200e45d585891e523cfc20a859504020034111800b17422e7c3a180c116ba0ae44d18baf1f76141401d8445040e0cfc2e4837306e2019c0a18055174a2ea40068223082a002c5d08b9f0e860304016820116ba268c01d8311175e0cfc1a4837106e60ae42828207012a165442985af0d5e1ac438d837b05de065455a4055804215841e383550b5e095c2f34039857e2eba000cba5005a00045d4402d80aa002c5cf8ba1001a1e7c3a180c1175a00e41438711003621b4435802d00872544592883f1256249c15d87e9132100b60058b9f1b6a21145a5800d174200e42b78e4b090a372400889ed0b6234cc59385c308821e7c00d861d01822e943a1828709161c4402a8baf175a16244a88f3f164a3f3c71082231752193c385802d030a1bcc39287330ad6115c0a3819e805b1fac6a1853f1dda05944e9814500863da41268f290d5a1c14462852f1f76251401680ca8087254459288f113fe2dac50b89f907ca1a6c3ca898f052617e445687f3002e265c4c8403980aa2eb42c489511e7e002c5cf8db5108a2d2c6e48011174216c476c800f1752166402180571ed224846a1823513c6392c17a85c30826101c0a88eed0e7211ec38288c50a5e00e202bcba9001a088c0218baf0622012c28285c9021e18fa025c311082a2e7c0058ba104461d0c06081e3057200ec14687b9067d010e5d48599001e105476c8055175a16244a88f3f1f9e002c5cf8db5108a2d2c6e48011174a2e842d8804b1e5201945d28ba9175a012c7948599001e3b6402a858912a23cfc7e7800b173e36d44228b4b1b920044710800d174202e411185b11dda194454a8057053a2ebc6a184610c9e08d44f1870b1c9634cc17a85c30a7e246c3568fbb02c218943828f4701a20bfc70482ad008501967b48b551a8608d44f18e4b05ea170c209844b152a1c14462852f1dda1ce44e78f47114a20ec065405796d614545928ba500162e845cf800d0f3e1d0c02b8a7514f616343518baf0066110c2b18147033d015e20a8b9f001a002c5d082230e8603040f182b900760a34121850f09ae139a02acbab08223cac0058b9f1b6a21145a58dc9002238845d28ba1001a1e7c05c82230e8616c40608bad1e7e015c2b782870036392c24583310272187424289ed164e01fc03e8e090b86034c0238441128205944ce8159175201540c182d7175d015677689d3037201547b488c50a5e00e202bcbab174a) (q (ReplayFast.packedGroup 6 0x2e845d78dc9173e36d44228b4b07be16c40078ed90b96174406085bf17520c4400c8fbb004210c444c88bd005a00041f887d50992025a016cf69164e3cfc2df8f2b028227b42098a9502f2017c46287050896382406a4021800217442e38fbb175e2eac5cf8069001637246da884516960f7c5d085b11e56003c20a8ed90b96350c4f1814113da104c010867f0f9e047c1f889630f06033409d869b044d00867b48f3f152a05e402f88c50e0a112c70480d480332ea41888bab00d2105440685bf174a0924002cb9f175e3eec76c80010b8e003c0058db5108a2d2c6e4801113da104c7108599174216c479585cb1c121af43e3844b0cae2c9c002400d9db200042e3800f00162e7c6da88451696372400889ed082638842cc8ba10b623cac2e589e303d6112c32b8fbb000b3cac76c85d11dda382439c8535139e25040558a0505fe070c02f400397560ec4108874f000a0e941c340018042000c0168ba50f922eb45d78367001a00645d68003005a2e94000838b17560cbc0a380dd0766084c52f402d80020a040068019072a0e5c40c80c1040209ec14f822f07162eac5d6802100162e840018757175216540168a55175e02c4222832105f2245c0158193032a013c257814709b21fbc2918a4d06ba16d401880450f3e1ea2018cba10af61ec40d7402d80020a0400680c117522ebc4c6802280332ea4060801907fe105200cc019175600b44a68bac805b2eb400c8bab00022ea4001802d174a2ebc52a82810182008c1198223175a00c45a0402d80322eac00680031752000414080c1175e26340118a551759008e035802880332eb400c8ba9001a0304524896280332ea45d782d7001a1114000857d0162008c00180c11492002c5d08ba508220a0401686d30ae62eb43ec85910b16294c01880191226012c51584fb0dd60484095872680631a8418c402d801a008c5d280c11752292420880210006002c5d0879711362eb423980ad14a62d04350843a8047003415f8bae8043000c00588851741000e5d68003004600c40108ba4804700345d48001175600b4011400381820034000828100722eb40268bad01822ea40068001050200e40058ba104022bf404882750d620a7c0168bab164a01540e88003175e010c02483fe80ab00045d4800d005a2eac59280c10502080413a829f0d62046401c8415006e0c443868baf0162205c019833f0a061f84158836f0ae227ac078857512aa1c0c10789b708c61072026cba500460132018c22301820034000828100722ea41008afd012200b413a86b1053e2ebc02b80550182002c5d0800d04021acc5928ba900020a045b589ff008624b4018869f0d361bdc1498445024a17e42d6881505ce148c38684191499015602a83fe80af205c01487030561015620580b100922ce420c857505de16840f9885e809b2ea4060800b1742105411983ff0b6e0642011cbad174a03045d4800d175629245d784450002008c3e7811916821f8c208800b174202f41408039111217bc33f81d3012e02740a3812f077e20e400184f3041e2b2c25781310bca15540c589f28093102c05882010182165422284190db216840ef84b50e060bcc17c404381820804359811916d6285c4da869f0d360a4c2ca8b39088a16b429181df0e060c8410582f8805b0304140848b040900a620a8037062225f2006c0c117522eb408c800b174200340008281029e2e9401687570fae2db40148baf0d5201240268bab143a0cbc1f28a3910b60a6434a886310ce010a024cba906220192016c00b174200345d6814f174a03045d4811900020a042458afd02d600b402488f1135201d2024c02d022e0004060800d05022ea41118415006e01242878348805b10540058ba1001a2eb40a780c100022ea45d28119005a015400b82230502122c5d783ff02d60a0406080370cce143c02e83491032029450f401797562dac00b83e503790156006800101822ea41118281082a00dc18880490a1e0d22024c33f175d00b60268054801b015c5d680291c9603045d48bad02323cfc02b811700020a040058dc9174201bc47888ef11ea3bb47b488eb001a2eb40608ba90232015c03788f10002235c57e816b135201d2006cba51c3e016c2cb88bf0efe2d044448fcf11e62eac7958585042a1bf41c48599175e3eec40c82b10d521184704803d02fe00b40428087031e2b0c35e81330ca227b43e3800c80532ebc0608ba902322db40058ba10eae045c03e806511de23d403f8c6111e22ea404a8001175e044c35481170502030420886fd112602ec1c4853301862064015802903261eac075850f06ba0d541d1839d074e0444186849f041e28f40b3804880ff24f45d5406580162e845d480010502030440b861700ca105401b8503112e199c5d5850f018a017411a88191295003602c800c80eb243403a407b975608c40e740758502030420a803712220aca037cbad00de105402b80c100022ea45d6803700e60ffc46b8baf102e206402e83f880df2e940378b7e80e723ec47c88eb175e06d40f48baa80af2eb40398ba90182046403e800100e62e9445f8bab01822ea408c87cf0efe002c5d08b4108220a0403d800100e62e940608ba902321f3c3bf8baf00ae002c5d08015147228ec354807480f70ffc1c4838d10320ac457a802d010a021c03d407d974a) (ReplayFast.packedGroup 6 0x3eec79f8fcf018237245cf8db50b622af4422892f1dda13140e683df0ca2004c32489631ed2024c7048d43158600644f18e4b13da035402c8a4b03ba05744e9817900be2314382806d004216fa009cba90b3200042e3800f0b96002c5d08005173e3bb43288abd039a17442628bad175e3cac7dd8f3f002a15445738a950046002c5d08ad31e563cfc5d485990002171c00785cb000a2e7c7768651157a07345d680150aa22b9c54a85d1098a3eec5d780191c96004c7b4817900be231400e87048047108c7b4817900be231438280050002172c0058ba10032392c00e4021829e388200ec00b17422e7c6e48db5108a16c449783df1dda3cac593814113da016470480d4802723c400940159752166400085c7001e172c0058ba1000a2e7c77686510ba22af42628f2b0032392c00e800b17422b4c5d485990002171c00785cb000a3bb43288f2b0ba2008447889151ed234cc00a4021801637246da884517422e7c2d8892f07be350c4f1814113da00042e38bad00122ea42cc800f0b96001477686510ba22af42628f2b175e11847dd8f3f1f9e34cc0098f69002a24ac30e88eb1632382406a8a4b01f6274c28f8a8f0556248c2af83db0c1d007641f842300363da469987a5002900665cf8abd014208dc43289150872238a00acdc91b6a21145d08b9f0b6224bc1ef8d4313c605044f68bad00122af40e68eed1f762ebc79f801b03c61e842df8a9502f2017c462870500b207ac4c588bd0556157a009c001173e2af42e585d100162e842938a3b175a002426280c10e821e54046829311d62c24143855c801b2ebc07180e5076e0ed4088849e800b00042e380050026003445f8bac802725445d6400d975200340058ba1002a1d0c0098bae802b00545d4800d175e004e1408415018200dc0008ba5002607fc2878037082a0c4419f8503174a0a042e085bd00520064098858f13c2069200ccba5069204f40d4825f036500565d280050002171c776800b174208d45d78fbb17520c440068503164a0a0420a80c1006e1c3430b80f113d60b0c27081e7067e0dc41b985c91c9617042de8bad1e7e20f44d989b10ec6005451e8a39003228e451e8ba9062200342818005164a0a0420a80c1006e1c3430b80f11362002c5d089eb058620f43b1833f06ee148c0118897017e088c25e813d07620f04020863111d618642f54019833e051c00c800d1752185c79485990002171c0078651000a162454a800b1742002401b841506222e9401a8e211db2172c2e88dc911d618cc27286f9154601cc7b4817900be2314382899d123627b443e8e09059900663998895095e019c014811104b6018a00ac00d17522e9400280010ba2171c776800b174208d45d786171e52166400786511e7e2eb42c48a950622140c5928281082a030401b870d01e226cc7dd89eb058613840f38e4b1db217042de85cb063e251c35186f31326266c00a801915a62ac45534019974200242c48dc91a86128c00889ed1236267438282ff00be23147b4810d13ca0f543d988970dc61b3a00ac037082a0c4419f83730a06172440b8ba5050203043c2829d05f20de4463808b15c200a403c80ec8027140c40b80370502105406080711032031459a400d975a3cfc5d48599001637246da884517422e7c2d8892f000a00042e885c7004a00444a88589001e3b642e582351c9627b42098baf001a3bb448d815100262ea42cc8ed90002171c007800b1b9236d44228ba1173e16c449780050ba200940088951046a392c4f684130b123bb448d8151175e00cc1888ba50b8216f42e5806901363eec0d58ed91b9236d44228ba1173e16c4497801113da3bb448d85991c422c9c2e1873908f61c1417f805f14a2035c7a340139e521624422892f004a00444f6891b133a1c147dd82ff164e017c2e189d0801b3cfc5d48005175e00042e38b9f0b1216640058dc91b6a21145d085b1125e1744012801112a208d472589ed1db2350c0f584071dda1ce423d8705001e104c0a885cb1f760bfc02f81b7140a002c5d080010b8e25445cf82351c9617440128e21174a36d46e48e090229001e7108ba500162e7c6da8dc91c120452002c00517562ea430b8bae800b2eb40058dc9173e36d44228b4b07be2e842d880010b8e00147258b27028208dc34e85d1005e169c4298f69110a1f5c5d78bab00d23cac00784151db217042de85cb00120c7c7dd8b1f1e7e2ea47768599101a026c328806105ea246c4ce815902f2017c462870515ce052c0094005975e11840058dc9173e36d44228b4b07be00042e38ba10e8616c4795800f1db23f3c2e585d1175a0024006814b029a190c31887a3164e00140a0888913da07dc3038eed08263eec56987171236001c33f87cf142e258c00a8783163228e458f822905c5001e7b481a30e72382406a40059db200042e3800f00162e7c6da88451696372400889ed082638845d28bad001a05345d78ba9003a227c5d580690622026c32181271742002479585c10b7a172c2e880051f763d4c7aa89810ece38244e289bd1e7e2eec35e80070f8e1be42258afb02b23bb401d873902fa02cc4e782ff022a3d1c054805e801b2ebc0008bab00d2002c5d084150b8216f40608019044602e40a78ba906220144406850515ce1f141a0800d0c7e069c6a1827f0209006600085c70016))) (q (q (ReplayFast.packedGroup 5 0x23541ed8607086e009c16240039b6e2c9c2e18af10e421cb40014019802a392c008800b174200042e38bad001e34cc01e8007117e38846e48d43003200547258011175a00042e3800f117e002c5d0800705022e9406085b1082a086200ccdb7164e071a00ac0010b8e002c5d08dc90ba2172c0028bad1e7e003c004800d007a254400b8f69002628e451e8b250c0a001c14088bf174a0f945d78ba901821d5c136826b04c21f5c11a832f16a622141c988e30e6623cc14c86330d2a2254029803b10c6219c0a981a1035e1fa42918ad3132a1d3c5a184350c0e0ebc50984c30d9100460058dc9000217442e385cb000a2eb479f800f001a00f44a880171ed222fc0088f29066a16247dd8baf090a27b42208a9502f2017c46287051dda0162009c8bf0022254459286051e520cd41f285891f762ebc06f8a1d0786004c4798e4b166e36dc293848513da2c9c55c8eed169e2a540bc805f118a1c1402c85c30e4201ea006c007018200042de85c10822003c1408015147a003401b4015975a00042e3800f00162ea45d085d10b9600145d7800712a20f942e085bd01be004c47984ef002a2eb400085c7001e25442e883c3000a001c14080c112a20f9459289ff037a17e44568997132202043334015802a10441408baf01820c9c015816f07421eac006803f166a0ed41d68c2708060bc40e44015975200042e38bad175e0b5c208800f117e2e94089828106ae00da003c00b174200042e885c70b9600140078bad12a20f945cf88bf1b9236d442285b1125e004411a8e4b13da213415a8b4f0e862af426281bd1ed207347768e21174a2ebc2308fbb1e7e2ea47e78b270b86292c003859901f6274c2a882491282382402340078002171c2e5800b174200145cf8eed175a003c45f8dc91b6a21142d8892f0022254411a8e4b13da2c9c2e18a4b0ba20f9442682b5169e1d0c55e84c5037a3da45d784611f763cfc5d48fcf0b3203ec00389d28027037c0b8400f801e00dc002800b17422e7c007803b00361e7c3d280130002172c2e8800b17422e7c3a18abd098a2eb400488f112c6023456640139ed200042e585c70e86174455e84c50026392c6e48db5108a16c449781c507be2eb43d185bf1dda3cac7dd8baf1e7e2c9c0a089ed056a2d3c54a817900be231438280591c120352007c0c1000216f42e08ba900162e84007875b0e862e7c1408bab175e0c4403b4013973e2af4017823710ca238c37d83ef12061dd4238400f97522eac0008baf05ae10442e085bd01820c4400782810a06007c0b5816f06ad003e5d485990002171c0078f2b1756002c5d085d10b9600145d68baf08c2) (ReplayFast.packedGroup 2 0x2c943a18abd0a6e006c5d6800f1e7e00042e38951000a002c5d085d1001a005c7b485cb175e22fc01e80151c96372400c80110012004c51e8007050238845d28b25175203043ec8895082a00dc0fa870d020d006e38787df11d623cc17d86330c3a052456986c10d7e1ae42fa85d5037e0b1c4d989af0146)) (q (ReplayFast.packedGroup 1 0x1c140800d007a181400a8e4b0022006400180190002171c0058ba11b9217442e58005175a3cfc0078009001a00f44a880171ed2004c51c83e5117e) (ReplayFast.packedGroup 0 0xba3173a2eb400085c7001e22fc4a88b25000a03040058dc91742))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8085000004000000000009000000000000080084020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8085000004000000000009000000000000080084020000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8085000004000000000009000000000000080084020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 86, 91, 103, 156, 159, 206, 228, 230, 235, 243] 0x8085000004000000000009000000000000080084020000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
