import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa334628c3)) (.fork (leaf 0xba1542681d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023c4778e9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021f43a86d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c4578ad) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61ac3184b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622a453889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a228448889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb4561234)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d633c658c3)) (.fork (leaf 0xe61ac31843) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227448821) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762cc49833) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x103145) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722644b889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc4d82302)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [93, 73, 25] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a232463889)) (.fork (leaf 0x1be17c2d81f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c4c859)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x20238440861)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10413f) (leaf 0x73066)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b846))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xbd5732e4)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be344678c7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1a233c668cb)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc33857) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb214424809) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x121812)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca35462845)) (.fork (leaf 0xc217c2b84f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c457831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b42682d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x87)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239454869)) (.fork (leaf 0x1a626c49883) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xb8569236)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3746684d)) (.fork (leaf 0xd219c31847) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11518d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1722dc5a8b3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1aa34c62855)) (.fork (leaf 0xea1cc2a835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xba1540e815)) (.fork (leaf 0x15a2944682d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc8589310)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d236464889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b23544c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc598a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233448851)) (.fork (leaf 0x1021c434831) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec5588b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc157b2f4)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de33c6584f)) (.fork (leaf 0x104169) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1161a5) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1f63cc758e3)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x131832))) (.fork (.fork (leaf 0xb613425843) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de3ac678af)) (.fork (leaf 0x1422744681d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x122894)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca334648c5)) (.fork (leaf 0x10215d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4b88f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee35c63857)) (.fork (leaf 0x12622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde19c27847)) (.fork (leaf 0x1822c4578a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21b43582d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c460881)) (.fork (leaf 0x1722a452889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a472869)) (.fork (leaf 0x16625449883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb6565234)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3346584d)) (.fork (leaf 0x107163) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15629451883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2744680d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3945a8a5)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1151d3)) (.fork (leaf 0xf21d439855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622b44682d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22644a889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc6d8623e)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 40 1 4 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b232462889)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f89d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15623c45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023e440879)) (.fork (leaf 0x1762d459893) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c234466891)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xbf57723a)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be3446784f)) (.fork (leaf 0x1d21e434867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c69857)) (.fork (leaf 0xfe1dc33857) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xde19c17827)) (.fork (leaf 0x15e29c4782f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xce595242)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5b036)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1aa2744a893) (leaf 0x125643484))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xba56d236)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x116a2b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ba354668c5)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21dc39867) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622bc5388f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1762744d893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xca58d240)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19e3346584b)) (.fork (leaf 0x1c61ac33863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c48821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2744688b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e2cc51833) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61cc31833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12222408809)) (.fork (leaf 0x1622b45582d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc357f23c)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61b43584b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14224446889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb255d2b8)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be35c69897)) (.fork (leaf 0x1021e42c839) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x720dc1a833)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x10d1ef)) (.fork (leaf 0x13a2544681d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd259d338)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be35c63857)) (.fork (leaf 0x1021fc2f83f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1e22c4578ad) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ac2582b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22a453889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb5563234)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d633c6584b)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x12789e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17e2ec4f89b)) (leaf 0x1141b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b45282d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422644a889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11f88e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d232463889)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63cc698b3)) (.fork (leaf 0x14227c4e899) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1c23646a899)) (.fork (leaf 0x15623445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2102202402803004)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x11d80a)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d21c434867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x112a23)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1d639471863)) (.fork (leaf 0x15e27c4780f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1de3ac678cb)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ee1dc39867) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd216424809) (leaf 0x15a29416825)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3946686d)) (.fork (leaf 0x13a26c4681d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcd593242)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae324638c3)) (.fork (leaf 0xfe17c2d857) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63dc798e3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c6a899)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb215c2a853)) (.fork (leaf 0x1622bc48831) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc3582f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4f01e)) (.fork (leaf 0x15e2b45588b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1101e9)) (.fork (leaf 0x13a2644a893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb956b236)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xd219c23827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x15e27c4888f) (leaf 0x115623444))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21d42a835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xea1541a815)) (.fork (leaf 0x1622bc558a7) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x120890)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d633c668cb)) (.fork (leaf 0xd619c31843) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1101d9)) (.fork (leaf 0x19a2444688b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1121ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11e88c)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1de37c678c7)) (.fork (leaf 0xda1ac3184b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d2394628a5)) (.fork (leaf 0x16224447889) (leaf 0x138840))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb155b2b4)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021e434859) (leaf 0x105603262))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x140850))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd159b244)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca354668c5)) (.fork (leaf 0xc217c2d84f) (leaf 0x124818))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f63d4798b3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc54831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x85)) (.fork (leaf 0x1d22c454889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f23a472869)) (.fork (leaf 0x1a625c49883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11b806)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3346284d)) (.fork (leaf 0xde1a433863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c629451883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0x10e18d) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1de3ac578ab)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2b45288d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22844c889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc758730c)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b234464889)) (.fork (leaf 0x1021842f821) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4e821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646a899)) (.fork (leaf 0x19626c45883) (leaf 0x134838))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e234466891)) (.fork (leaf 0x108a0f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16e27c4c897) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc05792f0)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21a433829) (leaf 0x129822))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1111a5) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1da3ac728e3)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xee19c2b837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1422744a81d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcf597242)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1111c7)) (.fork (leaf 0x1be17c2d84f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c64859)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622b448831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6a054)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16a25449815) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xbc5712e0)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e27c4788b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3946a8c5)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb212422809) (leaf 0xee15c1b817)) (.fork (leaf 0x1de2fc588af) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xcb58f240)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d63346588b)) (.fork (leaf 0xe619c31823) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844f821) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2344580d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x15222414809)) (.fork (leaf 0x15a2ac5288d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc3d802fe)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb355f2bc)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae34c63897)) (.fork (leaf 0x102a03) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1121ef)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x123816)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x20230440841)) (.fork (leaf 0x1622bc56891) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722a453889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a22c448889) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb4d62234)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d633c6588b)) (.fork (leaf 0xe61ac31823) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844e821) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xae15429813) (leaf 0x14227c4e89b)) (leaf 0x3643c85d0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x109145) (leaf 0xba1340e80d)) (.fork (leaf 0x1622b45288d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11f80e)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b232463889)) (.fork (leaf 0xbe15c2781f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f63cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13623445883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xde1ac33863)) (.fork (leaf 0x16e2d459893) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x10813f) (leaf 0x79072)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xbdd742e6)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de344678c7)) (.fork (leaf 0xe21a433849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1101f7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1da3ac668cb)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2ac5382f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2744d88d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x121892)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19e324638c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c457891) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc35867) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x4e01c)) (.fork (leaf 0x1762bc568ab) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb8d6a236)) (leaf 0x1f62f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xd219c31827) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1662ac51883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e2444788b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea35469895)) (.fork (leaf 0x1ea1d439835) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e2744d893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x120810)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e334658c3)) (.fork (leaf 0xe61ac33863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x13a2444688b) (leaf 0x110619268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762dc59893) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d638c5586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14224447889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021e43a869) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd0d9a244)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca354648c5)) (.fork (leaf 0xc217c2d857) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17e2844f88f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee35c4b857)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee19c2b847)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1b43582d) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5)) (.fork (leaf 0x1d22a452889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13625c49883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb6d66234)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19a32c4684d)) (.fork (leaf 0x10a163) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16629451883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2dc578a7)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xf21d439835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2c45682d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722844c889) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc758723e)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d232462889)) (.fork (leaf 0x10aa13) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235464859)) (.fork (leaf 0x15626c45883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c234466851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc5588b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ae2644b893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbfd782ee)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21a433849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x10f1a5) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1e23bc678af)) (.fork (leaf 0x1422744a88d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xced96242)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xbe16c2781f) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646b899)) (.fork (leaf 0x15226444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622b454831) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x6704e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xbbd702de)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023846f8d9)) (.fork (leaf 0x15e27c4788b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1da394668c5)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc39857) (leaf 0x130830))) (.fork (.fork (leaf 0xa212422809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1de2c4578a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1762744d88b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xcad8e240)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d6334658c3)) (.fork (leaf 0xe619c31843) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844f821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62dc59893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1322240c809)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d632c5586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc357f2fc)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61bc35863) (leaf 0x12a824))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc53827) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba15422815) (leaf 0xb2d5e2ba)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be35c69857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x106605262))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1101ef)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd2d9e33a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 9 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1aa334648c5)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe15c27847)) (.fork (leaf 0x1622bc56831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f460881)) (.fork (leaf 0x1622a452889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13625449883) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb5d64234)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba344668cb)) (.fork (leaf 0x103163) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14e29451883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15a2744680d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1da394568a5)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xda1341680d)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722644a889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc658523e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a232462889)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646a859)) (.fork (leaf 0x13623c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023c440871)) (.fork (leaf 0x1762d4598a3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233464851)) (.fork (leaf 0xde19c2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x610a212422843084)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1aa2744a815) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x11d88a)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21a433849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x13783e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1b235c6a8d3)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc2b837) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0dc17827)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xcdd94242)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c6a859)) (.fork (leaf 0x15224444809) (leaf 0x133836))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xba16c2a853)) (.fork (leaf 0x1e22c457831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc3384f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x5702e)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1111e9)) (.fork (leaf 0x16a2744a893) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb9d6c236)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x128820))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1101df)) (.fork (leaf 0x19e27c4888f) (leaf 0x13683c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63cc5d8b3)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d42a835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc5582f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x109159) (leaf 0xc9d8c240)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19e3346588b)) (.fork (leaf 0xd619c31823) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f891) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1622b4558a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc2d7e23c)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61b435863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224447889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021e434839) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x17a2744a88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd1d9c244)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca33462845)) (.fork (leaf 0xc217c2d81f) (leaf 0x124898))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f63d479873)) (.fork (leaf 0x1be27c4d897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xba16c2684b)) (.fork (leaf 0x1822c457891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21b42682d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7)) (.fork (leaf 0x1d22e454889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d239464869)) (.fork (leaf 0x16626c49883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xb7d68236)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x19a3144684d)) (.fork (leaf 0xee1a433863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15629c51883) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10f18d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63ac5d8ab)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1d439835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2b45282d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d234464889)) (.fork (leaf 0x1021842e859) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f899) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646a859)) (.fork (leaf 0x1962ac45883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62d459893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e234466851)) (.fork (leaf 0x1021c436869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13c848))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de33c6588f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1131a5) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac71863)) (.fork (leaf 0x11018f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235c63857)) (.fork (leaf 0x1ee1dc33857) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17a2844e88d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19231c62889)) (.fork (leaf 0xfe17c2d81f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23646b899)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e234467891)) (.fork (leaf 0x1de1bc35867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x72064)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63b47586b)) (.fork (leaf 0x16a2744c895) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xbcd722e2)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13e23c4580f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1be35c678c7)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1422741081d)) (.fork (leaf 0x17e2c45782f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xcbd9031e)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d63346584b)) (.fork (leaf 0x1c61cc33863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744c821) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744888d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e635469853)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x19222424809)) (.fork (leaf 0x15a2ac5282d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc4581300)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61bc3582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1101a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16228448889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11a804)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae34c63857)) (.fork (leaf 0x104a07) (leaf 0x107607262))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc568a9) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x123896)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24541a044af8c0a2a4a179c2f30641128627184e50ec1120e27384bc88e322cc45b833c86b712f41ae835b064111be4428a9a85b72a7446e82db11c111561988333067d114e7988f4087130e246c7444d87123632225c3891b15111e1c48d88885f0e246c3436b86d63292216c36b1945107e1b58ca088330dac64f441186d63272090c121192d10360908c94880b0484649440382423242200c121191d0dde1bb8c7887ff0ddc63b43f586ee31d21f9c37718e50fc61bb8c7087d7002c63443838706305a1e9c38318290f461c18c12879f0e0c608437586ea2fda1bdc37b17cd0f061bd8be486fb0df45ec437186fa2f5a1b6cbc906da0dc45dd43bf86da2eda1deca9110350eee548867c87732a3433443a9951a152a091ca8f0245027e547809e874f204454f43a3949616943a8439f952a026421180dc873722fc20b83dc87332a5c37d8b370df10e5e1ab8320872b2a6c24d8393859e0c8a1c8c6350c6e2aba1c6c0a306410e2e06f8a948713360c0008d84870f1da43b5876d0ede0d0445488ad155d06460c88a96870b25ac4b6833c86ff2fbc5f883798b4e2a7204ec5bb013a2a621bbcc6d068e31ba090cc8b191a047e08f867b15320484550411f952e047c550437398f62b9463e436f994e053c654436b99320d2c64d436998b2315c6168adf185d002e60d800b07020e0c6298369180e305c613800b07060dd4629836918aa30ec61e8c2d185e308c60a838518090da66228c4317fa2b6c5ff400b870e0e241c18c190702302c1bf8bfb06f62fb41bc836b06de0dcc1bb836900163cfc79e8b7c8017002c5c5436986d22e621bbc37717450dce1b98bb086df0dbc5e0436b86d62f421bcc37917bd0e2660d8c2a870f0e0c1c08375187e31046168c2f1836309c60b8c09070b2fdc5f78ad317e10db61b68ba506862e9a1b6c36d17510e0e6068349181d0e061ba837f17f10dd61c0838306ea0dc41b68bcb179a2f145dc8bbb176a2ea40d48ba687070df45ed438186f62fa21bfc37f06fa0de45ee437f86f62faa1becbd300062f521bdcbe1068a2f8a1bcc36b06ea2f3a1b5c36f06d62efa1b7c37306de2eba1b9c37706e62e821bbc37706f23cf479d8b7a86f3002c5c4437786d22e5a1bac36b06e22ef21b5c36f06d62eb21b7c37306de2e7a1b9c37306ea3cec79c8b7886eb002c5c3437386d22e521b8c36b06da2eaa1b5c36f06d62e721b7c36f06e23ce479b8b7686e3002c5c2436f86d22e4a1b6c36b17360db41b78f351e662dca1b7c00b17010db61b48b8e86d70dac1b68f371e6a2dd21b6c00b17050dae5c88369951e2e32005ca8b16fd00260048b2d00150d9e0048b2b00150d460048b2900150d3e0048b2700150d360048b210015001e0048b03001500160028abf000d0d2e0028abd000d0d260028abb000d000e0028ab9000d00060008ab700050d1e0008ab500050d160008ab300050d0e0008ab100050d065488a8d15550cfe5478a8b15510cf65468a91154d0c865458a8f15490c760058a8900110c660058a8700110c360058a8500110c1e53f800a85ff299c00542e79402002a172c95b00150b8e418800685c320bc00342df905a001a16ec82b000d0b6e414800685b3209c00342d7904a001a16ac823000d0b4e41080068587207c00342c18ff2000a15fc7f700050af63fa800285771fcc00142b78fe2000a15ac68f000d0ace346800685631a2c00342af8d0a001a156c683000d0aae3408006854f195400142a58ca6000a150c65100050a6e3268002851b192c00142858c92000a13fc647000509f62e7800684e71734003426f8b96001a131c5c9000d095e2e3800684ab171400342458b86001a11fc5c1000d08e62df8006845316f400342278b22000a112c58f0005088e2c680028443162c001421b8b12000a103c583000d08062c0800683fb15fc00341fb8afa001a0fcc57b000d07ce2bc800683e315dc00341ef8aea001a0f6c571000d070e2978002837b14ac00141b18a52000a0d6c525000506ae291800283531484001416d800e147c0024167800e14740024139800e146c0024137800e14640024135800e145c0024133800e145400241318006144c000412f80061444000412d8006143c000412b8006143400041298006142c00041278006142400041098a020022083c4f5001104162798008820712bc0044101885e002207fc42d001103e6172800481eb0b8c00240f385c20012073c2d90009036616b800481ab0b5400240d3856e000205ec2b5000102ee1598000816f0a9400440b582720012059c137000902c609a8004815f04cc00240ad825a0012055c12b000902a60948004814f049c00240a582120002051c1070001024e082800081130404000408781fe0002041c0b500090206059800480ff02c4002407b815e001203cc0ab000901be054800480db029c002406b814a0012034c0a30009019e037800080cb01ac000406380d20012030c0670009017e032800480bb018c002405b80c20012020c05f000900ae02e8004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd04002833e8ff335a41478d668fef34ec69e8d2d1a5e34845808d188feb37d444a8df68fe7249c55747f18136025c3adc75b15311fb655189a5135228c224fc49f15411fae08e845e8acf01542b38a948fcf275436046eb89ae1bac1a0419983322a5a3f2c3e3161e0f72325ca9b05d6106c32547e193e2015c4de47d193e22a6a3e6c913121e2aba3e5c8b5117213262648aa28f932a4c0658ac3018d1f1654c80990f8713b4115454d8d361a8419e429794f21532147c28f052e2a643f38a948f7309c412e47af83ce0794190441d8836107454a879f8b72185a262c4c515451e760a6825c8f37044413b817088b7245c54e432986522a6a1f5c6af0d620cf21c5c45b15410e06253864886ef0d0c29843758d561a9419e4373906a274c42e436b814a034c19040e5952a0e2c56c80e48677274c4b28650824337d419d8df680170dcc3cd836b02420dec64483770016306c1ba8c2307d60da461b400b87d60da41c08c3b18a2002c635479b86de32ca1b9ccc519861e6c1b98cb48f370dec642840d085a0ffe1b78cb086f70ffc3cd83d118a20dec1c08c3c8f37319c1e88c4d188631146328c5915c2315a1e8c37b1872306c1bec36d183d0dee1b6837518490db61e8879b0f3a0dec1be879706d91e761bf8bf48f371c8c60147978f361e5c54a8bc30ace2f123cdca9b0f361e5c54a8bc50aca2f0a3cdca97178a01645e14797978601545e247859aea001c6bb47839b5e00146d847819b7a1e046de83051b7d1e0654d88391b7d1df63be8a951cee10a473a477d9cea109473b4767953e3b5c4f28ed48ecb2a7c78084d31dfd0f4e79083671e450e0e79480091e550e061ba8c2907061c8c1c08c0686eb0f4c3b2837f06e91d963918c0486ff2fbc1bf8a93010a2fc23a9cda315420b446d0422b84562a6239cc115033e0662393ca97034601140ca42539a5a094c697472397fa026c5ff471998ae3164320863f06811bb65518a470e4a28da375c80710b91ba649d8937155d1b963b6876b09ad1b8e17083408dc3225c35a46df94d627644df46dd93ce273c4e146c1938a2d944df46b98b3e1d4235ac89d06811ace4e18a2313811a4e4af868f93aa270a346c5d50a6e14c2345ca9f1536202c4c082d705c222022e9c5d30baa0cf2344c83513a6270a343ca99152a16b430c826f0ec11a1675c84651d751a0e16a82c30cf51a0654b86f5055619f610383408cf72a743348b6911c519ce54f897d16ba25fa336ca95048a09cc30c466991b62a72155ca970bd20aac37a4661952e1f8c33c85e88cb32a643028091067d19567228e47125e2a72329caa3145e2da451b439786a60e5a11ac235153119464df8b4d138d193e2698a9e89831304551464d8fbe185a325ca9b08aa0cfc02384f881b30eac06c83b08c930b3c22b4647829a12340b9464592c2258c19e44d39492134c5514643952a186c11c86378c4e0d02301c603152518d60a18615821e067c0bb448b823608aa0e4c1c900e1015e42088430679015602b8055152d1106221844106411226244848b1559184e2128a948c23229c45883408c1f2a744708b5d11c508e654a861b0472185a306c1a70dba2a5a305c8dd153918264bc8a9e8c0b08ac11880ab0c0308f419f45fb89620eb42fac92b12620d022f9c9d3107626fa2f4c6f1152d15a62308ae908b5015e02b85691535179e2cc85fc8bcb1de43b98aae8bc7218c15b88588ba32b9c0cb45cf8efa2aba2e6c83b10a90c9e1938a9a8b97338467b45c99a5a090469745c78b5a1d822e2cb350c41038e0718a948a2f145c54c45c391ca2a72160c21b051a0cf215dc2bb05822152290ca550a41170616b83408b7f197432b45bd8452095430e434f9dd20d3c77545bb95fe09722d5c2450a01145614485148b53201c47245a794aa2964286409d94662d5c51c409b8136027454a459d9c3238b22cac69713e220d429645919d020d34741458f93e227222c1cf0b0b0516364068a9e81bf2a5414880de8b170d541ee4589886612f22c3c76515310d461a88f148b070d44789442592a6109454d45818fc61f7c3f58515153113162628afd097915ee2bd861c8aff0b7417088528afb097c57d825a8af72ccc30f4579901a2a722bbc86f10d6215a2bac80f153d15ce34f8a77138915c62098a9a8adf254c2b185228adb174c2c9456b84c60d022a5c34109ae20cc3fe88588a5f1c0437c452d93862dc44e0452b8e021c14557452991122cdc443452790aa2d8442943519e1e0d4478845238a462a52292c73f0e7a0cf2291c61716861862290ca59155d147e39d87370679142e2858a928a3b2a4c3df85d70bf9146e58d83de8a331a7c4e24517851a09fc3b2451583ba096a289c6971391066e0cd8a968a232a643b28b550eb9143e0e8825c8a1b223c4488aae8a1717f45a185fa8a13294c52b8aae8a0b09cc280c2e3068113fe4068a4512f112ce2598a9c89f71174585845e89f32a6c1958b09064d0cae1958a9a89ef1cd455142ef88362a6a174c2ef05d20c8227ac5a915390bee54b811d093a0642179c2fb05e513ce08e845689d72a4c1368077018d139613681d104c1137626e87ee832b065454b44dd8f0a1e0c26bc893111a0d0226ac54311262162268c6011525133621984c989c612f2258c911096112de1b08363064112ce16d88e10963) (ReplayFast.packedGroup 6 0x245a4d2c90f122d268e75b8ec693333ad476349819d6e3b124bfceb51d8925f674b8ea692f73a5c75249799cca11324bbce431cad25d67208e5692e3390c72a496d9c8239524b2ce191c5d25766f88e0692b737cc70349539be238224a8cdf31c11253e20f8dda8713354c1c449419aaa0e2249ccd2b1a7d24be6948d3e924334ac6a0491f99fe344a005c00b19dd24760058cec923731241f8436d92360db4610491b983a30d21c1cf19070510b678b8382881b3c6478e43ff9e2e3c721bdc37b19ad0efe1bd8cd480170dec0058cd886fb0efc65e437b92360ffc216840d06fa0dec643491b877e330248cc3bf197d0e0e78d838286a33c341a847659dfa1d9248bcefb0ec9208e77c882292273bdc411434f9da60d3a487ced1069d1e5e76787968efb3b343cb47239d961c8a226ce730899112e738844a8b2339bc2c8877d1cf516462c88e86920b38cc481ce1f11ff383c47ecdf90ff3378c3c1c7531b99107e6cf841e8833367420c44059b3610123c0cd9708051d4e21787810f0636543a98da48f071e0c6d947818f0237021c4cd6507110fce6b183f2879f35841e747859aba0f02217c8fb085e1e146ad87f91ad51e163c28d7891f7351447ccd3111df346c474cd0511cb33d441fccdf0823332c200c36f196d0fc662e837e86df1d9c1b78411080231fc62d83f086df0dbc6554767988e114e60e8c3086e32ed41b843d397660dc21c1c45307060f4c793438387063cba229c4530ece0f4c792476787063cb21a7c34f1dce1d9c76e434f869e3bc23cbc7971dca1d9c76d4797869e3bba391c7231dc61d9c76c4723869e3bb2226c44d0efa39fa226c5911d15112e225877d1cf9112e2c88e88888f111c3be8e78888f1644742441f883e111c3a98dac888f1e0c6dd441f8f02372220cc419083e1d4c6d5441f8f0636e220cc7811b8d101620284190ea636a220cc7831b6d10163c08dc48807100c20287531b4d10163c18db488071e046e143898712100c3fc8d7288071e146c043f3889a0fcc3fc8d7087e71e146bf43cf88960f3c3fc8d6e879f1e146be43c1888e0f043fc8d6c87831e146bd43bf877e107c1be8c8308090efe1b78cae86ff0dfc20c840307e632021bfc36f19590dc61e7872306fe0f041b883bf0f2d151e2a3803d152510e621c8aa0885325a432f872d0cad1096212842915291a362a68057067a157434644dd800e1372177c83f106a0bbc1ee46058c0a2a621adcaa309c20d6a3f9ce451c8e19543f948e3829a1ee2470ca9d148a206a309c359082e1f921b3c36714d629f2038c34500ee01c2210c3e30842184a378c6c1138a12a454d45e386861a322dfc3470b7d07261a281c8809f012c54b804d009e2a6c4f886f082170d1c0a9811902150af615e85e28bcf2a4c2ec85e691bf10942c548dd868a15b22b7c56f15290a7e147829e86bf2a8c1af8482899b133455148db8e1a06e462c8c570c6618b43fe80f715250ece1d88b0b0765236603d8069075d01ae0358081075d23461da8ad9075d17fe54985ff167612ba467c25d15e609823f4c17315c605d2004c7e9001227cc4a88a828987130c55145bd8b7a2a52294c52915351bd637a8a968df71bec54b47fb89862a8a25ec4bd1545115e22b8aa08ec71d8c54c475f8ebe2a623b0c76115311d763ae8a988fdf001c3f746f78dee2a5a37cc6f9152d000600087fa919325ec54f487f90fe2a6a281c3670a05031e0638a928bfb17f454948c78bfe2a4a462c8e3153922fe46f8a9c8247047c09143bb823e0eea04fc09b013d0ae600082b89163238454e458580061612444c8891535221e4438a9a9103220454d488391062a6a218c34702150d361a68430915b0d1403840cb81962a4a061c0c3152503160628a928193032454948a9868600b20cbc197152d116622c8aa088c31184550445f88be2a8222ec45d154104ee1a5813a8327064c54b4657868e195a117c22f153108c61188a98845b08b454c42a9800e0aa2119c23315310c961928a9a913b25fc54f488b93022a7a442c36714f90cb61968a9a86470c8c54d487b94662a8a43aca37154521c60048a8290df28bc551485192ee2a7a310ca391545187e51a8aa28c3b28c455140dd81ba2a5225fc4bf1545186e30e8a948b270d142c946198c422a5230bc6171529141e30f8a9489a7186454a44678c362a52231c0090a0d0fd6231846715590f4654f89e309a618221bec3f507a231846318c5918ae0da442883d118c20da462b8c5918c618b46228c491866306c1be4851952603b46218c491866306c1be43d187a2214443783d118360df461a8c1d079e1c8c1bf83c106e21e5c1df8bb3158a2ed2437c3d1185e30cc60d837c90a330b46198c1b06f921160e288318516099a417caa109da2a8408e8380905b2a4c3dd85a509a120ae1fe83e08e0f336c3838cdc89ff13fc54f48298012141a070c0e1152914c61a188370ac214c2413c925125a2aba412c9c516c626f23cbc797178d1d963b28f0490471d9478143d187a2313a1bfc37f17e51c8e3918c008fa3069c38b8a9685f30bd417c82eb0fa226f2410ca9901320a64115481f953a203449f88dc8de71bcc54b44a59dbe3b842548aa0892f129424b8aac90372a741fe8811901a239219acdf5066a37da3b8cd2d0ee234ba407ce45122e391a3fec7150382))) (q (q (ReplayFast.packedGroup 6 0x2acc5af8a9e942b0f742428a150a5929f674e8eac942b274c54f4123961a048c54e8a45153d048e1fc89fb153a048c5458a9e8d671dfc1a043d7882609f65a183dc824b336c38a8cdc82472df44fd83ef161a2e0413688cf04ba1acc55084a902462d7454e412387ae2a8454c8a9d14b6104c16784ef07560ed422b846114fa01bc04980ad0246041c07c827d02490f5e3b78b8708260b3c27083ab07ae115a359cb8104da233c54b878d16fa2c34359841307ba0c0450a89d3153d1ace3b7841307ba0c0435989d3153d0f5e04d8ad487ab13bc270876e824b04941a083d712560f525c3ca99153a12c42e18807068216c413e8760970b340c6854b83943a28644de4b8196fa104c1ee830305fa2cc25beca9d161a2df45228a9e96fb0fe44fd8a9d16fa2a2c54f4b7d96fa2a6c5868b5f153d2dfe4498ab096fb2c345ae8a9c92d725ac5a64b7b9a5a1dfc69745f59c8a17d47234b79848a08a4458427d84fa095c45842ad8ec20ab43ad4b7789ae14345bac62f0b5a134a5b9c9db137d2d862e182630c152d7e1fc89fb154a2384131881e96bb2a7c4af8b57901a274c5474b51859a115a5a6c80100012d262558a9696870c0c17e8320966f07640ed832096670a0c12f4b31839a073c1904b2d9536220c5af846e9657155c4414b2984e204fc12f459593b61652593ccdb0e1a3372591cd910aea364a590ce6913f639aa50aca1513812c6613e8760942b28544e14b17953e257c4e9866509fd1dbe30f8b7110f51da63b4876e95cb2b945504b0d95462c3425e84e115412c56403885d05be170a587cb3110b52c360e88aa2960b2a6c21284171106158c54a45a9925616a2581c66d11612bfe406837295fb166c19e4af3806e0cfa27ac4f50b4a030a07dcc5918ae03dc07d833e95df195c19e4ae5859a15a2486c3410962205c486476f8ede2aba570ce3d1ca101ce03988ac95672acc54d4a3380a228ca56fc1f303da134a56ec3f907be0bdc17887ae95b7202442c4ad98a9a26fa56ac11f0eb52b4e7588ec095a3106c1ee4ac59dbe12ac7704ac3934a1df41a8891307fe160c2164abf8eda0d0255ec29315592aee4fd83de95730c0c17e87ae956f0f8c58883de956b342c6904ab18a862ac2559c89315512ac64ed8aab90ae2d6442c4aa9953615644f88882954f1db43b04aa589ae0d04404837295232a544a68a950b72158c30b4a8f8c120ac4445425b84b62bbc1304a8d856a0abc3b14a8b93a62a2640681fb90aa07ec42e4a878a82189c3014a85952a18942d7861a95072a744068a510c15227e2a289e310a91e3635687b887a32a7c406866707a11e2e54c84ed023a20823c4ca9d14a2207a3c3c4bd09ce2a6235ac6b50f121e2c44f46b58f0e1e2c3c687890d6a2aba44fc89f06812a061178ae70461078e19e86a706ed07860f181e113e529fe27084ef10dd21c64f6887094fb115c1d5811f0136144253dc1dd1419273604d80950c2d2426168890907551de64f389cd138d05860af8161072d1dce26b87790ee529e65228aa30c9e072c2604a698b5a18943114a678a720dda532ca990476044c2e846a78d4e1a8c19e49eb82920c823ffc7ff10260002382ca9713d61c1437a46c78512099a340c87f11060b4c34046998d3a1a6419e46c38d861b1c304427384e609f43f7496f8a760dda21fc96f154610fc5504a6392be13142708aa094bf043408c843083930d5c0e44a578d5227c44de4a53953208f4048822e949f08fc137861a949b2a7c528880d1191292654985a10c4a1342521ca9f11162274404866506810b7644e82dd0c1128f634f87b2887310e42198a9f1473291c30e437986f22a4a51bc1a3146b00e43f445d1953208cc56e8234832b2a5c2e88194946700c40a088a885730b3415c4a318fb62a62517ca9304ee01dc0614a29887a10ec190416f82de2bb40b84a23833e068c19f4a13882e0fa2508c69f13b61b02506c28904e204fc13345698ad22a820e4c09700ee07223f3c69f0fcd280e13b810d02e128065518a4512be18724ffc5dd0b2527ee49f8a9c93e70c24185832093c3259c4b4833c8ee714343b984d693b3259c4e8c8190001273e7298e391397386c71249af954213b408d8456934f3a6c75544479d2239b422349979c92396a4cace211c7525667108e3492af37ec70849558782379249acdcf1bc91e166e78dea8f031e143c049059a66351a481cd331a9923fe2088d1c91fb341c68e48fb9a0e348a200c40119ed0ba61748cd291f332e466948ef85d233323fcccb919991e0e3a989051c951d4e3a989031c6d1d4e3a988ff1c451d4e21788fd1c2510be20187f91bf9100e1e087831bcd0f063a983c1080610bc6cc47538ea637421e0c8e9078223ec6af48e991ca23e46a448e5907e23bc69a483f882223a468f4411882223946844411880220fc67c440186de1044671436f85d2100466742e987e20dbc65d402d801e00341a1804d05d200b248dc42512a91ff638681b90ff915b64618597068a1cbc2da856c8aa325642a8466f93fe19ba40eca65132d1d9e532881c8ecb29ec531467f94f627ea27eca7b132912b653d895688a729ec49a442b94f619fa1ebc42b07ad11262568448881313f4204436d86da246a1bfc36d18920dfc3b38c5e87e30db41f8845318950d3e1a78764921f243c3b24917869e) (ReplayFast.packedGroup 6 0xdf46688ce487a70f4c561490f87a6243a4bccb2112f1111e5628b21088d1c8e1e987228b232c842c84919894a24623c0cb230f010f062528b2306e20f046f5440596461012472c4a506e223946a64419964610624a7cb23129d0efe25283be984312941be42e986e21294174437b894a0dea201c4a516460dc4201495586e21294591895491ff12941b888fe907f12941b8883e8ea70dc459184a50ea510be1b884a5164610bc70848ef86e2129447748e9894a0dc44744c1f86e212944728d46880312941b8840086df12941b8836e87e312941b883f086d312941b88368882312941b884111a45247e005891e934b0f4c4d2434f87a60d3a48bc3d3122d1e5e1e987968efb0f4c3be497d958a25f24bdcac512f5112e590844a889b2c84733844c983b2b147494c19958a3a524a1c5d90bb60cf2442c9431109305e54980eb006e032a08dc11b086130561908397059a0eaa609c7bb180501760b8805d02ed30460a981570641303e08e8232981b1754355837690032a7419e87871002182a605c5d50d56299a604c5c91a75301e20983dc980b09c40a6817098071f7c35487b285a30b445504b59917e2d644584787917622f419e47418e661d043c34c019a5a09446974bff94ee233a5fec2f105ee0c825fdcaa30e6a296c4374bf98e6a2a625fbc26d119d2fd60a387b894af29dc52b4bf398b218b462b4bf1953213b408e822c97df0444333821c923b278448e833c97db3b0c7548eac97d73ae44c88eba97d30a2c1304be784ee030a567c0850c15032654980c5159e03225f2c07d047a08720efc7250e562a640ef828904c92f8e19a8de917c3372c6e94bdf86a2244c2c18bce97bb20cc41b833c95b3276c56c4bdb84da233a5ecc93d15262c6c4154bd7906a270a5eac46d15412f4e17a8b9587f2146e28d83e09703274c4e3491d953e291440286088017129448e800b142a331a005c3bf00152b16746843f1d1d129663d811118f90f4e2528a9b15423b845628b9486e30dc45c08a930a920f4a5e8c94515252f3e78f8382979b0a445944bb182962ec25e5c14d1793126c2434bc789ae184427c4bc5952609c401880c297871c1c65a4bc1953a168c5dfc9310cd1088e11382230c2d010e021802f11510e061c08aa0977b37846f449919322263c1a0415b82b2056c4df4bbb88160fa246cc8d900d6032a255c4ab093a271a5dccc5901da315a5dbca9f0cca2ed6401860897670b3c20983b4962b2c5454e4bb1809a2ebe01888a883df07bc0fe84d2975b06ac0d4861690132a7c1a08a4310120b8442e4bab9546296c3b74b3994b613bc1da4a879526189c2a08a871672231a553ca990b5a2a9a314c6290c562aba543ca8715252ea654a86250b5a18621d3ca9d074e16943054b3b9676170a5d3c2df05b222fa5d2ca950682155c3214ba395362a5c4f8856306ea1a025d0ca950c4a16b430d4b9f893a121a5cec85b10ba15244eb8170973716cc46e4b99953e2d744e98a8b16192e5e2098a9b13e22c125cac9f1152d144e4ed8512972705644f2c2910af9275e4f28a9e86cf275c1b3487f953627c42b1887e9723215c16c8854971b15240a588a897172a5c0288a97094e04740ab8190971300d44544b7d952a16e42914631811601ca317c6310c5e2aba581c6b716052dde138814d04bd2c7e1808b0f88260f7237fca970dfe19dc37d4adb89ae2b6c1a04399952e1bfc33b8398961b135c1a0880910b91b96587885c893f127c44146c3866e0cfa35ec6ff06811aee38086f48d6f095411484d28b8f16b429144d59a5a1dec697437f9c4a38e4726436d9532135c37285c686d30db41b4837e824709b426a8b0d153e257c0918ab715360f7c467825d152e121435689f10d1113560e28a9f161a13545228a9c89ab2c3435b84d515391ade0e8876e89ab2c3409183e307be2adc54f895f13a62c7c54c8b77152e09b454f89d3161a257c27f8111101a222c54c8aa109de296452a8b1f02460f8c20b8a95156e2a6c21283df03a207340e7861d13e629ac5be8b8f09aa1adc29686dd0d76216457f803d0a8a1b0c36686e90186021445f82e30d792df65508a9b165204fc5c38b7d154200f4013803715562cc426b8ae5069211b45c44b7d82f2067c0d1817d0306117c22b898f08d60b4419f834909ae2e2c1a04b7794b2295420b8a95153610944f88563160a2df426b861d0b5a29ac269862f0a191af613983408d772a544358b768d6f1adc35d86bd171a2aaa5c7c2f705e22cc25c6c4d70a1a18bc3ba87ee9717155c4434b8988d60cfa5c3c30f062205c258fca9f161a2c7c5228a9c97030f4c01e837096fb07940f38a1913e6271a5afcdd31bd11c6e66d871b19b92c7e5868b1e87471f1c1d1405b818e030c035805b067d26ce4dc89b30c392c7e5ae8a9c96133ae44c88eba95ab031c02d80c2942b336c0d38cdc8ad739141e68e4682472c3454e8123142a15ac5228a9e8ad72c242098aa109da0b3c1fc89fb153a2a7c56a8a8b11c2207c1da892b0ad50ede27682cf07562c7c1db4b09953a2c245228a9e96132d7454e4ad587f227ec54e8a9f16ba2a2c25888e095672a841c58b0908bd285654e8b0d142a291454f4a159536048c5868a15038a048a50ac26d119e09741308a9705161e3454a856315362a5c4f882ab153627c450a8a9b084a)) (q (ReplayFast.packedGroup 6 0x235e69d86950ee22e1246acaa30e6a29cc52c861e84c7098c46b88d5186933e66328bd5067d321e54b8559190d1c7666d871d19b933de54b85630fbe0aaa450cdf5114237da628cbd518a12a4654887e3152933d626785028d8737d46fb81210d8533be2ac87030de912ce2598a9c99db00141a04c5198ca3142675c0ad08c133a64be87f8896731ac2594cab953a24446554691825204b4348865d0cf22bba302c08d0c0931a6550811d18d12b5e356826b04b9045e54c823b022e2b5a565ca9b065a2b2c1944ce39bea18446fb4ce19536129c029832299bf0fac1ba8a9704d6233a66cc4a715350bee54b828902b20bea66bc807124623124facd5904f6355a1bdc9f506f62bdc668437b86f633a257bccdb19ba332457b8cc699ab38341ac8e0a895312a45504aef93c22bba152c26b029a2112112c6330c720d020e3c225054a0cf208dc1c7086e046a669c03d04ee05e2667c95f153d28c614782670afa07145184ccd952609b403c4ccb87d20fec1f78aac89e72a8427184f2913b2a7c4648b5b113933162ee85df0679330e54d805308360c8a0d0c1a503422ab2660c95f0a4a28ea2c9c5990b2532fe18283de997b05641334cbb84e216ee2dd825e997309ac598825c996f2a5c1ba85e88d8f07143634cb3851e0a243b04a3d94ee1f6c2eb8a3c996329dc1f587db195f175c3d94cad9c9a393c4078e3112b10ade136825c80b30adc54e8c4b148a0b54635860a80ab016402a8a949957202c561454d8256153229bc0570a6d157e2af855d064532a6136825c96fb1e1c00045e3952a25345be454d8a9a178a31ac26b0c692c06696824d1a5d24e65228b48924324e44908d2d1a5e349468c8b011a2d329e54f8a470c11325646382550bf9323e1368c1983a2099a261c64f148a130a5a4caa30c3a2d54310497d9886306c1b4497b86a6301a457cdf5115e37da226c44d12f91016226897a879f0f3c20243bf877e33a24fac37b19d525f660c897c883f3064751441988322c8c20f8ddc8fe710646ec47138832375a225ce6308951c3e54e85f50e261c3c3f944a989522a6c4fa8b4898e719146474001825e0002638c26d1662098248ec91d153d304e2eb8c1298bf09b40ac86c694c710fc5314c0b927a32525f3c8b518bd14f629c8a930a7a2f9a582c41305d60f924b5c83b12d527fe2098b048f1b1aa43c6490989de24224ecc8c113b11ca6394859b13fd297e09e8a5e8fd72a8427187ea974f20f46054565809615925acc55b18e114c629d85308d0b3ae475d868518e52cee5ac8a9c85b30b6454e82df16762e9a652c64f141e130247cc91911f12e464ed8b90994720344e9885499432a7c52282dc993f296c30f4c9d886a10dc1904c9b8e56187264ac5a5192932662a0885a992f29145514c95901a29444734c939cc2112a648c5630bd1323e19e83750cf21c846444c8b99162a8a646c95f148a1882645c8b514961c945d54c898cbe195a605c55b181530362ad8c0c91bb166446e476f8ede2a8a643c7030ded3216147825a98bf292c3928c5e8367106c1f441af836606bc5564ac9901a227a071ca9501c22b24071497992f225ea2b2c141175d10061b784010b962854663405980b2159454b406980d201b410c4c1d9c9a164660e8e5d0b2126264c48eba81bf2a5402980de95032a0454c407b80f6020c10c46058042006454c828b0c091af638186bc99071f6c3d94c818e661cc419e40ef8042007c62c8c5701f603bc5498bf31529268e74c8e9d1d66268c4d28351179e160c4898bed97da1df2000c645100a000263fc7f515352c4e6fa8b131bed265e4cb8446963b2a8c25f8b1d0ff531f62b1888298f720d44eb89c6958f05e456381768b632a642d8877f0ebf1d845a5875e98f3051c0a5832090730dd44de4305860a20e454d4c6781e60cfa585ca991a2e1dc46908d3688bb2a8424e845d1616319a611ca93185e308a39cc739152d31de01b8b07834605ea300c23b0c011fde54f86630c11130e55184e30396130a34acd3d0fee345c690457b95360ca458383268ac315ec54a444f889e11441d545378ac21a5429b837698eb13545bd834098e711a455645318d2a14c2638c6950bc5122e54c84ed091506fe1388172837706ec0df8aac98df02544564c6d98323a82635c5a1068131a6550849d08ad319e550849d08bd31962358aa098c704444284c618e6a317e52d8a3a98bb166462dc805067931563ed875a968f2d1c54f4c5381320ec21bcc7bb0b4a17f2042c08506f131464c88003067d2d1e4648b471115313e00183c9067d313608c845698972a744028a450b852b5e54c823315ae08ba624ca97032e2b240cc4c4793b62722620c9d310112ed654f833d13c22ed261fc299032130f6088817498772a6c3fa8dfe98731aa454b4c3590ba07ec61a4c37901a274c42e8a8b186b0b7c1a047d793f6032449e8a9c80f3030c03c80c48d772a5c3eb86ba98672a8c0ee8482838324f454e41b999b633740dc81c1067d30c62118c2b81320eaa31bc6250c6d2cf654a8467167a141a614c56308cd159e07c833e80b301642b38a9a842701fc03c8212984f00d4612c14b02e1308e1b483f11772310a34ec5df0d3a15744b74b21952e04540cf8196958b0d2c1a043a7953a292c1d34ac3953a2cec45f437d894a332454b8cb5142a) (ReplayFast.packedGroup 6 0x2a6c54b88df0d52158c5d089bb0d0116060e9873504d609720e5c47f1532072c13585ba863f103c1f683e083972a7c2db847d14ee072c18f85d7152a0e6c3d48a00863f072c2db8a77153e29144af847d09520c7c5008359117a22ec1cd8c0707ba0fac54a8a9b084a160454c847f1a0d160654b8cf70fbe158c11c864317462684345431f8b6e2a7c39f873d063e015c6d4431f88f611cc23e847f15362f2455041cb86aa2a646f58a9f095216dc53b895f03960c7c45e88bb19be371218fca991bd62a7c2db8de7148a11f423f831f08f611cc23e847f173e2a8218fca970d520a9454b8de509522a5446f85810ac60f74581831f0d0137c643f82d30c8537ae23e847b08e62a6c23f8bc91541379e41a8a9b06aa11f420983dc9bcb25141ef4c898d4a19e46444ddd8f5e12f22dbcaa306aa37722c9c5b70b25378e1f58dc49bbb37740e88aa29bbb11ec25e8aa309c22a826edc29104cd0c5618a87e89b8723bc6e14dd9928a0f824e8c80513a12cde3cb8b36950716945414dd7971222a46e8c5491b9f24f440688549b9b10941d94dc98ad60cfc6e3ce450792391a6e2c9d3106a27226e1c5cb178610026e0c93d09ae2bfa5d2cba1174936fe1a48a229b7b2d8426b4c4f9c8a391c2b58c4f0be92e6e2cc8b9a9b7720343054db9995612ca6dbc5a1177d36d6402860a9b670b5c237470d8e1a1c541a04db1821a046a6d7c4f109c618826d6ca950fbe10ba59ac167027218dc30c8b351741094669682511a5d2cfe59f8618886304342184d7d86aa13126b6c1f90de9345655585410dd526c64d889b70c3933fe23d847308fa11fc5e48aa093eb25144fa4cf1872e0f72603c359180d20065d38800807f24f4400402f805e00fa4ddca9708fa11fc25489bb07ba2a1454a85810cc215bc2d9805699ab25544ab446f953611bc59a8888983715745334b8596ce19a2599c26916650dc61b88e1a91331db43b5876911320d02489c9130b052c8e1aa8b1e93eb105c1f0478389da2a82252ccf11ad9111e6be8b84880333c460d840086e3335460d8cf113ea111c5918371094a1e0c72d49a39afa268a1e9cd7d07a5255e66a8956878333c460d89f50781239660d8cf111c9259666a89648b3b33542ce42e998360ba24aacc1b19e2255247fcc1b19e223fa41fcc1b19e220fa3a9ccd519e2306c4fa875291df306c47748e9983633c44744c1f983633c460f436998360da22e5ccf10b9510466788c1b0821247e678891e801733c40058cff1a290d466be83508b0735f42c14dab99aa385267eccf119f933ee6788cfa8117335470b4075811601d44564da994ee11ec239847d08fe12a44af89d313921aa454b8b9f1541163e35489d314ee257c41a858e950724f45414da7937626dc3d94da5952a1f6c31b85c58b8a186a01fc03f1151181e2eb86370c0d368e20d83dc957f1dac55f402d806a00b26d0c03500952f7e4a6887e950b105c2c5442f952a175c4a68a851749100e6788cd51836100c4ab8d7f085d2cde6be891717bd283659b8a0c9b3f172468b4d9d99f20d244c842a7851a0a9c3044d29952e155438a8d2898c704444648b6d18c5366e69c8d0311f93666088889c9b2f275434f89be9b2b275c0b94d93948a2a726c8c11f1b1f33e422c4c6989da31a26c6c65f194d362e2b182390d0109261248aac9b132a5c2b189f10de9240e48183ce9b0f047c2f44d859546291c64d408193a6257c4df4061810201846334d83953204742e84d8192be2e02057c0b3015e05e25fcc4e109da2fe45514d7f9bbe2c4c6f04d7d95423c1c2778f088d2b349c34a4d7b89ae184454d849b06020b3c209832c9af31a9c3ef87b2895f134459784ae84a30944126833e9aef0c141ee8413106a2a6a679c6ad028a2a5a678ccf103a633ca604ca991a3234946044d7587f20f7a453cdf5114e37da6b9c417152927ae6368eb082a305444f54d71926a35be48287809adb306c0dc80ef0801090e69682431a5d35ae145825a9ad3316462b863d0c762aba6b3c41b07c1308e1b283dc86df306c54a8c4317e60dba11ac60104690fc660d83f1184535963898dec9ac72a7449e85a50cd1358641d883d0679357e19080970755357654f89d311150fc61f8836917e631126adca9d07c20f7449f83590b8535660ac86c698bb021445f460f953a2b0c62e860e989b2a8451482cf1899355e514810a9aab1abc32b4d53822218226a6c3ef07c1352613581d10f3930960188c24958b0f244958ac49a8f00f401d885a985713b46154d45859e13b46184d41879e34dc6a54d3f81620cfa69ec1d104b934d60e282649a6719dc38686f29a572a742d28d2a879f27d41e7478193ea1e021f9c9f507e525064fa8940871327d41c4440393ea100a4aac9f512a910be4fa842e9a630b3c2944d2b953a292c30541d98916076454c4ac5958a0cfa694c6a90fbe1bd224fc49b093d348e4f883751391347e05480a702ed34765358a710c51012e02588a89a3719e4214483993e220e216ec2dd056a0d02689c3b500de0eaa684c4e109de21d215cc397064227cc15c4d0784d61b1a682caa3149622d443d4d018bae1eec3d94cb7826204b454b8563196d32264b18c88979f075c1ae809500e12e167128e3f12ee25e44bf89a506a22f3c2c189130efa3b047588c6d192639444e7880f1c61)))) (q (q (q (ReplayFast.packedGroup 6 0x16342934127824e1532000c12b00011d0e0e28c5e8923074c3a14445887e111213cc49104f11c863908c8895072a0c54e496b98c62a7a257c4af152513ee27d8aa08d3b20dc34e43bd917625aa1dcc2d10779071e08883b881c7038c54e41bd837a071a016c14b00593ac611c84d69d5f075c03b82149cf7197c75240fb98b2315c73d80fa9b4304447524c55953216e462a4d0785ee368209ec13d1405307e09f8d068283050409e83208f03307c3c04da182823682755c7d9062b1c7c3d94233845601b4119431386260c52753c3551ce1239669b8902879f23941e7437986f22a4a752ca9f13a620343044b6390b62d8c4294d3584d634d2751c1c51ad52cfe54a8637167e190a462c91511893a862e588fa9d3723f470785ca9c6f052c25b4e019c6e2702560c177158205d21bec37d19f50ede20983b69b5738046d54e3793a61abc3588d611c6d3a5e1aa8e209d2b374c7324ce599ca0ed2400ccb7100123465fe8b888d170b2446846038c6e174c30145b38b661a2a67ac2cf19e925f64be83f1179a30b2749c95f09fd3a4604d856e996f2a5c3f18cb69d1f2a543f1856e9d1b105c06b83aa9d1731640788c569c93257c5c0482398b2315c72480fa8b070d3c3918351104610342c183829d130dd44e1435d88460d72743cb431c853a1614882668e5316cc3944e83900e223442d4e818d5e0fac6b08b4c8ae320d418285709573104c55c858a9cff0d2c3614e4b9c962a52482c9050f0139f673c8a51153d39ee00282249cf305e473bc1110c11255638c89549ceb31e412e46b59a5a1ad46974e73882e0f9206ec099053203721bfc37f0b2139c620b83e29cb7107c7584dd988260bac6ec4d738bae35cc3f2426984d2099a482ce2d120912966168cb51cb6172c00284a49877155c59e44d189a217f2589cdab162630ea732cde91bfd0aa621f8e6481fb316407e8c56848f091c1544e6f9662099a736c835060a2c3c54d4d9b9b36172469b4cd994ee12a44af882517021aa441a8cd89c6f19145714cb78cf232da1e5c4171c6d0f167228e47078a0f2c5564d7d954613846be4e6b8cee1bca6d9c2e11b6539a60e8825c97630c0c5d84e67806e05e2732cb81153d398e2b78a9a9a9f353c1f94a35837628d46e44e61882e0e5c3f24e5f971e146a2b8c5710b15397675c8cf91d752b161e68ac484f30fdc13c4cd999b22a5a672cd1300c7018c6334b6d99ca33ea4e0c9c116da26f272dcc2d152632d42e58401164e1c626afc3971abd268e598843092732a8c4af893892ef132c26344479d3238c471e897712f22a7c71289cf1c72324c74c844718da3ae475d8b09134611b472bcc4f18390d761ae8e369c2338443c042378ffa3372048c091046d37fe6ff8daa9cab00ec0df4e4b85320e7a5cac2eb172939261a582249c870d545874e41807a00ec42a4e3b843e08720ddce451c8e37241e583c5037538de04a83aa9a2b24f468a4ae393862d3c4e34203882e1f920f4c1e90406130210bc21715c6086271acde7152938ce0d08e149c5f172c6864411952a310c5f984109c5b172c47e48af9bea37dc45788ab155d388e7228e470ad62b12710c4170fc92cd62d68b349c3f1c8c6b8c8230b05255e6b88956958b24c45624d879b0e08ba70ecdff1b56389270ccdf5066e37da6ddca451b752de654a862516f2186270bc80d1ab93856135813f158d384e128800518e9384668b8a99185a2a4c54a8c431c122fcc60f89050ee2340a707ccdb19ba06e41a4870c9b37343468b8b0b1a42366a706ca451475352e6a583ce9c17172c6868d208acf0ed468985669c1330b45498a9518862fcc47f410789b6041c1da4e0789b6132c2604cf59a26115213cc27919e923a6474878095a7025406e43d392fe31b456983d29bb709ac0e88dda9a2b135c68a4dfd8a82215a69ec26b1a7937ee21f8df98d122a7a6f9c80d148a2d826f5ceb91b3a3aea677ccef152d32b617185c281c7389c71c8cad1c35023e04780e29bcf331419e855d06ed33fe40689d319fd37661aa83f907d12116136884484c70fe44e98a510f12206c2cd8d6104c5375e19e85b58b6a1ca26e1ca9f1b5320344e98a510c1125564aa840312ae353619a8dca99ff19944c14c9b926a255a509c35507f2284a161c2d50586170a623c915167530f62058d4c97932a8c5258c9a9743379458d8dd89607299432c408d811a0cfa51eca3f0edd27d629f86270bfd237641a8c468e671cd451e45b78e6e19e432b4537824e14da241c3550905164e31b85fe88ff2034334447b8e66164a15cccc71b862a5a0e5c47b08e611f423f84a90b6e072c15c8359117a22ec1cd8c0707ba1a2c5cf8aa08d17109454d8a95152e0dd42b187e30ade19842d68057174513460f984d085732a7c2db81cb0d1611fc2c088dd148a257c23d847308fa12a46a4857d172609ac5a489b313620a3c54b825d133e2a840e681cf13ea0ae41a18dd700aa009402786f50cf2183c40684ff1aba2d843628c3d05c61c3246ec47d14ee2a14500468b8b6e2a7c4af8a4503962a5423f85810d1633fc54d847b08e611f42548d490afa09ac5a4887b136626c4147825d133e2a840e681cf093a0ae454b8d890686375c2b180250cc217a43ac88dd1377247408886c502e11a2e54a847d095229dc2eb87db14022a8424d849d06aa) (ReplayFast.packedGroup 6 0x25ba2afca9f1c8631347218aa3117a22ec34c8aa1059e157a2a3c5250c3914765498bd305750d7e54982771d690cc604b8c0e858b0cc416242d98b3a25b215dca9f101a278c2a38a93127a151429382bb152a014c211839515410aee54f89e3101a151c549893d0a8a214c3df85e70bae32541af82bb08662a8215dc5471526175c0e882bb153e278c406893d0a8a214c3df869f12661b4c2c982d886bf2a8c52285ff1542259c6bd86990da50aee54985d7127a1efc2a285e7153e278c40682bb0a3a1a6436985930afe2d1c21f8a2b0e620d7c54c47318bae20343ed8730856b0ad45a08a8c989b233441789391531151e54f880d189a2a845878353086e151a626cb0f1c862a7c1ac88cd127220bc54c4ac9813622b255ec28115790b16162832c824337fc6298e19024209446b748cd919a29dc551463b98b218ec62b45ff953e20342ff48d3927a2b22466ca771899147646988cd0a3931366268aa098ab2a646408c548b272a4c3df8592968b2a540298e4b153117fe5498c8d0a8a17fa2a3c413161e2e5428d8357072e0ff40aa80511152276c1ca85470a4d141e2838b4509a53b7e49e85450a4d32be5518a451dbd25be3df8cae8abf104c25188bb117a3c743c38cc50abe35844b74f1d953e278c32e896909fd3c6e14c8a98993f2a8c39a8c9e9e3305642434e9388d211945564dd782223a4a369ca9f0cc6214415986d2991b151449e8a9f148a278c5a387f710a60b8431b424f991a2a8a0aec4711bad05560ae8154815b02b40598c488497093c125833e9b4f075452f498993123ae20ebc1d700e1227e1808ad08e631efc49e889f10aa1cc46d34c4d886635f2607ca9909c60474115479f9532138c60746598fb61e7a2bdcaa109c23132199c65900920ccc2bd4f1788360f720aac155064121562a289db1ac221521f4c41307d134de0ac8291191d254e1ac8b0e8387070c450c2850f0d226e6ef8a9b12ba254c6fa8df7114237b444d871318ea1db669b83f28d731db435c4f15887e26f218dcaab112637aa187c30f06360f7a715c7131c5519d659a88188cb719d432d8aee9e2704d433284be9e2322f465848c79526150431388c686f32a4c2ed8378975b2a543ed8bac9e1f00ec1fc80c49e1b22f445d83eb1e0d3c1645e88bb07d63c12785c3ef08160f8a784cb3119793c1e5158a2713793c165158a2710492d9e5b38d629daf0c2c76b4f039c06022a704cc2d15262a546218e0917e621c2724c8351c9121c66b7877110e13c0643888ff0ee235ba77fc80d10a93bf6406885e9df72ae412d4ef99536377c3fa8c9a9def2dec44ccc01046d225e44b88989de3203449e89d31386215429c86449bf310fc6fc440f87de103c1f14eef8d860d246714eed927a14e42934dfb9bf612f2775c3f916093ba665b8a949dcb09ac7344819906a34522c6c8190b1912ce77284b29dcf2a6c6f083351cc93b964038ac29dc71664522880d127a182a15bcb31056d3b862d68a949dbf27845a4438398ea000c128435186a20e0a76ecab90e453b6e3d78e849daf0c2476b4ed98ad6265a5ddc3ef17752c761aa8b1c9daf1ebc3dc4c4794a2311a58ec41716393b5654a87891d4d311e2d18c469da719b435b8b3a9da32d8461a85c29a6b0a2469a444b81c6112a767c14d19753b363f98dec9cff39fc6714ecb829a25925a0cb410b0d3b1e0a48430918b168446240f19a2e2a646818cc7196a30b41f887f9152603c454b4db18b42245447344a5829236c2078c4a511fa03c2629cde1153637546dd8de91b960cd46ff4b1d89ce314a499c64f148a2c7225fc71f157e1d42216c64f148a12fa1ffc3ff0859114e22989329c7716643054b0b9616352a385cc59044a315a384c7090e162aba5d6ca950b7225345d68de686f32a4c49e853906f12a1e54384b09ae738ec4564b25964a12fa078cd6f09aa30046b98c5918ae1c64078800504a13b164b089d09d0b09c409f8e849d6f0da43fc4e2b9bda0d8e7018cfa86c30d841b18e748e470d54715434f9d3e3ab4761877d069e0ffc391842c9d2b3a547124eb580760fe40614e518f5e099a6aac9630e62196c33a8d549c6f1c7c6804e2b89c212f22f1ca950ac61f8c2f14ddb828e38da6b8c13f1bb51c8e6b887231d7e3a644d34e299b9636ea52ec0cb018a02143c448a7998e2a5c65a8dff1b76229c70c8a5c9b37340c68588fb1b35381e71f8e509be72cb40f68aaa977b2ef46ff4dbb8f0a37fc6d587f51bc224d252ece0f107e35ba2c1cebd0b0521c6681883f1ade367c3c045d994ba21c223dc5d908f509266968d2f04a609226b9ccb51ade1e045bd8237846e336a6abceb918a23aea6a8ccdb0e1a33722c5c4130b153136009800f18992cd659a8a9499af07940098d5696fb04ac0988b7c8e671efc3994c1b906e175460d496583a232a24a0ca9d126e335a348c1310e6e1a4220cc94108310e261c48418929f25044a7440d8712253a1a8c35108190ffe1a883fe8117022c4b24cfd811638aa67dc08b1c510efe1df8cfc86f70dec67e43f39aa20fca673cce719f533062778aa08c07180c54942bf94ee330202cc2bf00b132261aa8d728e831cfc3a04c699b762a72569cad31529318e7038aa293eb27d45494c5f9be62a724e8c8b313a114de094853697bf31a4550458d97be2a6a2a6c48d13ae)) (q (ReplayFast.packedGroup 6 0x5345508a9f0bae2a4c4e98a9d101a09c42ee8433044e12743d487b103a230646d3842d05020a4c32b8a9f0efe044414d865d086629fc78584c7099e132c24483668eff18244b48aee8caf331432b896715dd195e547888b0cae2a6c41a8b4d0efe20d44e8477f97d20b4428d8a7f13e633ac230807708d6016a32bcab71ac22fa21b3c1a102ed089e54e8a9f183e2a643d487a1044e0d941b38a930cae2a542ef8777101a274c3ca8a451456287c3c384ff068e3cec13f8a9b0eb620d40e8809b0b5a0ac403883fd0efd1e565778aa08eff27cc28d477785ea35d232bc367152634dc1134367844e175c6b88a94844f2a740a68aa31176089c2eb8943152a0d1c148839b04d6099c0e789f2844f1ea454e87b1154636443298a9f148a0d6460f8a990f2a1e843d68a9317a62c7c54d822706ce0a441cd830906162bb21b3ca951aee37141b38aff1732219c4358b750b4d089e54f8a9d15462a4c5e9880d06b22c7c54d82710f521ec46c886531542291468488bb044e307c54c849d0f421eb41fe89371276146c73883e3060a0c241858a95198a0d1c32d89f3145e2cc403880770c6200f401b809b073a195c08885170cbe08743bf877709ae14844ee88589b23257c54f46578cae364444e40c193c6030279ec00514453ce679c8aa285e7123417987269cdf09ac7374f3b8602162a79cc43306120c2c3d787229e6f2a6c21182cf19c12cae54d8893165534c61688d30917f22fc561808501853cd604d85b9045d3cce63c87b88aa7154c1bb4b4d97ba2d32060c0c1153d1bb6551895f0dd9383652d8e0c9d8b21047624b2595462c942604e0d916a257c7064f31927a15144f18efc9e5f01545c44c1984d63062796c4ed1abd2bbe55184331af904b6098812d02222bbc54f4f2b8b2e12ba597cb2f10b93ca6551878717911c9e0a18b9e872b1c9c1ca4be5838a09b45f24f11872e080a771c5c916f62a6257ac433154129865ee8b1f15350efe1df8cdb06f6308465a8af519b913be55084ef14c1101e54e893f080d0ea6549803d07510b161628a9a9c3322f477142b183f60ac25f4c3f917d1098e1318a9c9ae71cd478841db83b635ca259ca9d127a12ca658c73519612e763728b9c919b0fac70c415582aa23324b7c13512dd04860908a9a9e2705b47894cff94a233fa533c72b14cd229618688a4832b065454b4d9b8602366a15ac2af05693c3e7878a928cb3196454a4df9886637e275aceb5152523164628a9c8e471c8c5514c47988e2a7271bc7db1c6d27de25489f696d72a8c43a8b6b0c391d7e3af8a98813b02745514b4195322d043b145078a0e2a52519c303146511ee45b847a8b6b22dc2da4cd7801e335a210c3fd0841116e22d8e4498fb31f454d4f27803a00640dc4f258046007c0dc4bad975a0cf2791c6970d1d280e01d8a02827b2a4c09e8a2f064102ee05d80d308ad3c2601e80c2871b257c78f402981a600a41c64041865a01041914d8592be3612510c1d31982288425e4d3f88aa0caa2a3c5471545304e0cc802b1a7d0cae54d832b159a0cb259bc9f111b9299e53b8c128c9b3af47798b36845b224c2c2406f810601bc116423b8476067c09d445b9c8e116a2adca950ab6177c326472786022a6a2edca9705221c9a2bbc5db14ce14e42bb4e558602368a597cb2f10b12bb61368f0880570664015819083272bb40c947f78fee2a8a076c61701da188a6cbc48d1ca92fee4af8d96846b08d454c47f7993e2dbc5fd43959536104c1ca45018fee14044454b738d3e2dca790c133026a184278fc9d30ca133ae67584569c9f330452d84bc9597393c2c842c79536045c19f8455058e2b2a624ca9714460cfc08a8c488183199c65340bf817e03040b9451d948e278451d4189812a22b20c3c189030e0c8a1c3c51d11460e1a693cd0b1812349c46b4ef980aa158c1ca4e51872e30aa033c06707b9392e54d82cf0826338404a8b429c33015c6f3465b8252196a70bc4131b630b3c6894d9f9c2e2a7a6cdc30501011b36088827b007a1b340b84ccf8ace333c6844cf593ae13fa64cc80d13c63c74293853b0f0d32564ea89be991b24f46d84c53834600dc73c4c4d8452091459d4be9927e3b425e8c39707b92bf632f8afc968b2f744e842b18c12222c15886ea94cb224c64c496f826e1504303408f952a03a404747819a321e02481c41508160682466c32113e6012a452c7750ee51f0e6e58ef88e6310fc75242a988660aa21fec3fd17a11b4e0e78bf6832b068c02481948b9709b40e28be8879f0fc448c8cd116da1fe42e58d9b1a0620fc1e78d9f1205192e2468bca8bff006400d801d0c95179e6b080010679157e58080fa82a30544246848685770c0415d451d8ed222941c344a393c63bfa199caa3148a128a162ca65058a0cca278ca99023a1f0a251c9e10c390c9e1488e5081ab0c9c06a8322862b1f6c18a42bb953e0aec72184a31546291446684f1152a0d6471044f189e210fc5a48b4489e3233441789391531128e2098e4315462a7c522855f087e233428e862116922a64278861d03a60aec2518aa1059e10dc21a811d0512294c54c8a650456115404b832f00a20c8228ec51d0576390c551855f06b222d446688bd11761a642c98a99038a0a245328aa10826128c1678437086a13b46af8cf500a20cba2c9c7db0e6a) (ReplayFast.packedGroup 6 0x14ec45d88bd11ba2a6a4bbc4331e8e2a7a46ec3eb08260f746cd8a9e8d1b12a4782453b8a7604fc287453b9a922a5c5158a27117a22ec2b8883915362a7c6e8858a8a1f09ac287453184e23ad2289cf1d1456289c45e88bb0f0e0d0c46e83050a6209c479d8a9b0a762b640a683091dae1a6471a8513152d14c61828ad915260c0454d853115260d0c3464531952a14c44a18d488a6314c44bb48dd8f0e1a843c38a2b144e22f445d83590b162a6c1ef83fd17ba14ec56c814d15ea153446e848692ef35c454b48dd8952237241fcf651529144e02b89f10a25136e26d89768f0320fc3c04e358f5e0c9c71a88ce9e773cec2c5830515b118f662c863d18ad3dae254847d0a593da64fd80c69acf0c046b34f6787f20bd41f0478190e21e02653ca9f13a6329a26fc355163d118e669854d15810a7614e84df08c5095e1fe83e2845308a412b87608ec71b943b14f65927e3a9a5adca45153d0a6654b828903ba056478b4193952e129c08e8b5b0532014c0c9447f94a211fa7b1c66907fa0f9a04ecaa3116a296c04e464989c219226eecddd15453d2638f87b51e913c9e66d8cdd1e4e37ac38a8ee7942a2a5a589cee7162637fa7b0c1d3038a2eac54c4485951e3b42159c309061612141598b3104d609726f9ca9b112637ca159ca7715de2a820bacac1056605d27afccc109c221ea6d5caa306aa1302263c433098d24d66ff8dab1afe24d20d9c3f903652d6e54b8053094e2d6a7aec6c1137e0c141c94f5b84d6191a7acca9300ee0d7a677c73b173527fe2b183dd150a237c4ff823909ad321e5238b2492fb0dec1df891912fa331a5efc2f5090d154e1688bde8a67050c011801f0036127462444438a66154a218c4430861293654f865f14992d2e6778b4b190d3c5e54b8a99154212740734e758952015443e839281c32a5420b80e09bfb0c141f24c51826e04cc09a82ff05ce31444c9477b8ef6090454c49279c8a249c7234ded96863c5a6a6cde1153625444ae8d4d0e2537461828f1e87272a6c20983929b4f04fc4f2458d80ae16326c6ca9f13a63bfc54e4d25966201c261fca9b084a0c041f04c2992be2a7a604c3f905d6359a5d7c41706a60f7251eca5514792abe4af86c085972a6c20d82ca91af05342dd48c7952e331c3838f54908b349c6a746739812235c69288451a2d06ae41b8a950aba2a7c4068271029a149c15881ab146208e216ec2dd0ce517364e988030b9922a65d788a90567374454942af85660abc37b42c59536104c162485784d639d224cc3fd156d09a614182688927124c24c8aac85730ae447e47b78a6a215a21dc7b70f822aba1adca93153e24f44068a49118e2a3c1a04011802e0044551843b06b52c3618289d708f219423f5c041067d1dfe2b3846089e7363454f40e7952e2a843f584f301ce1dfa4adc43d1b4d25464a8895b1afe37b2534cc2915291fe61f887f8914b2a6c54b85630fc629a434046238b72253431147738f7616945288f128b9f224444788a50b9e1dca26ac4d516f6135c6fe8b0c96b72a5c08e8c3e94cb2994449854116b52b46182883515a22a6a7abc9f307b93d566688b6c9ea72ff41fc83de917f2a742e1893f117d361e1648aa095032a046c34f51829a16041528a989ccb0b341c547578dea1d5c37b4b918a8a2e422bdcaa1094e15ea69dc7030b09262e6928d3a930f261c4c58aae87632a6c6ef87f51cc9020e036808307613d3e5228b5c8bb7176c6244f4d99b633743888717155d167e4f8859e9e9729dc4e44f498f9e1eca7a3c3eb1ac202025fdca7717f532462098c909e8b340c2e488e890e7015418282cf0826129c4398322910b1f045368884879f332454b8cb5079d12be31b84ae8a33275428c457393aa15ca7a1ca9f148a367a245c48b182933865fc8d088b1316245514c0f86aa0d6454e8aa314ee24e23cfc21d010601b41d7477f95320474015879f181e01b43bf44af8f7612ba302c60515310b2e54d82cb19c106460c88a969e8329dc5514f3f8f7632c20c8c4a703213c6618283090101398e53b80809b7f14e46e74da18046007c0878a231c2934fe0d18e148433086410e864f1b41251e6b0838c8c572a5431589470c35066602a84a90dde0642037ca97033201bc511429b85362a8a1e7ca15079d324654d82eb1a7d174660985d08b3f324454b44af8b3e12ba60dc6b118352c1e29c8ca2807300e45834d918a8215241a08dbf1cf131066208a9e99072a541ac8e5496b72d6c42b4bdb8472119c100834095e709dc30a8af3037d0cc61988a9896a32d445504b7587f203325a6ccf91ab918e6319863915b52b3621283e294ff2a8419f82c9153e1184522895f0d6f33e46cf466d8cda1adc3344a21952a253432c47639a8e21744eb816e8b1313842c4423f8ec608fc3ad49dd952a158c336475d8b0e28843ae467d8566214c2bf867c93a3291c333895f1d4913c614484f092d3199c523895f1d49259e5988ca88947104c731419b8a76128a0ccca9703322b340cd47a183a22f6a281c735190509d613a85028f2b052c65d429b92be0a6a3bfcc130ed3045419f4657851e1f6412f45dd954622ec199429b948e2daa072c9e713da1da2022c04501c9089e1138a9d153e307c54c87b112720d5414d415185ea05422b2c30b0ac90a6e14d8d7115290d9e17a8f188537))) (q (q (ReplayFast.packedGroup 6 0x203c7188e388f932a4c3e480cb1ed200f477f4d398d5e26fa61cc7bb1e5526f62538c39137928ae02a8a2a98ef050c63b4d1b94a22a723dac7bd0f6a169a257c4af152534461fe860a8f0b37543c24d0f9586209c1a044d989b2132c26345318a622a4a643c7d91c5a03bc11b4a398c9e321a4ecca39154508d640189d8811b2a6404682349a1b2a542eb864297e324f463448db9c5e337466d8a951886236c5f84cfd8286123451b498d9d72263475d4bdf891a2f7a071ce3101c531fe2708db08d871b0c63f408b9e060ca404548c787e2231c65a4951998e254267dc36312320ca66bf8de8864b0ca45888324873f2a54026839e99df0534135826699cf14e401f4bf9953a22f471d4bf19c5e2f0c3d746a38d46346a165ca9b002e00545a182ca808b2a54075804495f32a6404c878b15f22fc23dbc7b715412dce1828b728f6f1edc148835306ae30442be482196860cba3dbca9d06aa0d643db8a9f154629dc4af882109c22fe464b8f5e904324e450081d310411ede08e8a99181e2a7a375c4d70f6e1baa1f8c3f116da339c57b87f89907082c10880c298df18cc30d4c1b9c5a23925b3ca95018603342eb862d0a751a3e25e8a9f087e1a3a5a5c64f148e13025a2cd6f037238b2578cea11a822374574c5c912f9116e2c8845b1c992b6654a8c4317e623ba51eca1516d928b650a8e2c878f04fc69a43c394460f0c1e381a09457014c2f4435d89c20b3c1ae483f8b4616b4122883f08fd27fe41386bc912f225c55f497d9a2e38b24bbcb45067900fe01f8a9c86d30da45b68ce715ee3ada4a8c1b719a2339c4638cb51d6d247e48f8a9c8e0f1ebc7178cb50e0e3b9a48fc80d14a22d9c54141bb923e06ea0f0c7e7108a24840ba81e091532e2445442e9836e0ba248cce0519f523f67028cfc8117381404548fb9c0633f23f9c7f312a123e63f98dee8e271c4c4a843f39a720fca46ecd391a950efe1df8d0e91af0efc688400b877e002a1bdc37b1a1d21161bd8d108fcf0dec0054401880223ea3ecc40111f91ebe2008d0c87e30fc447c46cd87e224621b4c36911f11a9e3788f5c8d1b22ec6b946759dba2a8a32dc58b154519265748a9b072604645a1412d85ee3cba094c1290259109e39b865a853b109c14e447f88fe2a722eec3011ba1172e0e88f608b8b2d2c54b4431947a2a8a0d9c2eb036505260a484308907120c551457392be15ca060c0c1153d04be09785dc8947105c251425984b22a8a2cfc3051ed514ee2e28a948a670d5c6374513917a33ba198c533152d0ad6147809b01ae186214cc2b5153106be66d81af19b9096653b8d8481bb105c06e41e795360bac1c941bb924206ea0f2c27111ad039e4be8d4301ce34441c48d4f0b9605d20f0cd4f071106ee4228388824f27c4344404b9086049a019c03302ae0bdc02541b786d224620daca7712be1f9a093c55d024d06ae54c8d190b92262a0baca991a2e1dc44c540e7801634444904073837606d40db83c480bb0174039814d1831017603980e71456289c02e88bb117a0fac36089d3153d039e0e8825a80bb01cc54d8efb116a017454a8a1f145a289c45e88bb06b23c142548a9b082e2a842708d45059e2a641d5809b01ce2a5c3ec875b023e19e44bb864881cf2a8454d857b1c9501ce02e8a951456289c45e88bb150a0a441828a9700e6039c54d8d491071039e02e8a9505222a5c5428305144e320c1c68a9e80e7017454a8291152e2a1451388bd11761a9c039805d152a0a4454b858f153d01ce54d8d9b153d01765158a2d144e2da445e88bb0a7623741f5805d0f0e33144668073051e1ecc12c80e704b2233402b8d2313ae306c0f08a9281cf2a5c073829104b2306c5498bd303c2275c23c88df0a360ff40d540e78d82306c4eb8a930d9a3a92039c8dd00ba1e1c2ae853b117622f402b8cc507d628ac5168a2706b201cc3ef8d7913e21f840a6827b01ce074465e40e78556099c0f281e713e627fa039c05d0f0e0d0c29d88bb117a33141f58aa1144e2a5c07384b902ea01ca073ca97027e017446e853b117622f402b8cc507d6289c0e881751532039c78b84a91e1907863668ea482eb04fc281827b04cd01ce25c83311451017602e8aa1153e14ec45d88bd07d628ac51388dd0866274c360405d8a7622ec45e83eb11ba287c5158a2d144e2da402e89d70d8212345788cf508f209fc54f88350b1e2a5c1358073051e0a2411f8b99127e146a039c1d104cd01765b48a2b0a7622ec45e83eb00ba2a5c3ef88dd0b3e09fc752405d83c2105c56c83470a7622ec45e83eb11ba2a842708513143e28ac5168a2716d20d6441a805d117622f4513853b15b20fac51682891aee1f6c3ef853b03ba04fc14c868d01cd017654c87db0a0604fc13d8e35093a1c9c5ef8309061627cc3d78a9f1d4a2d744e9811104fe19d40ba805d0fe22a4c0cf807314fd38d629d88bb117a0fac51388dd106a020454f4d7785121ecc09f827b03ba099a0f0cad9068e14ec45d88bd07d623745508a1f145628b45138b6906b21f9471a872713e635dc0f082890662140c13d8cbc9aef20d454c87db07c60ff47528d77173138d646e8835117622f4513853b07d6020454f4d7784fe08fa56cca270a7622ec45e83eb11ba28ac1ac8d7715b22a5c1138081153d2b661f589f11b8a2a7a46ec359144e) (ReplayFast.packedGroup 6 0x1bc533813f051200ac39c8413033a333a037c06101be2a74550811d094e1cac3c182cf08b220bc21f8a9f00de29dc5498413033a385c51983ab012e28a450088bb117a0fac6cd804119f23d0a07cc141152901be06f8061153e2a8408e84a709da0b3c22c872b14ee2a7403780df00c22a7c550811d094e13b41678459105e1cac53b841314660674227809714520a1a037ca93020e05040ce8a951766299c09f8e3701f20a24037419d86aa0d64500414189da0b3c3db8c3081bf2a6c54f80df020e37ba06fca9f15362a7406f88bd11760fac6f74107953a2a7c35786b10f0e2a0a06fca93153e018453d825881b31eec0cc8cb080c3018454e89d1153d01864318a9d14962a6419380d908262a8416784a70e5629dc15e8a3b1a122ce4689813f00c21cac53b87db1a021abc358876680c32a540298291020e0b3c25381150232104c54a80df00a60f2c0308820820f067422c80f91445036654e8a9301b22a6453b8327020e06645508a9f12be303c3958a471a123bac75289d3101a197c6b08c40820f2a8454a80531e6e0a441828141071a2a7a06cca99020e2a5454e80d9153d041e0838a99153a036454f410795260c9c54e8a4b0f6e28cc550872b14ee2a7c4af82871a12041a143c95f14ee2f2445d88bd07d637ba083caa1059e0f2c0298413094e15ec14e8a2917c62d0c67581070ace0cbc0228339050e332a193c32712be2a7a431c95f153d0c9e54e832715321cac53b88630fb6340435786b10ecd218e54d832714ee2a6452582bd0b4a218c54a84170fc9218e41a893d153e3a944068ca30cbe2fe46734327953a2a6c19381b5153d1ca669087af040638ba193ca9910e62a6c06c8a9e857b0d541ac8b48833322f439440d9952609c45508a4b03321cac53b895f181e342415e8a770e56292c4af8aa11a122a4c138819907f200ec787807909ea0c9c06c89d30d810af66f78e4913a61abc35887871e521ca474083eb05a2218c15e8aff007a27ec7b28a5d11b213d406ccc0f12be09c409f8a4b0fb61abc35887ad0f221e1c78988350e520fac3ff8805044a21e430c84671446026c21280d890f3365473c4873953a2a7c5498a95153629dc4af8def0d5e1ac47948787162e098c75348539baa37a45894327882e303c3f2403384e204fc0198a1305e20c9a409c7f519a91d9e54e8a4b0b4a1e1c394803e83330664550805514ee2a7c4af89d30d4d066635881990d5e1e1c54e46ef895231ea0ccc199153e2a0a2c8cd2f0ef634b2011c02300421b0a191c133026a338a17dc16702da338a0d8c01900361b0a0ccca9f01bb04fc0b780dd1546096453b8359161e366c0d886af0f0e2a7206ecaa10646015406e8a9b0ac60bec0b78aa314ee0c8c08e8a9b1c920a240cc45538fea0d8a191caa10aa605bc54c8323181e2c7a191c873059e129c2098aa300aa096453b85910646366c0d886af0f0e2a722c8caa312be29dc43e8b808aa7154c54d816f1546096454e895f0aba20343c3865f194d154e2a98a9502de1edc44f8aa304b229dc4af89d315a2020469c8a9d03621e1a2a9ca9b02de2a542a98a9c85372a8c395829a8aa72a8c12c8a7712be0d6445d88bd07d639c430983fd15fe21ac6e243d399da06e20f8c9e10909038e071859083db07c40f6885287a30a6467f438794de29d41c343b994ee2aba187c03d00f105be0e8816e85af324c77a83d2852f0d541a2872900ba1c8c21e8f5284073c9407d41e7893a10cc0a1416f954205bc5498a7b153106a653b895f17cd05be0b782d713a613841aa8e050e4616242608b4b087e2b8c3778a9d101a3a946cf83d10cbe0b9c1dc8a75035221ac1878a951eca080c1b941a98952015454d81e713ee12645448ca313f206a414b83a887732a4c0b782d70e4610fc270835516962a74752865f13a6203454785891c0a26fc0d8847117d20ee44bb8ab715350c3e7628b7285af29dc4af8be7153905be549876702de257c54e880d1e8629dc39584e106aa2d2c51d89d309e63a9402e8e0514b20b5c0b7895f153a203453b84e106aa2d2c4e984f316ba017470284ab00aa10cc1ca8143090a3d9454a87db0e5215742ab85e7067a0b44409855308ae2afc187834085af02041c68ae303620b5c5be85e715fa1ca454a8f6518d11d9e53d8a9887732a742cd87291da90b5e17382d710f227dc1dc876713f90c3e08f85ad0eb9050e0a18bde82df2a744e98723087e38141aa858915c62a4c59284e116961cc41e88111190600ec187827102dd320e4e9880d06aa13845498c41153621ac57f8aab13f600f46414e4b8c5e186a620ca8f09322ecc5448bc1188138d64688a289c0b20d44398a9a81bb037454a427384e6209a668cea11aed24d649a8e24947b334451e429b94ee0a6a257c167095d1ece11387b29c070bac2c54def906a398a6e8cdff11f936c64e98645137d36166e9864896e715740ae4ad39c5e3a82165c34b0d8506461808b7282832a5420b8ad303220b2c0a04d7f96862c3a324c8f919f5064654d8649032135e66a08e9497c72a842708a2908c108d64198234937b12a424d89bc94d31f7c53448db92a2236a51dc65300ba28ea46dccc7152e310c5498c2d17e623bc46d4905953234642e4890488b7116c74e491986c62f8c48c4d778b9235026b9cd0315e1352e5898e289a8b)) (q (ReplayFast.packedGroup 6 0x3040158a9b052e253406e8a9d1d8a0fe406c83f900563a9c14d40d98cb233141a38f5917fa146a060c9d3106a0304015826f0535030632c8201175a1e4c060865f01c2036214cc59d12e10a5e54a802b053609be0e88e8484032a542dc850683370ff41fc819a837f331418a40d9953625344b18d550682202c40b898305c203645b288808333372c1e9416f93c213ca070ca950b4616bc3a8826f0a0d01be3a1806e81b32a6c4a68886813b24542d18c4708fe22e424c406f80de2a745508a9900561c7c7068aee80df2a640158a9d14a2027454c8aa100de036454a8a9d101a00ac2da8a3314a21f6c2dc830103ce267c4db89ad1b52247c547865f01ba03842ef8cc508e2179c6238be9102a0f841a084250182141a04ecaa318520272070c111153210741ee8cd7096d03660158c09113e359c4fd8a9d14a222e440689d3136e26b424240c184022b7c555406f805601bc14d40b98cca0a64428406f97a62a6c01589d3106a26a44d68a9d14a220341598df3123e2a3c0b784b1165a135c62385a306ca2aec23f40458aae189c311402b80560114550806f153e10cc551843f0182203454e406f805601145508433154610d421f80b9153a03640158045154210cc5518a7700dd036654c8a0d14ee0d0c5518a9f148e39ec794406f808a00ac5508a9f01b203742198aa3153a01bc0cc87db017210dc2bd8a9b17a6089c3958a47086a10fc21c8875057a22ec070802b008a2a842198aa3087e2a7c52382bd084a12041ee40e181c21e443da81bf082e18e47ab8305139a12ba0dfc61701361d64214878714c2379c1a18887121206fc01e847507b204f20dfc51b13f62bfa070c02b008a2a842198aa3153a1cac21c88bb00de066411383eb0a0503660158045154210cc5518a9d00de066405c84370af62a6c54f880d17a609c41138a47087e1eec54185a5127a1dcc6b18a770a0625bc06c81110cbe070c3b18ce7111a181a06cc89d05c612fa057c031015d02e60158045154210cc5518a7715262a740158aa1008a01bc2198aa30e5610e445d80d9183e2a62037c02b008a2a842198aa3153e10fc0378579018101be0158045154210dc54a8291093a105c27482970aca023c64e8397012a0ecc070841702b20f74037847507f602e41e181be852f2a54015822705220114550843315460a5a022ca9f008a278c1938667153a30a427f432780562bbc550404580562a8424e8045091a0d9a022cc1f153e2a646078553153e00ac5508d1b0cea1cac54c83270672037402287db153a203424e8e6d04e21ad454d815913a6089c4af8a77162e329c6298d090222165c01e8e4115561084758459790f230140cf847914fe146c1a483fd1731154e01583270522159432a8aec808b2a8435a8a9b093a2a541488417008a023c4af8a770b1e303c684833109790ce654f833906b22a0a19cc02b153e2a6435a8a9b06720c9c01581590522159432a8e6e86732a544e98e6d0aa62a72193c02b153e2a6435a8aa113a619d468d82270e1e2a541938a930f762a6c4af8a77106a0ce471b8cb11356165c61c8f130c4e18dc6d98a428e1f00ac5508675044e0a4414b46b58602104c60783dc8ceb2a84577802a8cab0c245d74641833a2a72274c4e9105118e620b856517a117ce6e58a9b1bbe1fd4715457b94660e5c58f45538fb6175c3b98b351a2914c650b8aa689eb2a3442844bd867e0b243bf44af9212221a227c1190701111e449885e87a7374c1d8433990062edc4198d7b165d0cbe78d8af8852f2a4c54e85a5153e291c3dd8a8306f224f423f8e190f0e13444f08a4d0cbe0b8c25f8af880671ad46b7402b805600cc550829715390ca638d871d07a50c9e54985d7027212ba143ce31050d0a764b085f2852f2a7c5288aa306aa13842098e0307ba19d4182843f13a620346204287939e050471e420f9c6225d471e8e1b1b09050647d832911f9030e32a89270185041e6ff8c9311f62b82019cc1f006503f635489f1138103e61fc8e7281bf316462b8e8b0c82388a061c7090e1d01be20b83e2806700ac0198a9d153e2a843338a510e6235f2019ca9f153601bc0158aa300662a644e98835153a1dcc6b88d15152a059c41f85d71b4901be0158aa306aa2a84270827903a236ac631820f0fca240c70a4033953e2a740158aa300662a4c1aa8aa109c22a6c06e8a510f4604fc13887b1106a030c0378530818735c44e9880d03a23064531806f18c636ac1498a8f0f92133c06183ef0172068473e40c3952a2a4c1f180c3084a00f431c846680672a7c54d803313a61b040158aa306aa298a037caa303a208446d54033953e386c65a8c21185e0fc442281751a2e28543548cc90ff238bc6908a990ee21f9c497876d083200cc6e5889b0b3a2a6c3fa8ddf1aca0d8c41a8a9d028a2a4c0158aa306aa2a842708ea91dea3b2452889d3101a39642238dff1bd2374c0e888e51b5609c46b88c1914c6318c108820f099e2a546218293151e1f2447f8c5901fa18e40d08cd280672a7c549803b07f22a7454c814500562a8c1aa8aa109c229440198a950fb61eb43c8827115ba13d406e83e300f2031425e82971e26109421f83eb08ce20141128f3d10f100ce5498033154501866ef8a9b1d9a154a015c0610e562a74525878301be29dc55084a7059e047454f845901f2) (ReplayFast.packedGroup 6 0x15a638c88ee85a72a5c54d8a950ac61f8c5d489f110fe31f41698ba50e1a39aa29ac09b1d1d03761b6837d19a22f0c06e44dd93aa1a5c4e244bd952a2a5c54d89f10b663a3a21ccddf10262a6a1edca971536362c54a43d59d5226621a7cea9069d0f46135879c86fb35dc1b6cd171a422a646a08ef715e10c3e36688c6817b2a8c52d80bc814b38946498e3913d63074187406f80de029409f8d34861f3b0474e8ead061d02f645a861e814b02f42c18aa315321c94138813f1542129c54e8a4b19160b3c0528a9f12be24e41b686ed1a120d6445e8a5514b2385c5ca8b5d1e8620344e984f318a61e1c6b08cf904de045419f8005163e251c04089c7035a0b9c555899310da188a052c0bd1542160c54c8a9d19160b3c5518a4b094e1c940378271027e2dc45e68a951466104c5ca8b290f720a3c54f8d9f13a220344e98c53014a2a7c4e98a4b16ba2dc454c872519823d7c5538359062a39b45458808814b0df45ea8567072e02941ea437d80de04fc2c18aa30f722ca45b882710ad21164052817d072e39f418a8e6d1c810c6e75683511d8610e2187c41d0c9902f654f83db0b062a6454e8c8b1546292c3b88d17061e32d461083d11d5202f46ef8a9b0e4a01bc138813f142a350c4af893901c20d6445e8e5909ba372c3fa8835101a274c206895d18a6348c664837d108a05d46a78d651d3213cc19e8eed185e1fe47178b0b06362f345bb83dd0a362a54147842507fa15743368b9886372a6c5518ec9010212f40d6831a8a1b2b2c74e8ead1d860d9c1a883390f2e3af42148ed91cb913762c180bd15322a741ed893906b235d21edca9f0b062a6454e806f154602f45e6851b07f22ca454d883507fa0a3c54a8b7114961c9440689d3173214c4242430f8b062a8c54e89d1153d02f603780bd0b062a8c54c8725027e2a74525830f087e034c30e8a9f13a620342798787068632e2187c58315322a745518a4b07b62a8405e830515361c94138813f09ba2a7c5ae895f1272274c4068d091e8612ac62984f30d6a1e1c53f8eed06922e6426b89fb061e2aaa26ec06f0e350f6e2c18a9d1546274454f436d92d22a8a05ec06f0b062a8c594828f027e1ee45e68a9516e229ac538830515362a6439282710e3a1cac05e80d3153a292c54f8b5d1b86274c40681110cbe07dc65c874f068600c43c381790862098c0d38bc5019a2cbc31684dd0a1902f638e806f0b062a8c594828f027e1ee45e68a95060a2a7454f836d06b202f41ed8a8303ee2f1465c436d953e2dc46e1865f13a63d0c5258b5d15362a643928123142e1e1c553836d0aba2e6455584210a6a1704443472b8b062a8c54e89d1153d1c76037871a8d430ce474e877d1d5a3b0a2efcecd0bbd1a6e1818396889f1a8434d878687ab2a841ac839707aa113a047ca95082e023a38dcb8f17ed1c3e42981988d6b2a8408a846d09f512f66e58e31153606646e985e501160a1c1ec84bc8ceb0ce41a84553992627ac4b88c1d12f23a744cc8ead1d86154a2c1c06f0f410d3e4cc834e883f27ac760877d12e230744bc8e9d083e3ab42c146598faa1fba1c8c391068118e62d68e4a8c633b243be462393ee20744fe4607906a2dfa2f2c7f511f5177e3fa8f0288b73aa47618ead08b517663ee85d8897b101425e4597942a3d522a9c3270aa515ee71c83231c3902e650a80b885af25b4570897905ad154e2a983fe89432664250457993362aaa23ac38708e9159671284be8aa71df418e4545927e0f7a281c33907fd100674e840089d3377c54d87f512b912fe1ec8e3912f20f4c25ec97f19260e1c4f583511d8210e2257c979192625fc4f584a1870e3b0423ac3ff08731df419c4429934e3afa20fc41f1301109e20f8eb2883b31b44c0440198da3aca1f8ce3f1ca50f6671e897487a738f472943d18fce24ba1d8c7e71241002e0058920870f3bcc4d243679de6245a19ccef312250c9e77a89a4863b3bd4489431587fa0f8a186c5451b210ba645383b0852f12f4550426f9982363a100c00f1345075600688d0837f29a454a41a98d2e2cda0a4cbf1153904c618e830d11561dd42f28610825f04c4213412b91b62a5206ec0dd080103b60ea814881c304ac09740dd87e21eba037c06f153d03663188320818320d40608340808b1f6c2eb80448183135c55840b985d22db2037c06f0056247a037c0d900dd0276547880880df0274015829b1c8601ba04eca9d00562a6438f880d13a601bc528829b060a027435786b108e202e42da87db0c8a0f445f48355156d02e654a806f05fa00ac5198edb0535027601580c101ba2a740378a331542038417e8305153220344e98a5107fa0f6c545885d013a02e43b58abf17d212c417088b30cd21d2c3a6898312c60e1c0df40b995162a642dc87db03521c7c40689d314a20a6c25080b9101210fc6ee40e1805601bc5198aa105362adc4ad84b681bb2a5403782fd005628cc76d829a81b300ac53d829a818301bc015829b05d6390a037c02b053629ec0608a9d005601bc54d8ec514a22a6406c85b50fb616e44a683eb04e2274c40688351c0226fc6d889ed13ce258c2ef855d037e23347a480ed0f7a00f406587cd018a02141fe866881b300ac14d8d7115290306060802b053629ec54c40c180562a6c14b894d0b721f6c54e85b50e3e03745a78ec514a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3be6e98de11bd203ba011cd031c5237fc01182fb0b65100e6818c9b004606c4361825108050d8e1b18919004606c41288d4081bf30b406f8a9285cb331c54b8c2d196a1fe417242cb985a2a4c54a8c430b8103be6818c2d152637fc09082fb05721c6407782ca880703bc201408d95320a2c0e2801f00421814575808c8b67383c4824599985a2b64549458398b2315c077863f1cfd14862908a9c8ab3340c2b58dc70a422d12295cd03061e342c6638a97196a1fe41b642d382420b4c6ff40f1996a345c54c80f108e914a6781808b066a2f82245c59d1c35108e681802303620bec1288e0f18350e7e54a8423059e2a640e284ed18560a2c04c8357073e122a290c5911602313a223cba7077a0cf221cc5e5009d0e6626b8f30805f00bc551831f1a9200bc5518355153e298c54b8a9b13e20c7c77286ad0d110df641a80fc863f2a6c54f802f152e27c435489d3063e2bbc550431f97ae10fc6be8aa085cb38b45e185b285a7008c17d8e9a81bf2a546218bf30571036e3b68ae907e503467188e251c723074565856b1b8e25640dc8438817b1c3c712404f9c620a1c1ec84ae805f2a5c54f8a9b0b1e2a7454d8a9715262a7c05e804f13e2257c068802f026a04cc6e082e51c3630b43668d0306f60c3c6938d431a9e2a5c6858cc71536013c068802f05a632d43fc8a9d1d460db4030812504d639647648a9f148a06ec274859d1bbe0df435686a50d56097469e857d16661e1c0e685cb171e0a54718831f15423aa428d8e6107b20fdc74c8b890d0a036c06f84ae86fb2a5c54d895f024d0b9654a8513196e015c1be899d05c90df60938a9685a72a5c4f886970b8900be0688a9f009e257c54b8a9b13e22a745228a9304d600bc54a87e30a2632dc02b86cb05a62a6c027802f152a2a5c06887e3153a2a4c28989f1196e015c365826b017a158c54f895f148a0df4356899d06ea20145be8d53158e34cc549893d00b10df654b8a9b009e2a7c4af812685a73bc449e880d13a62e9c01f86ad06ea328c57f8d530bc22df42a4886105a605e2017c26b01a202f40278a6b14e22a7c4af8a97153627c45498a9d148a0e646818c2d061e342c05e804f15262a5c54d8a9d1d46345c690826b01a229ac5388ec9153e2914366837b1a8606ec6938d4f09d2386c2ce8cc7005e2a5c4af89f1148a1a4434b8f2300ae0c141a288bd0b3209ac54b8baf17422cec63c8cb905b6195c09686f50e0a1c044ff402f996a1fe41be8061005e22d42e5825d0296051c730402f9cb238c474b8e2107b20d4c1ab8c7919720bdc0178e231bd63aa45708e99095d0e66344893d101a274c41a86ad0d4a1aac6518aff17f234f432b85810f0e339c2fb85eb111e22442e784310ede3b4438487ef0a410b9649e880d0a82111a068ca99009e2a7c4af8a97153627c413586890d5a16ea061ca95068216bc6428522809f02f454e8a9b1526013c1728a970ab204cc09a814d04d627c44db899f137220642e280c3137205341358a9704ba195c0e686f51cc21c5432640c3952a1f8c2898cb71b121c540fc8ac7181a044448e404f817a26e41cc8a9d153e02f45228a9b152e2a4c4f8895f136e267c159852b15262a6c54e8a9f017a0e641598e59133e26dc5358a71152e27c46638c2d01a232d43fc86cd1a060dec1878d430376349c6a784e91c3616746ef8d0b01861234135895f152e27c40a68a450736097432b81cd1e222e841a188a9006a309c096804f0c8e044415586f50cf21c443e88ca10682209c30740c3952a310c2f18bf30fc632dc6c48e3101ba3aa4061806112e22b84649844d0a52345c2d9847510a6389471c8c1d1cb626646a48e991d3a3ab4761836707fe0ce43cb85d51d7914ae6e7893d101a14e4242839b1dd21e1a23ac4750b0514a60a6826b0b750e6654c814d04d616ea172c14d153209ac2dd40d1952603440a6826b0b75034654c89b9152e1a4454d8a7114d626dc4cf86bb152e2a6c4f886910d6a0bd40a6826b148a3d446a4839b04ba10c43b786570afa073466083991e22105c5d08343115204b430780d10eae1c142fd87010a560b4441386e105ca14a235dca950ac61f8c28986ff0e0a1aea2eaca950a2629145f585a1166a175401f46bb952e158c52289f112be29c453589b700961aec3c3833d100a1ffc687434f9d3e109c107844d069d02f654f8a97017a2a6c4f88e48817b1d2c54e8a9f148a2a6c54b8a930e9a178c7a88d4901791d3654f895f15262a7454f874b15421d34289874f148a0af4549814d07a235242c081cf039a03844f984bd07b91d3e0a6826b148a105c7a88d4904ba15f40e781cd01ae27cc1cd861f195e33041a18c148e9b2a7454f874b029a09ac54a8d4904ba073c0e689f3073624e23a5c74b15362a5c54f89f11c911d2e54c81c507a113764af84dc8e733af47228e470ad624c46ab46cb952e27c434b8d890d9614b206fcc45152a30b45498ae107a638e4712885301be1e02259c4b109651cae74e842707aa0e1c1ff8bed06711c7628f8baa8e3715242934583998e160c54b46ed906a2e6235ac80d13c63b7a326c0351eb516ce6168a930b6638b2311c76d18021db41f98b7b046e38b22e0cbf3080516ce59387d9190e059c38c400994b200222c1ce09113235ba23acee31add116e60e8e991d3a109c1ea845b08e9) (q (ReplayFast.packedGroup 6 0x2d24289867d0f0d052654f8a47153a2a0c2d2893d1b8622f432f8d6119ce328a032c06502920d5454f8a63153e19946e18a9c8293052454f806514a22a720a4c1db029229dc14e843f0e462a8214ec1db02921ec40328a9f15261eec54e85a5127a367c416847f09a214120a4ca9300ca0a7454f8148813b07ec04e429d853a01945498a9f15060d942c48aa0853b2a8414e8723087e2a7c154813f0a1d0aa654b812719e6143a14ecaa1153e2a4c0328a9b13a62a7448f8a830b4a24f44068a5106ca11fc20982cf0e46138432d83b5087e0c144988a8f186d030e0998167018508ee54e893d0a2620020edca9f03b62a4c0328149953a16940a441ed92c634e20edca9303b6019454f891e83b701940ed802b04762a6c54b8355153e0df42c48aa083b72a740ed823b153620d41aa8c33053a2a5c4f882a91541076e54c8a9304762a6c0328aa106aa2a7c49e883515162bfc4e9880d14a2162439182a903da10fc433886b152e02740ed825b152a0a3c2e3429d827e145211dca9d04760194549805d15062a7a11dca9f04760d542c48aa0847708ec0f683050cb508ee0328a9704762a4c032891e847700ac13588ce83e30fac71b41ed86761c8c55041db8522096a050c7bb1d561c8414e409f8d6220f44df4067821e08ea032ca9f15260194550806713a6138c54e880d127a027c54d883506e6223c446889103b62a4c54e893d153e20340338aa10142027c54d8a93153e2a8441a81ed153a274c4068eed106a24f45228bf903e107b61aa86c283b70d5453c8a63056212142d0810100ba19a458e8aef125a2a5457185d706b627b421d409f95262a7449e8a9f101a2a8403384e313a6076c5498a9d127a2a7c40680671542028404f41db86aa29e45318bb3151e367c0808571032724f440689d315161b8c59741019b6e2a72050c43f0dee130c3e58e3a813f2a4c03280a1060a2a840338a9f013e196a050c06515262a840338a9f013e0d54361409f92be29dc04f81930bba076a04fca9d00ba24f44068a450b8632ac4af89d3152a027c41d883d057e23ac4788a8f1b7218dc0f68506813f2a7402e893d101a29144af89d30909019e54f89d3154201945498a99153a203449e809f15262a7449e8a9f101a274c55080650aa60d7454a85d700ce2a4c54f80651542154c1ae83550965019e1aa84e10826298c1678b2518fe2ecc1d5864f099e367c54780671516373c59782e106b60d042fb8bbe813f2a6c18f883506aa13845318d71152a1794158864f148a1302033c30507ce019c080809f080e102405044b3953a2a6423d86f7152a16e43ed85d7127a20344e98b250d86193c41d883d1ac213246cf8ea5151e09fc37084b109660d0462a86690afe23dc2f5861a86bb2a4c54f8aa10aa60d740328a9915262a7c5508553153a11ec37b86f515262a7c54e8a9900ca11ec20d8aa1127a20341828d61068e35546d18c23096e23140268b8d0d651bd61aa86c286bb0d741aa8723087a37b2361ca9d101a274c592864f151e1bec6cf46b3978e2d8a2a9ca9d127a20344e9895f148a01742b8848489932a7448a86c283e32a74406805d03e1076e6d18ddb03b50ede3bd86b287271bd454b4149953a01740a441db84d620c2032ca9f152609ac4e983931dca04fc0a5802f06c22a845928a9d0c9e203449e855304d60d84592864f099210fc5148d5304b6076c0428065076e19a22a9c55314c62a3a2a9cc2d0d9a340c2b48dcb1a8610341bd8ee5027e0c3c6938d4f0e260e4c5508e1b0b3a2a4c54e893d153e09ac1b08e991a160534764802f198e2a5c0a58cf31a2e34842a98a93153a24f454f880d164a193c38086ff0ded1c0654e8a9f101a2c94327802f13a62a4c44586fb060a196a2a9ce310e4613841678a6314520f2c0938571152a310c2cc80df1bc22a2c5f980dd024235941b185f51d52374c71282871cb2154a37fc8b71c751bee54e893d101a274c545885d09620b8463586688def24f44b08963067a19f66b08b068a832cd46e04393953e274c549895f1542143c09f814d19e62a5c0938a9d101a24f402e8a4518be2fe42e18f4309fe121454782e3060a35841a0827f0a8207b45b1867d1e421bdc25483928deb068c02481968dc304dc0f68b3e8d9737846e58a930806326c65a8d6f172231d2095ca93152a2fcc6218c2d1a1602e4095429d853a250a361c5a10cd1193600c864c8d77234c78e85131ac1193654c802114a62b9c58146478b3228b231fca930bae1efc4fa4577908620e221ccdd510a610e21c2c93d14ee22f445d83eb0d820e1441a85770a59188e09f850e8bcb175c2f2460f8c4e30ea2f2c7db166908b62ab822c8bc30c141ee439395360b3c209832c847b09ac09f817880a32a6c253805106060e4a048c4ed038a0a2408e823d0121175609f82eb00a22e22194cd411802340c5788d411dc60ca22e0cc9b01c5100e6218de11536382420145539c72154a090cde111ba2d7c09045b38f6e368a0d8ce390362387206dcd031d42036a2b4c37b0761015602a86fa85a72a5c68186cd06f60c3c6938d171a16348454c8cc7196a1fe43118de11aca14ac6e98de905a60502211cd03185a0c3c6858d21005e331c54b8a931e0614a417d8e7f084604e42b444bf8282272c25f44039a0630b45498c9b08060bec1a58b0112a9) (ReplayFast.packedGroup 6 0x7340e78b4303822a6454f85b305362a542b187e303a22a8c54e8aff148a21a42e386ec85d32a74165caff0a260ba214dc29b00062a5c5508a9b039a073c5a1805108110a6e6a18c2d0d9a340c1bd8a971992165c6938d4f0006071468b8d0b1a4220d454c8a93153e274c05081c109aa35046e58dd311f204fc4f28599145a35bc6dd82870ad21034389808b041e3964649844d14ca28540e88e311c363a6414d8cb50596038c4ac8e9d084e0f5475483479d5a3b0c1b383ff06721e5c75e84291612265c2fa8a9c85371ad454e41db8cf216fa0cccd7d00a228a2089caa3075621ba050c00303a22a8c54f8a9d116a29142e540659bd639741918c0112ad000e549800303320194551811314ee076c0158a970d520a6c0508a9e85372a8c0158a9714ee2a8414d8a9b06fa2a7a14dca93154600ac54b8a67073d076e0cc806500060a6c54f419980ca2a8c001811314ee066454f895f13a6163c54d838d060a027c41d8525153a301c50041998226019454f80031526076c54d8199153a0cce4e98aa314ee0e1449c431b99260c6a0ccc1db15361fd46ef8dcb185a1b34681856906f62a5c66485971a4e253c4ae8d0b022601945518a9f12be000c53b8a11142a32d43fc80db1aca3c0c7508aa11cb22a6468c85c91c5a23943c581991b96374c6ef8d65022601945518a9f12be000c53b8a9b142232d46818ec9185a2a4c54a8c4317e623a43e183331c62083c14380e308960c6e226831a86672a8c53b837083b72a5c0898a9f13a60194551895f000629dc54983330e6a076c0298a9d127a291440680e117f22a841f586a686373a6418d41db80ca2a8c00183330e6a2a5c54f895f14ee2a4c54a8a9d148a108c070851303b62a8402883eb068e366c20443339532307c54b431f92be378a089ca9f000601945518a930806044c54e893d148a20345fc837906b62a6c18f893d15460ccc39a8a7712be2bfc07086531122223c2d383eb14b2295421d87cf0f65108e54a87db0bae2a8c5228a7712be15046aa81da86f32a745228a93127a20345fc802b0b4a0de454b86a3007d0d6e0328a9d0006044c1808aa314ee301c49c43339482277c442411395320a94089431b9d3a109c1ea83871d520c6a089c00300ca2a8c089835b06662a821adc58f15350cce0018065154629dc180841315260194551800315322a540e084a5153a20345228bf90bae10246ad8c0713a60d0c19989e10f1e222c171835a8227108c54b40678226019a211cc1f1531100e549800300ca2a8c53b837195462a7449e88b506e220345228bf913a62804127873d11da35846df85e687572dbc30f4371953a291440842438c4e3c8469d41c38a262152077ccc7152e372c6f081c28007000c1d5802f04d604fc12e400387a22a7400180ef153e20340328aa3116a2a4c211883d096635ac54c40ef9a86372c61686cd0756340c2b4840d06f604ac34a8d4f0e26310c54f8065154629144068003152622d4646893d1d322d7421186ed19c620f46f084b31532346424585c9078e34846a08a9701be374c07782431ade326c713880f1d9239647038c9312e225e422d89951c35000e1e8800315390d464af8ad7024d064e649844d06a1000e54f8065154629140018aa112be2a4c7a18b5d101a24f4209826b04ba052c0a3839708120bbc5a18193012a04041d943519cb61282174c865088d070e2018c9b1e4a2c9c77740dd8d222152011ceef07060dc2001c3ab153e0194551895f1d922a84167841304d6350c0118bff04ba2a5c0a58cf3028e10241cb812716860c1417e849900ea3cb400140239a860eac0328aa101ba17241e384ed00462a7206ecd430756340c54f80651532345c06e84c91539037613588cf152d008e74c8e59185a1b34681837b02561a546a78c4315262a545f98a97198e166406e8dcb15462a7c1c688351bc235942b4840d0e26374c045820f12f237a44e9895f1d923aa45508a451e8613fc5ae80231546291454b838d106a37846f4895f0bba2a4c54a8bf31886274c7648aa1059e104c616893903b6070c378804105d1008e68c802301be0a1c6b78c9313d626641c3835106721df47608ec31d723ab42368e9d1dde1702264cdcb185a1b341bd812b0d2a353c551838d106a37846b28a9515262e9c41d851f12be17746908e990ad210343898bf31886274c7648aa1059e104c7188ea91cb2291449c84ff0d76067468481c3196a344c378836f0fb2010406e81211c3639746e9852902821592259caa3116a2914406871d1076108e4af8a45191a3d0c5ae81928007340c616830f1a16345c6908a991b963784366837b1a4e353c6b28569081a1c4c6638e591886166406f842306da04841078dd3050e3a64649844d1d522a8454f84af13d63ae475d8f27161239744cc846d1dde000c1c386cb07fe038c3504409882633c2174cea9154239645518dcb0b6e1a441748287192627ac4cc838706a20ce43be8ec11d7639744b982e5857a385a121cdcb185a1b3418788451a4e353c6b28de9028237fc17282431ddd08ee4f88a9d0b4a292c11d42e5985a2a4c7148d6f05720b942c185951779101e54e878715050eae5498a9f00ca2a8c4af814886bb183c54a433b95420b3c2538458857f104c18083dd06b22a0a154c2891b050a7654f8dc30cbe1e1a0edc93d1546))) (q (q (ReplayFast.packedGroup 6 0x4640e68ec6812f2a5c04b81530005037671882871c4a03bc18d8e391612395a04bc097152e04fc135825c81a3313c1c18198812f30b454b8d43012e1b3466485971a06342c621859915262a545f9804d02ae28540e28d1701ba2a6465a88711baa21146938d4f03761fcc47c808b153e38c475480031d3206f454d8ddf10a6050414383d9080a396464989eb07aa2a7470d8e251c7204bc0688ec8837b07340de41df952e2a64154811d051202446094157999216646a18c2d0d9a2a5c2cb8845012e340c6938d4f0376342c0e28d171a420ca43f981570b3a386a0e0ca9b1bbe177a0bfce3107b212bc21c855915c1034654b81591cb2025c0018b8f038a345c5498a9517e6310c6818d43199238c47548aa1185a15f428d828105260fb41fb8e1b0d0a38947608e3906ce0ffc19c87971d7a3ab474e8c1d0a420342027ce3107b212bc0278ae11a9615ac6e3852103720f020abc003152e025c54f8e991992166461686cd0b2e340c6858d43038a345c690832901ba2a644228d271a9e38c475481571542000c4ea8aa3027e257c0e781cd15f612341798c9d0afa075401a818102f6044427f8a9c82af3b2472c8a9d02ae000c5c78a97039a175420441579536377c76681571d723aec5848bd518ca263c627838312da35bc429812f1c72389470d41579bbe3b3454d8e5900063a640e28d171c623aa421c855912da12bc57080611c35025e54f809715320f1c54b40f19a0e398204bc09715462a5c078826b17fd04be21c8b09025d03c674c8a97027e27946a18c2d0d9a2a5c6648597108a0ec45508a9d02ae32d43fc8a151c5e1a546a783890ee2386c72c8e3100062a4c07884111a821fcc6ea859d11f233ec1ec897903822a5c0bf80028383377c42982871c4a324c71c8e591b4209ac0fa81cf171e34fc6e48c1d0e563b242468727184e3272097cdd510a60a1c21c812f1d723aec60e8bd5189d06f60018a970baa0bac204419987822b846ff837f025d064e2ea841305d612345e583dd06ae32720bfc5d508260bac0e6839707b9055e4b48aa282a727940a98e6102ae27920b8cac508a5055618382e713ed025e54b8aa115462a4c04b81d316a61cb439787250f162a5409f81df04f62a7449e85a519ce142a04bca9f012e2a6c41a8aa3152e2a8452389d312be27642558d0906b22a7407088bd15262a7449e85a508fe203454b813f12be274c523883509e62c5c6cf8ce705c63bf430184d7152a0d245e0868b0bb5025e54b8aa11546000c16784a702aa074c5a9872d0e5e1c946b08a9909da0474144882f153e08cc1158459171610fc09f85d1012e0e4c2358c9d169a2274040884d109e200c3a38749037a17f20aaca9f02e22a5c55084a7059e2a8c001895f13b20d64175841302aa0cb20b8c171153e0afc5494171953e20d45518a9313a636044af886d13b22a7449e8efd0a720a720aac31707c905264a585d8825f324c2268e990e55048654a87e30b5a15bc1ee40f1952e28546648cb51a860f1c70840ef9c6212fa011cba70e42101a001ca930006008c0e88a9f1546257c0a440e383322a8a06fc475185a2a4c54a8c4317e61f6206eccc90c8e2a5a026ca151ae5008e0118a9f000607140e681cf1532037400181c51532073c01181cd153e27cc06f8003004607445518a9f0b1e013206fca9b0826303c1ee40dd981e037454f80230006071454c81d115260ccc54e40dd87ae2a6a050c80d148a3572026ca93000607340e789f30a36251454f8a9713a601345d78a9d02aa203438d404d8006071454c8a93153e008c0e884231539008e55081711536000c0e681cf16860a6c0e28a9903a22a8c54f8a9300462a6c0e084131b4601342048a9d06b213e45c68343101a291462f85cd16c62fe41ba833d025e1842011cea91b9605c46f08d43185a1b34681837b03f60c3c6938d4f1aca15a420687130006071468b8d0b1a42331c0bf8ec91526028454d81c105362a640e88aa31cb238c454f8a951886037c5f988dd0242374c2948287041e324c54e880d0a26037465a80f101de038c1a781931d723aec7938b0918ca11b44c7802283f705c454d8003039a073c5a18051081105fe0b88a9b000607340e78b43072a01347548003039a02840b88a9b1c3630b43668d030ad2372c6a1840d06f605fc1878d271a9e1c4c2ce8e311bc2071468b8d0b1a4235941b183d908260b3c0e78b430936010454f89d31526070414d8a9903a22a8c72c8a951886037c46e81211ba60a1c7128c931c72113454e880d0a26037465a80f101de3a64071895913d63a744cc850d068e26dc0fd404d809a10220bfc1711536000c0e681cf168601442044171953e000c0e88aa305360b2c0178a9313a6257c41a89f106b62a7c00181d115460a6c165802f02b220d44af89d315f62a4c54e893d101a1ad45228ca31512354c2a4823d02e23d0c0bf81a308ee0ba21adc59517ae2a74356895f13a624f44068a451946354c2a4823d030a15f2174cd9d08b90b2e41a8a9f00060744551895f13a607340e78b4305360ba41ad8835153e274c00181cd039e2d0c0a683710006071454981c115322a7c14d89f103a22a8c54a8cb705962a72174c1270d5a0dc414d8a9f00060744551895f024e1a940e28a9303822a641748a9486e3102454e804d11510d6e00181c51526) (ReplayFast.packedGroup 6 0x164607804f16090266551895f14ae210c53b88410a4a06747108002812f000404b80990002000c3098a93150502666d3802e812f000c20b87e506a60d5c63c802d1971016620b8a9901320a2c0ec8e508003022c55180090002016454d895f14ee000c35482f9153a301c500873f0e7a251a02cca93152a022c55180090002299c4af800314ee1aa454e8a57108629144208547117a00fc54c852505f2025c60f802e809f274c18b86f1065900fe3f1895f13e2158c02787e10e6e19e465b81290dfa069c70a402381720c3a000c001153200fc02c8a9d0116008a02cc3c7005d00fe0018001153209ac0254023952a2a4c5518a45101a24f45fc85a512be291440689d3174e13cc01f40018046000402c8003000209ac0254059878e00ba025c2eb009500066a18c2d0d9a008c681837b18862a4c54a8bf3000200bc05c8d271a9e342c0458aa300122a742898a9b009e32d41b7836d037613a40e08d171c363a646ef8ecd005e2a8c0458009153a2a4c2898a9b027e09ac00189f11cb2350c4af8a451d923aa4550806102fe3ae475d898d13122c24406893d13a63a94724812708d6263c68e828506ea1b5c1868447045a0162027c9f1014900060118d03025600040018e1b08260bac55082cf066a345c6a1808b185a2a4c74c804f00060bac54e8009152a2a4c551851301162a843488d6101a1013e65a836f06da013c09f80a1030e0cac1a9831307cd03464ea86910d2e104c16785130fc6257c5228f2316b21b7c25489e913de39d43c3833d123a0cb440286c50d9e1b441218ac304e61402000c08b153a2a545498aa300060bac61680231a0604ac6a185631c36104c19a8d171d32000465a836f06da013c050835307b9029634b869100ae1a4a027cc2d0d9a0dec09586951a9e15a420c87f30b3a2a740048e5915262a545f98c431d9238c47548aa1198e037c6ea88f90c92013c1ec8eb91d763c9c5848bd508d6263c06840a18baa04fc65c4097882606741ee404b806a16ea011ca951526022c5518022806b052c0a384088013002454e808b1542025c54f803515320264276800305ea2a8c1cd80a10516096405240359536000c17a8aa30736037400182f515262e84551839b0b4a292c1d382db11622a7c20b800305ea2a8c1cd87e502c20d5c32a8a4b0e4a1dbc52c89b313e224e412c899f14d604bc21b8477193a00d4551895f00962a4a01ac0f1006a04b43f487570e1a1c5c3888826825f2a4c0e581510005037654f802f127229dc5c9404b9726012a04bc0091542000c17a8e5506ae12340168c9d1795012e3928a4b0f8e199c2e286b905ba0e8a004c12f153a022c0048aa080031a4454a87e30a2627544af8a450096015c3c3833d123a000440287ff0cc621dc4328ac3168e18dc29189dd0b561af406e4009953e09ac04b826b029a000c24682f515462a7c4af8a951526144c3f18009029a123417a8aa3148a2f2c2098193086e3be460384090b021dbc49c8343006a1fb44d98757133e19844dd4009953600bc2b189f101de1c9c21a858102ae29dc2eb8c03181e1ccc354800901c2194c3e083dd14aa10947478b3d0eb217bc31486fd119a1c5c0ca4097953206f425284ed04d60534001848d05ea2a8c4af8a45152a2a4c1678bcb082610d477c8c1f012e357c5d08c07146229dc2eb86a9068600d42a38b79100a312c0cc89d50c7e14020cccc270fd2354c4b5899b055e0b8c0cc41bd9ab200ba0cccd29068106560948e1482af097c65c818f03a904be54f8aa101162a74097815715322a545498aa314ce025a0abca9515262a8c289800305ea299c0a68195029a000c2468a9b0e422a54549851300ae1f8c17a89f114ce158c1ac88bb0f0e04841ba85d30686110c0ab8435197106560ca8435174234ac4028c73068632e20cac14d0006123454982f5090e072c5d083a682af2a5452585a5173e121c25e82ab03960f941a08575128a1a0c7b182df08dd04be54a8a9d01162a845498aa314ce04bc04b8a98825f2a4c551851300060bb40a084371742301c097840882830bb4325412f9a560d0c4028c7281bb14fc2c240a59532071411881ff04c1028654c802f038a13c204bc1c507a1022e54b80971542022c0018a9f065e303c710408b812e2a8c53b8e99152e025c0158a9f15462a745228a93152a2fcc6648599188630b43668597108a340c6938d0b076238c47548aa10006022c54b8aa11546000c549863f0f7e04bc54c8289038a029454c8a971542071408e8a451526175c001849d05ea05644af8ce103be0b245d084591492264405040a589da2fec0da8573060a12a4162408b996a36841e78a15027e09ac06d895f08321fcc67080a51532346414481c501223d146ea88f9011632f47648e1b0c920f6406e8a97154204744298ddf094e065435b833a81bb396406e40a5812e2a8454b8a9f15462a74522800312be33846d08c0f02822a5c04b802b153e2a840018e59181e310c5498a9517e630b41e786cd1992165c4228d031a4e0ec46858599142a036c20c87f304d604fc6d08cb50bae38c475482f519fa0f740c98dc9084a2a6c6ef81c10d8e386c1ae896d1a2e01846f58e1312f223a45708853014905060a08a93152a2a8c39a851301c20fac6f7414195360b3c70b8c90825f2a8c39a85930a26038434c40ef886e)) (q (ReplayFast.packedGroup 6 0x25e352858d06e9023609c80c280af008c54c8c1f152d00fe095813101ca0ffc0948e99085100ae54d89f1152a158c6f88c7c80472a7c02c8a93153a008c01f802f00562a6c0048a95152e1f8c000835500060bd4289805d0e42048402b8a9d0b4a379446f80a1174500fe0008aa1000610cc24e81428073039409483fe8047000c01182eb0b160002011ca9d00562a4c0048a950a26008c01f8a9b00562a4c0048a950a261c8402b8a670fc6178c001800106aa1f9425185ad084a27c42b180390a1e1ab4340403f80562a6c0118009152a0004001802f007e04fc287403f94ee1aa401f408b8a02170a02cc00100060bac2c5402b8056000c175865a80572a84577802b00122a545498059000207445508a9b004613843f1800306aa36ac008821110ae22b404d856f0fc900ae0048a95152601640008a9b0046178c4f880030d52175c1aa802b0fca109425e88411149016654980091536008c0008355153a2a7c0178a950ac627c43f18aa102ba1aa42eb805903a2298c04c8519060a210404680971736237c11140599526002454d802300020d540178aa109c22a543f18003027e07446d5872318321f940c2818f0ade0164564808a82bb04fc1358e6880eb0d5c0e7807482af005c0a3820082a71b342cb830e82a325440db8a3c82933b0c1b341319d8618c2097cec30f2d04b6760863082573a7c75641299d92387a08bcec9064d03c6764838681cb3b2448740df9e060f6206ec59d07b1036e781896c81a337fc71340b99e122a4a02ac28f031e015204cc0991545029631c8a94811710f471a406194ee2792026ca2d0571012e00781d4808b0c9454d402d863204c2011ca97153600b4011804b008a002454a8a930ada296c3928a770bae288479f855d1182147454f404b80462a5c01cc001005604fc2874023805a2a5c0118045153e00040258a9c8047008c01c40458c46000201cc001152e04fc2874023805a2a7c54d81b50006000413c800918862a4c54a8bf3185a332447786cd004621143838695152e285406d83cf076203440e0813f196a0d542f285d714ee38c46818ec91bbe3aa470d80611cb2368474c803906ba2fac3f28c1f183210542058d17050201145708c93083e38e4712885311d2384c124848f146d011651a848f078900e60008355000610943f2402d81160004549800900722a5c550802d03a213841aa804d098100b654f8a951536175c510855d0b721f6c315802d153a16d438f80450f7616944a68ec514a21dcc0ae81f1085e12c432f8a6f102e202c65587510cd20d9444b80e5128a32fc444408b80722a5c0008aa106aa00ac0e88b25009b082c467403980722a7400081d1153e2a5c550800309c20d546d5864f099e1f9420a840b009a09ac467404d800207446318a6315363b140048a9500062a4c2eb85e50fb6288423d855d067a3554217880b13a6022c6a98e3280732a5c5498009152a2fcc62180011542000c61684e106aa07446d58c63153a386c3f284cf082a102c01c8c2d0d9a00246218a93152a2fcc0118845199223bc3838695152e0ec405c80d080731674052804d079e350c31f81af0002340c616800918862a4c54a8bf3004633244778707152e000c750813f04d6307c60c8d17157a191c24788e51a5a384c0f48038814b00041aa8003154213843f2842503a236ac3278a9f14c6396461686cd0012310c5498a9517e6008c4228cc911de1c1c34a8a9701ba350c05c80a481bb00041aa8003154213843f2842503a236ac3278a9f14c6396461686cd0012310c5498a9517e6008c4228cc911de1c1c34a8a971a9e029413588ce81a3106427440b9942a036a052ce1b00c22a7474c8e311d922a6c0048a9500023aa40018a93191217941ae8beb05ae2d5c2fa40a1953a29446da409989c20d54577868e812f14dc32281db067902363d38537190101661068209158d012e02e895f148a29dc630402d94ea052200cc14d17bd00260008e9700050006551802d14ee012c5498aa300022a7c0048a9d116a093c0168a010e7a1cfc5228a9d120e23cc4858ac30ab6316a004caa300022a7445a8a9f140229140168c9f1532257c39f873d0d52002415287e080132a845518001005a2a7c54e8a45116a327c354800312be0be450081d30bfe2a6c20d8a991b5e045c3cc80190516002422a84a909f228ac08f87c4809700b454f800115462a7445a87f7152e307c54c402d8006012c02c802d02a600ba016c05915260004551802d16e22a7c523808d1ad6074c54e88b50b4a34144798b3a811b2a646458a9c80b3012c5518001153a22d402c8a9f005e09ac52285cb119d016654a804b154600b40008a9d15362dc454f8ec5153e2a4c40689d3012e13cc2e9404b80b22a64001826b0095006600c808c812f22d45498b17127a2a1c605408b906a0e6202cca9f00060bac54e8aa3148a000445a8a5b0ede16040a58147081101366818a97185a1b3466485971a161664026404f8cee1442016ca9d15462a7c00088b512722a647518a9d153e000455188b512722a6452285cb078e2a5c1e88001153e2a8c45a8a951402257c52288b500062a4c49e838d16ba3a944068ba7109620ec14682c111ce244430140098c0a0b1a000ca9f1542000c000808b153a002404b809915360b3c551895f14ee1aa417c8417005a) (ReplayFast.packedGroup 6 0x38c40b0409596be041a042ca9d09620d0459d88bf05c2021401d8aaa80df16a454e402f80de00bc55c802f00de376454f83551cda104c55082cf09c228e404a831501a201bc1aa802f08262a7c6ec8e6d1542025418a8a3913a62a74406809c81a30ed40ae409d8332027204ac43f12be1c8a037caa300de2c5c54e408986ae104c1cb8b4300862b146ad406f805e01bc1828c070112096454f408980de00bc1828c07006a09c42dd851b153204a454f406f954600bc0378a9701a20d640448a77163e0e3454f408981a20d640178b0f06060bf4044814719710226068802f06b22c3c17e8303168602540378a9715460224068802f172a0d6458f849902562a7204aca95012a34920aeca9d153e274c4068bc1013904ae54c87e314961c9454f89d312be0e345448531101103460688259153d04a60378a970e42098a073cab70d36146a068c02f15462a745258a9f13a620345f48ab70a360d4c1ab830318f232e2044caa3005e01bc54b80890d5229dc0688c071b362a7a068c08904b22a7a044ccbb028e1e54017840903922d0a017c02f06aa01bc54b808915361aa401789f1154213846fc84c500de2a5c54d80890b1e2a7a044c02f00de2a5c04486ad12c902260178355005e07440378a9b011200bc54b89f111c637ec2708aa08113022454c802f153609c40378a970e4a039c41a80d10d5a1e3432b84b90246017454e40d1953600bc13880e7106a022454c872500de2a5c4f880d11e0e04a45508df9024504a6017828f09c90346068802f029a3b5c54240d1953600bc13880e7106a022454c872500de2a5c54a87e301a21e3425c812300ba2a72068c0d100de2a6c0448a95152e158c54c87e30e4a00bc4f888351e0e2e0c5538681024610942108f150fca2a7450786ec81cf12ec1b040d19d9600ba044c02f00de2a5c54d89f103ba07943ca878d17ea12dc0448a9b00de2a5c0d78a9e8113139c6fd402f80de2a5c54d8aa3005e163c54f402f9cb22a8c0d8872500de2a5c06886a50d562a743c38a4b0ede29646a18cc7153604ac46b86ad005e19cc6a787f51bbe039c4ae8ea91366322c71884310d2e32d40948e1b04e216ec68b825f0f1a20d43b88a9f1d322c5c044895f13a620345008a831b9617cc2428a6b185e037449b89791e9a382c6a08b5f029238746498e3913d6266401c89590f8635bc0ae80cf03ee1f22068c06f15362a8c41a8a9713e2034429689d3153d04a66638a970ff204a475b40d195362a8c0178bd30caa03441ac8187133e05d40b7851a830f00bc0d88a9d15460344392819d153d05be54e8a9f162e05ba0bac14d061632e2095ca97061e2544094cc2f04763112068c14d0caa105c1ee830b1971025e4f8895f024e0acc6e2402f80de331c62180d112a206dc54b8a9b13e206c454a8cb7106a1fd46a18aa30e4a1dc46ef8a9f1d32257c52381af13a6345c0f0817512ba353c0448dcb030e1a5c3558cb51d6e396404b8e31153a386c11d8b171e86203414e8a010be630bc7688db31d5226cc2188a6b14e2037409589370e163d344bc8d4111fe3c045af8149005e1f0c64981a6812f2a8c54d8a5b0252025a0c3ca9f13a601bc54b8a9b1546257c54a856303621f8c41a89f10a5a272415582b3030e146a044ca9f13a62a8c5238a9b106a01bc54b89f104e20fe40de86970d5a1aac3c6851b170e04440448bb5068a2ff20decbd30a5906c654c8aa3153601bc54b8a9f035f163c0d786ad197506be4af89f10b1e0794344401985b200620d3c9eb1c7225644cc803882430ce4090813083332a742d189150cd1065654e8aa311aa317c59d892d0dd1064e01e88be831f0c1428d418793f601bc54b8a950ac62a744068a4b02de0d6445d88bd07ba061c21288370cda1baa0b7c9fb153a203452587891da2166c0b7418793c213cc19e416f906e05bc5ee417f8c5e0e420b0c149026a0582042c0850bf202e20b0ce311c362a7457083d30362388a0aeca95188a2ee447f41499c3636145af8e1b153a2b841e9857b0be9050e6698aaa822f18bc32c40f581ea1faa01fcd8515c2324c4f58999022e0ffc18e812d02623c9c01f8a7c8283074c3d588e2807f3074716803e82732a5c3e9852e825f381c6a283f0809b23bc026412b98860da43948a94809b310c54a8e2d04060132094caa30e5e230c43d403f9ade00fa019cddf1d9a00ca072c99901c9048674c8a7c81cb04ac0a483ff067204bc74c842880170efc00540d182a2235a061cad31aee25f446e40bd817a3072019ca9b0fea036a00cc979003100be54d8e1d005e37dc17d8032817b034471c40a185ee0f7a04cc7851269008e4f5841d0045015e7a6892d1aa100be6ef80bc804703c4096867480332b844bf8c9301e227ac0968502801328a43914001954200040118a99001210cc0ee84830002002455084330006079c00c8141005d00665498a9d000201745508009000610cc00c81cb0aea292c2d28d1105ea146a004c00100ae002435486ad1dc9016660e803f8f0a24d471c4009807e000c02c8009152a015c0008aa1007e2a4c0118a9903ba026405089f10ac60d5459284e300061f942b7809b040a2a0202cca9b05d6196a01fca9f00ae01644af812680732b2c53e803f0262265c39c803880b3016454d40a180462a6460f8059005d026614787df04b5)))) (q (q (q (ReplayFast.packedGroup 6 0x17e05d8b308073044427f8a9c80330fe472f4007953e2a5c01289f10032137454b80250002001c1fc89f100f22d54320803905e239cc54a8cb700bd00e65aa86410072257c54b8007000231e404580f9161a280c5fe408b952e00945aa89f100f22a5465b805e8033000400383f9152e29dc28d82f1171e215c03b8357115a3d6400c853507c5017e4af8d93153a18740708161117a15da01cc007000200ec54b83f913e209b403c8b55039e01dc1ab88ad1eb20064066809b152a18b43f18cb70a76174c0708a9c8033073c03b83570311001e54b80250b2a32d441a8dcb000200bc6818cc7077e002c4f8826d00f2296c7188ea914b2001c54a8c4506d2349c4a7803914ee285c5b88a051a8639646a78a9d1c361c4c54f89d3101a1a241a886a5039a3a647528b5702de071c5f48937127a19ac07380e9019212b42f98e5d123600642fa8893155100e654b8025106a0e3454f4007952e009441a8007071a2a7a003c001153a20d454b89f1004a285c5b88a05000e2a7c5ab89d3101a1a245f4878d039a039a003c00713a62a7a003ca5b0002001c70d8dcb005e340c663800b14ee350c20683bf152e00942ca8cb5184229644a48a5514d63d347aa8d271a9e1c4c71885f301ba377c5028b71142e2a7472c8425106a1fd44f8826d1d5214b4679878d197615f40e68d17153e3a640b78f4309fe2d5c4bc83fd127a0c540ad8111185e0e5c2958031178a2d7c0a481790fae33340f58e1d1926033c02f8e5d1a5a38e44f58c4312fe1d4c01c4007953e2a5c3f18563000200942ca883513e209b452d8a55071a257c4e9858f14d6285c50286890d5633cc3c6857d039a073c0038b1b072e2a74018880d1cf222fc0458b431762039c0218bd91da6207c5f48aff1946223c2fc80d081172a8454b883501521f8c2b189f1198231f459585a70e221bcc33b84d70bf6035c4ee400780022a5c4f8802512be1a243c681cf039a163c679857d106a0e345028a1714d606bc4e987e300f2296c5aa8cc1024602ac2d380071afe21fc1688e8d015e105414f82a30892022c28d8a9d07fa05ba057c31502de2a72055cb9704fa31f2054c2d1059e21fa045c0d30889009654f8001106a02a4012807916aa33044af8a9d148a2f4c4e9808b000220344af8a4513a6354c0a6826d06160c24240847908fa0e5c4b380970b1e057454b408b8a360ff4045835902dd022e54e800117a6146c1fe8aff101a257c52289d31aa605341368aa107ba109420b8a951462022c4468a4512be29dc2c780eb01c22a5c45e831f044e21ac5ab8bda811709740e780ab08ee32746128343011502ae28d83fd000220d45508cc10246285c45e88bb1a462a5c24e87270dda05b41a48c5314fd02a6550800101de2a7c54b89f1039a257c4e9883517ea1e347a5409796620362012ca9f153a02a4000810f003e006c1a5814d04da2a84660895f13a629145e9880d169a02c40578097152e0cc424e819f08ba2a5422c8b211d4a3c7409d817b086a0b4401286d101560ef44b383451199025e41a8a4512be1a5c0d48097142e2fa428d40b1800209b4550811f022a2a5c4f886970cae06a409c86f914d61b2405240ab8002043c0a6826d154202ac05880b5015e05ec0188c9d029a2a841c5845d059a2a5c2c78cb8815f11dc23984fa815333040548aa10002007c00d8a9d11c62a7c2c7895f148a203454b8b4d0c6a045423b845c81530004087814d04da2a840578d1f015211dc239817919d600c40cc40af8002073c087814d04da2a84059814d000209b423b847316a2117c0578b30816730940bb8c9d166202cc7324199859a2cc20c3cc43152a340c0618d4111de16442af417f87ea11820baca9f148a278c0b741719b7a1b920b7ca9f101a1212045ca9f148a2f4c28d83fd1e3a203429387870a86317c045416d985233d4368854d13f6146a0b0c7871401057663b8a7e81d729dc50040a5906a276c05240c981d600dc13b8c1701920ff4567415b8c7618f46b48987130a1c2a095c17f0c3104a649189251aa103a603e80e9018d034609a816d075205c42a7407980f2034441a8a9a821709b40068d2500ee026c5b3410799e60202052c5a7155501e654e8001005e330450f8a1d141228640688a9b03a22a8454f8107152e2fdc15e89d30956056c64782810526042c04087ad142234e404f8d810ef20a44147826d14b229547a1880d09fe2d746a981c717d219ac338851b07c613f42a88b87084a121449e893b014a135c555803d075201e4628410b9542000454f89d303a210cc78584c709b62a742678aad1e86203427f8b5d08ca04445f484610216146c1f1839d03ae27ca083c9f10f1a3712068ca191412287400082bd020e034450c8a09143a0af40c88b0e820f25940a78a9f1b362c3a068c00109be286450e8aa1020e0c1406884a9137a2094679896481a32a746608a1d14122a841678a19057a00042098b391dd6041c182830302ba041c1818305000228645048a1d057a09dc7758aa1059e104c59c80d10e6228a425a8499022204aa068c1070002296c50c8a09143a0af466080d104ee104c14b8129153d057600082771542043c6758a29096a1264095c15d1d5d04a66cd85dd13a620346798c53152d041e50c8a09143a0af458740d19432282450e8a5b15423304172409d96be) (ReplayFast.packedGroup 6 0x2a5c4a883fb0fc6349c6a78d4d1aca0b6479981c51a2e2ad41b18ae11926113400e8a9f183a274c4068c5f1c7200cc021857d005a38745af8d411a5a34bc2c8825304a2384c05b87551da2125c06a8047136a07e402a4047953620346518b63060a0cdc196403586a600041cb8b3117e900b652c8a551bea37dc4578ce3005a013a019ca9b060600d2012c001000e2a6c5ca8a05142e008455b8e6d153e274c0254023800e2a6c209802507ba296c1a98aa1000e330454d82cf0046011c1a98025000e2a6c0108033153a008415e8a45153d011e1908001000e2ec454d40399c3a324c71c844d183a0072019c00f00022a841678cc114ee259c01c80930066115a012ccc114b62a840038a9b059e008c000802106060bf45a18025008e01842ee8a9e804b2a6c5a182fd06062a841678001004a01842ee8a9e808f2a6c55082cf00462d0c54b84a700a61edc08c8459008e0e040148196808f2a6c209856719ca011c022406194ee259c04980a302ad00e653b840912f6028c4b340338002104c5508cc1140a29dc61e840907c225ec54e83fb18e2259c1418093092e2acc2348d9e804b2a6c5508a97094e04546618ceb08b200a4056402386ae0f2a010c95f153d007e70d8a9d1c622b8409785211a82027404c8ddf0ab22d0c2d98ce8803b396c4cc80f102420ffa003ca9d003a2a7c4ea895f004a01e45aa801f000e00740128a9f000229144ea895f027e09b452c8a5514d601845ff8835152a00643038b5d1d4a1b4436286cf0d7e2b6c05286dd0eea045a00fc6c1089e280200eca9f00ce007c010801d16aa296c7188079004a001c01c895f15420b240198001027e09b44e986c11b2620d45a484ab00462a72033c00712be019c000813f04da05dc08889d309fe2a72033cb5514b600940038e3100f200e40198a9f12be01e46c98b49004a275c3608b55153a038445e8cde80472a7c4af80e1117a3d0c1f5826f02fa099200fc03316aa296c7188079004a001c01c80011982007c54e80670046190454f4023806200bc09f826d0046017a033ca9d0002007c0188007027e1e6c54f895f148a3a92011c1a3144605ac03e821d042a092c04181091205007e019800116aa296c7188079004a001c01c813f153e257c00f834500ea288c57989d70d822a7454f80e119bd007e0038001027e007c01b81a300be2a7200fc0691d722d5452d8e3100f20094003803919822a7c320895f1d32000472c8cb5184200bc681837b076228541368ea9154209440118ddf003e043c0868dc9067e0c8403e8091059a345c689806b00f5008e5508e170ed20cea00fca9f12be01e45aa8a5b1c6200940038039000200bc0198d930c3a04fc4e982511d72190474c8e59196a3084681837b076228547548aa11982377c03f801f1b42019c6e58d170fea20d478f898b095631244a78c4312ba008c7238a9d1196019203fcddf005e09446108d0306f60ec450a826d1c62372419f807d0122087468b808300fe01ee4c5841718860da455a876d083213a4011803b16e9008e610837b13160da455a876d1b961fd441a8f1f1aca332406d8eb712f238b401188e5012901a603d8b5514b638c403c8025000e00e46608033153e1904000802f04da2a8422880a901562a840008007015201a409f80370346017c54e40ab86420434055833f00fa1e7a055c037034608f2054ca9f12be11b4047cf43153901ee5aa8a5b1c6201e40128007007233040198a9f12be04fc5508a5f06420b34572807b000209b430a86ef19d501ee03480070346000401b813f00be2a72034caa114b60b345aa8e3100f200940038039153e19040198001005e09b4660833f0ace102c20a806919822a8452d82cd16aa38c403c8025000e00e454f864100d60004047807d12be00cc136864f0c3a02a41fd805b0a362fdc54e8f190f221a32034c07b00d20eba054c105027e000413681a101160a04123408b820a193c000826d15422ab474981031b3205da019cb5514b638c403c8025000e00e4000803307fa0fe441a8a9d00cb2a7c4af89d30102328c49c84ff035a228202fc7e9047a2a7c4eb8dd6806700cc4af8a9e8067296c5aa8e3100f2009400380390066281c54f8a01153900ce0128a5b006620d45aa8e3100f2001c01c861d153e274c0f6809f0f0e2a72019c00114b62d547188079004a001c01c8cc11a862f345948c4300be286c54f8001005e340c65a8c2106f60da46938d4f106a071468b8a15071a274c6648eb71c5a030c00080190fea00bc0e680e71bbe32d46108d0306f60ec46e5840d12ba35945af8dd101be3924254851b039e39647548aa11d3200cc4bc803d006e00c4598836b059a33ac6e48ae11926008c6f5889315562a7202fc00714b62d547188079004a00e454f8a01153900e6000802f1a0632d4610837b142a04fc1368cc114ee285c5b88a0500c2350c54a8c43078e2ffc5948a3106d220d43698d17039a349c0dd8d4f153e00646e589d30e26012c28d803900be00c411e818519923adc71680c30002006441a81cd0da62ca46a1804b0a3600cc018805f872e0dac091404b87fa05bc54e40339d32073472c813f1d52146c0738039047a05f40c1805f1bbe3b340cf81a30302372402580331b9625e43fa8b5f1ba22b8464989eb133203c41ff8339025a04c403280bd14f9)) (q (ReplayFast.packedGroup 6 0x75c19f839d07422a84219817e80bf00040e88355009e09b465e8293050200ac78583df09120c2c184813c80ab00043d0822703a20d540278003159a1d0c54c826d197a0a4c1408159008600cc015805500021e84113818f00062a541aa8acd0e862a64019802b0062017c26b8a4f0b5a186c31984eb08821d7408f83df01da27ca02fc001007a20344e9885880ab031466680530682001451187e91e161222029ca950b5a31ba021c033005600041368003152a04d409b80430f420d5454e8a9f044e203402a8a9b0aae017c02a8a9b00a6000454e8a9f101a0d5413681d1008632f4149828102b204cc09a83fd07de0fec02884d7009e0c1424481a11a8e1fa202fcacd17b6119c0f982251e1e063c42c899b110501561aa8b1e80a72a7400080430f420aec54d8001026e04cc09a8bd30181010e0218001152e07443c6404396460004765814d0086000c54a8a970aaa04cc0198a9b00aa1c0c0fc8715040e07f40f78a9f1b2e06fc1108a9d101a2a84219805317ba26844f886610bd22a64150827f0986182202ac003152a00cc6c440538af21a02021c003152a2a5c2aa8133026a00cc015800103a210941aa84211542162454f8a9d16b601744068acf06be35ec2f0885d10b6266c6b64033800207441368003152a0a3c0238cbd152d00ae0008003152a00ac09a813700662a6c2ab8355153e010c46f8421060a0bd4532404380a6010c0ac8047152d010e0158003152a00cc54d8557026e04d400080430c85014e000826d00062a544b28a311a19010e2eb8eca80670c04721402b953e00ac54b8043153a00040178003152a09b40158a9702b228c43d085d703a232f4149830506020bd454d88d3127a20341aa8033173a118c44a817d01da27cc03b81d71d5e087404d84cf099601b429d81a10c5a0fbc20583c30699010e1aa8a9d000209b40e88cbd05260a040ac87a100862a6c15d8bbb07d20fec0278489034202fa021cde5008601460008bbb101a09b40e88cbd05260a040ac804f091200d40d289d3106a39040b9404f95ea136a01ac00104da074465e8293050200d4556403386020bd4000800300562a5c1828a9d04da056454a87a10bae28c454d893d021a27cc0eb809b0a7617c4651402b8002053460c8ecb00062a5402381d1153a20341aa803300a210b4015830506020bd454d8aa1153a24f454a85630bae013c54e893d1d0617e4029404f868218dc6d68d0d02020ad46e6402b953a0d5400081d100a210b4019880d00062a5476585d71bca013c1a08a63153a00046f281d1085a20340018a951d96175c0238aa100a617b402a8a9d0136017c488892b05c60ecc4458413084a2684015405f958601742c440558ac210941ee4053953a182c02e8588809f2a742d0804f048a19a2028c4331541013e54a862516c215842128c2280672a8454e8433006635f2023c28f0fbe1392021c00106aa2c7c5e986b51535003e12083b71531000e0078e970005003e54e800f1ae22a5a007c043001d011614787a309c9010e1aa81d1154200cc5928a9f0c9e298c5ab40339e9e2a7a007c03306aa2a7c5318bcf03a21e3417789d3101a049c7b28f1f15362a840d984e1194a3b445138009001e3a1a020ca9f0cc613d201ac489005900ce55081d119de0a540a6826906aa10cc20784d9091200b4249848706aa395454d8a9f1a6e2a5c765858f1e7100b626783fb04e900962fc8b628047057c0e68ca915422a8c54e8a4502be20340118aa100422a8c2c78a9680472a6c4e9895f14ee0c044a98939153239dc08d4021839a004c0078c9d14bd006e0178000800f001c54d8b55153e008c010801b152e17743208b0e8037001c52d8aa100a22a6c253800104da2a7c011841300420b3c5aa8cc10c822ce4689802d004a330452d8aa1000e2a6c167841316aa2a7c01186411a26129c010801b022a09bc0474025804a0bf40c88b31119d00b66608a5b1542001c54d82cf08262d5454f80230c82344c2538021005a006c08a826f1e862a72016c13f1982296c550800715360b3c2098b55153e008c3208d131672129c01080250bba00b4000800714b62a840288a9b059e104c5aa8a9f0046190459c8cc11a26129c01282fd166204fc1368033027e018c079833f006e017c54e4033808a062c133402d86760e4c2b34025865601046334023804600040038a9b0602281450b802100f22d545ca851b1362267c0254023800229dc012835706a63ccc0038a9b14b6104c55082cf198200b41d6802506a629dc6a18001172a372c0118c43036e00bc681837b0762103470d8a9d1cb2281450b8a951bc201e47188ea9038a2cc40e68d1706060144073882b152e331c4a8806f1a4e2ad46a78d4d1aca0d8c06e8a9f101a238462f803519822a8452d80070046310c53b8d43000200bc6818a9b0826386c5ca8dcb004a0d4c59881cd01ce00cc0e28d1700a2254455a8a17140a0b3c01683ad153a0c0c415806f1bc22034470808907920c8c1c18d78806b0f341e48e39025e39fc4118c93089a007460e8acb12b2326c2ac8eb711de32d46178691038500b652d802506a60d5c53b8d430002001c54d8b951b96008c62181b7005e340c1bd83b1081a104c70d8a9d1cb229ac5028a17152a2a841678de100f238c4754809b071e391401a800f060601440738c3d1056) (ReplayFast.packedGroup 6 0x2a6c2058033154213845928ca5099e354c0d08b870285004601580090f6200140008003152a09b409f8a310ae22a7c1aa8a63004e274c5718a9d101a0744720803100662a841b9801112b60fe40858f528063000454e8a9f101a15c44e980211c8204fc647829306aa0744531802718c609b454d8ab707de0fec0d08e790c9e2c94550402d952e011c4f889e90ca227bc54d8aa114de1eac3d88dd90932390c2708d7d087a2a2c42e8ca516862d5c6cf807703ae072417082190136003c3af858705fe1b9c09540098ae22a7c1aa8a63004e0744004864f164a2a82004c003000200bc0e88005153a00ac1aa80210ae22a7c53189d315c6009c53d8a9504da04fc5188d39013e26fc3d287ad005a3a945ab81c70cd610ac01b8001005e00840028355153e298c54e8b570056274c2b88d391d4a071c335842b101a354c00181d115c6009c53d8a9504da04fc518809f137e1e943d6802d191e0a4c6318aa107762c9466b875b047e133c04d81d700123d4c01882b1047a24fc3eb81a101fe0f8a01bc35515420eec07187f103ad00b654c8a9f101a274c017826d152a330418384c10c9e3a945ab8d9f038e0bfc335842b0cfe1d941dd815509de2d04510894d08e2293c2ab8be90109009e0158a9d000a00041368a77148a3c7c0838081152e1b1c3d28a9900f228ea010c02d000a15c40158355153a074454f8a6317f6008401b864f164a2a82010c02b000a1a7c000857106aa2a7c5318c950f62011454e802d11a607445fd89db000609b454a8ab70a360f8c54d84250d3a181c0108aa109c235f40088ca50e622d5c32e802704da0d1403b81c909d60cf405c8a9900a6152a013c0091822009c36380c51532014c3688ada806f276c54f83fd1dfe1b447524033953e219c446886b15422f6c2708ca516ad00b600280010ae200ac34f835503a2000c1fc8dd915362a7c6f78a63192a2a840228d7d0022146c0508a290622042a015ca9f13a600ac54e893d000a000413681d106c200b4531802b0f422a5c3c68a9d101a049c7368a9b1e3e37645508dcf09c217e45d98ca502022d5c019403593e220d44e14033986a19a2016c9d3000600040e880050f421394147802b04da0d840168a9d00662a5c6ec8a63101a39b478f8dcf154217e42708ca5170a05ba016ca95153625340164033927e108455b802d952e1e3454a8a9b13e2158c41a808d0d0100ae1aa8a9f000200bc4b2814b005600b46178e1b000a07440018c43153a09b474c8e59101a274c6a18d03036e0dec3d089511a4e353c0dd8dcb0e262a5c3c684e5051e331c2b88a63024e2a847548a9b164a35f40048ab70932193c398834500ee075c0e4804b1b1a2a2c42e8d9f16ae354c10e809b1532345c36882e10bea003c63a8cb505a614ac1a082990a2e3adc4bc81c7007e19bc7188745120212442d8402d953a001400081d10f422a5c3c6805d12be049c54d849912be291440689d31cda1212015c00107f2259401682f1005500b600083f907bd00ae01d8a2f18f1008654b8a9b13e20f6a002ca9d000a2c8c54d400580422a5c0218033000207440018a95153e0d5401b8041085a2a842c4805d009e0d044058005084a237c2108f67060a0c042e182c3162a0b7c4cd846e800b2a7c01b8043000600040198021152e00b41aa81d1008210b4550858900ba013c1a0880b09c22a542b1802b04da0144591800507fa2a92002c88d000a063c6988887093e33ac16a803500b5014600083550eed013e54a85631da6108462f404188662a8201ec5450cd900de0018a9500422a5c2b18033006e00040e8878c806f27c4155402d953e00b41aa800300020744019804300422a5c01e8041152a158c01b8965029e27c4155404180062a54021802b000200bc0e8826d0962010404d85af03ae0d04002880b009e074402e84cd1541013e2738a791036317456a86011e6a087404389f307bd01060e8804100ba13345504041808612c40008003152a25342738a79103601040018a95129a008454b8563008600cc0e88aa10866130c3e58e4f1da62432020c021152e158c01984d3005600bc0e8826d00822a542b18ed280830d04002880b18ba2b54063860101ee087419f85c3014e095c1d2822e807b2a544a68563153216e455084331c9e0ab4343890d00ba162201bca95152e27c43c68cf6806b31743278d930ff500b60168433154100b61aa802d15322a7c2738a790002000c54a8021152e158c0198c3300ba203411a8ecb06aa000c54a894d000209b43d287a90e821cf4292861717ba0ddc47a8192805b000c0008021152e2a443d48eca80432a7c000802107f209b40e88cbd05020a4c1f783fb06aa013c1fe8159005a0c1401b8021005a0c1400083f907fa0d543a187a10066074401a8aa0806f068424487e9007a328a01ac9e3101a2a6421985891266017403c8735008205c2016c00100420fe41fe835503a200b455088350b1201745318174805b00841fe835500a100861aa80010eee2a7c000818f06aa1d0c54c826d03a232f43d0804300062a54016869d13c62a842c4805d00f21cd478e802107be27cc1a2807703ae247419e89e117de026c3ff83b7196500b600081d106aa013c1368cbd05260a040ac80550696017c01880371e160f7c1f18489006a0c240168495034a2b0408689f3012e))) (q (q (ReplayFast.packedGroup 6 0xbc681837b076200247aa8d27129e257470d8e311a86353c2f980dd12f2056454f8023001a09b46ac8d17156a146c1fd893f196a118c75b801f034a01cc71680c3192609245af8d6f1c3a1f0c71c8959183a265c2008ea901c9009e54b85630d0e1bb2012cc99153d006e000826d00ba0c2c1848b31153e006c54f8359163e00942c78a9a804b0c2c1848b3107a1006e54b88cf1ab22a6439a800714ee257c32940098002285454b8003001208dc0128075003627cc0118a9e80370024012801b00062a8c0138359163e00b454e8a0b1536146c49f86ec804f285454b8009046e01d454e80251aa2000c55180270222043454f89f3148a257c28d893f0055009e54e80031546009c5228a9e804f000c5518001005e285454b8009046e2f9454c8007003600940a0876e804b00b4000802f00062a8c00d8b7114e229ac50a8a97001208dc03e8d5104da336c54e8807004e051c0b2816317ca2a640038031153a201c5388a6b19ba336c38887170c9e282c51f82131e9a1ba406588a3004a2502018c031025200e2018c8bf144a01d40078a9e804f285454b8a9d0002000c551801b14ee2dc401980311976074c0e68a99000e2a7c007caa313a6291443d88bb117a01041ba8b43006a2a6a004c0031546000450a8a9700363374004864f153e003c53b8b71153a20340138cdd19b6285454b871100062a8c00d800f14d629c438b8a9d104e2a7c40689d316e20024327800104da1ab40a38165024e22fc54d8a17144a0d640208499060a2d0c33d852d039218341144027806615f40188cbb03a607341478a99007e001c5a1823f15361b54093400f942a2a5c01382a50036000c551814d0002003c3dc8a7314da1ec43d18a9f0012193c66e8cdb0e221c5c54e8023101a209c01d8a9d152a0d6458f81c9153627cc7ab8563084a00f201dc8e11676313412a85bd0a7630fa013c01b00062a8c50a8a97029a000400787b914e629b43d887a302822a7c004864f19ba336c38887171532001c114823f0db219e454e8023032a203441388bb117a1e1c01f8669060a27cc1fe81e300ee14f2007c1cf039a27cc0e2801b000205040a68a9f0012193c54e880d007d002654f83490372000c5518001142a2a5c66e8cdb0e221c5c136802f003600ec54e880d00122a74406803b02ce000c5518001142a2a5c66e8cdb0e221c5c00d814d0282008c021801b0002285454b8141029a2a740018aa3024a09b40178cdb13e60c2c18481cf00ee00347378215042e1e8c5368a7302d2003c01388bf142e0d64038809b043e1d82021c03f054a079454a87a30f6229b453988271ab6109411c85bd0ac62cec4a98a9a8013274c53b8a6b14e22dc46a98827008a0c140218a17144a22d445d88bd06ea00244e18a9b15421b6c3068d8706060bf4209823f00c23cb2022c0031546006c5b889d3153a20340008a15152e09b466d804500062a8c00d8b71142a2a5c40689d31aa60004136802f038a06bc10a8a9b12a63172022ca99000e01043b788bf02ca1602021ca9d16c222fc62e86e902ca085465d81d308622a62020c953117622f454d8375006900fe54e80031546000450a8a9704da2a6400386570452146c49f8669048a2c6201dc0031546291454e403992523d3201bcea9003900c60068000805b00b4000801b006200cc0018aa2806729dc654403180320002016c0010032052c0168003154500b6000826d003629dc5fb83f9152e2e54130851b15360a3c178885700762fd451783571cc21f947488d248037000454f802d153a00c449f801b06b237f42098032803700b40188e590036000c551895f153a291457b802f1a060efc0058a15152e049459385f519ba336c38887171272093c54c8d19035617244248835127a211c41d883d127624dc6e58de1185e37dc2a38509129e25740a98d431d5238c455a8d4f1c36350416c8b5f029200e2018c01b00062a8c50a8a9700622a6c4f88e4880672a6c41a802c806300b4182895300062a74551895f148a00bc50a8a9719ba336c49c8a99101a274c6a98be50ffa2d82016c00300362a8c50a838d152d006e0018a9f0036285454b814d005a2a6c551858f1951006e0168a9b142a2a5c0a68b27153a09ac0e981d1038a07340e78aa31532001c00d83591eae27cc1cd84250cae27c454a85630d0e135c41a8c7c8037006c54f402d800600c40168a9d049e2a7a018c30112a500b60168003154500b654e802d148a2a7a016c301000e2a6454e802d153a254c50a8a97005e2c9c0928a9f101a170c62f823706822f94171811112be2322016c93f0a3500ae54f880b195a2322013c12900ad006e0e88aa303a6071400d811280432a8c0e981c50ca6006e0038a98802b2a8c310861d03a63304003864c8023006c6818c4302a22ad450a8186801b003400a82b6801327c474440059886054455a81b706f6349c54a876d07e62c0407d8c430099000e1aa802b153a0014000802f03a209b40018a950ae22a7c53189d3101a2b8c013802d004200140008571153e0d5453180270056274c57184a903a204fc6478293050200244f88185031a2a6c5508ab7059e138459283ef07f6022c22c40098002008409f8c8f0526000c54a826d14620d540e880050ae22a7c531802718c600ac4e98ae3153a203400487b1002224fc24c83150a36) (ReplayFast.packedGroup 5 0x112023c0011532074c01c8ca8808b003454c80070079003654e800d000a0444021ca9f00163a92020c0031e810076001801c8057000c015400580060012017c003005d001e0018006805b000c01640278006009a012c003004900860018020807f000c127401f8006007a00cc003003100f6001876e8077000c500400980060022008c003002100e600184f6801f000c007400d80060032005c0030015008e0018c96803703d41964015953e2a844e98a9d00063d040058c97013e338400a883510762a6c00482cf082619045b58d12802b274c0058f41013e2a7464b802303da2a5c00d8014806f052c0a383971afd00d65fb800080571aa4015403384ee068c733403187f2012a002c005154500be0198aa2800f001c551402d82c22a8a015c3b9154500a66f78aa2804f06d455140259e862a8a011c38d154500866cd8aa2803f3364551401d8b1e2a8a00dc787154500661de8aa280231cdc551400f8e762a8a006cb691545002e4af8aa2801314945514005801a002454d8835117622f40028a9706ea27c429689d3153d00260068005001e22ec45e8a9706ea22d4000895316220bf418189670012276c2cf8aa1059e002c0e48f2d005226ba005ca9712a60c141ac8ab715322a7c000869103361e1a004c00112a60c0c0068005001e0bf4638828f1662386c1ac8499172a350c6638a9704da00bc65a885700ee08746e588b5000200bc681800b081a0efc0048c211eaa349c6a787131c620c0c17e8b3100ee14cc6218eb70186361406e81c91532001c54a835900e2026c72c805d1d52004451287f1055a1d7c33c824d0f0e313c07d8ba715c230bc649844d0f02016400e4011860a0192007c8bb117a2a5c1ba8a77001e254c6cd8a9e801f29dc54b8a9b106a03f454f4005801a22ec45e800507d6003c54d8def153d003e45d88bd000a0fac53b89531b362a7a002c00d116a00045fb80190da60d640e68d7f15361fd46ef81c51532001c6e58d1703a6350c0178d031cb238c402e8b69153e3a645ae895f001e3324005840d12ba006c1fe893d119639c470d8c2f1c8e0b64002801112f217cc5af809d1c3a324c71c8c1d006d006e02e800117ee2a7c4af802114e229ac3698359039a35fc54d81c51532001c00c81d316d21bb457f85cf179a2ca47708cb2801b22d41ac800100360f7420a84250736146c49f8b1f15361ddc785805d16d22a7c012800d0b1e00041368a971ab22a64003805d0e6a29dc6148652801b000428d893f153605341368a951462238c0f281d31532001c013814d000215f428d893f1536118c0c28cc91cb23a646ef8a9b0fea372c62181b70002)) (q (ReplayFast.packedGroup 4 0x2400a801905a2005a001c011153e0034002800300510076008801d000a2a7c1be800c802b002c00a800f1699007e0088aa1001a007c54f401980322a72012c6b10019005e00b8458800f2a8408e80068047274c54f40218d5e003200bc01715410076020800c8037004454f800d004e001200ac011002a003200bc4ed000d004e54e880d153d002e0058a9e8013003454e8a9f0082002401640118022003454f8005003a2a5a008c0010e86001a007ca9f00462a72006c001000e3b3c54f800b001a0f1c003400d952e001c0028001038a1e34093400595362a740038001038a2a7c0118043022200140e4800d006e00ba006c001153e274c0058023101a003454b803b0bba0a9c28d881f0062086c6b0400d800e0f1c54e800d001e005402086a9154204742538413105e13b41678a9f13a610fc19d80210056006c2368024801f001c3a18000801b001c0008743153e001c1e38aa1094e04740208015153a008c00584ed0676274c4068b4d072601240a286a6800f2a7454c8007001a003c01e8023153d003e54c800f00222a740068a9f0016008c0098001153200e40e98045153a00340038a9f007e00d454b802f0d5a002c09340139536358402380e70026005c54c803903a6215a023c001153e274c0184045953e05340238a9d0046) (ReplayFast.packedGroup 1 0x7454b80070026000c011801f19e6008401280010016003c6a94001800a006c0198000800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84004002000000000000000000004000010089000000820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84004002000000000000000000004000010089000000820200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84004002000000000000000000004000010089000000820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 84, 87, 91, 100, 122, 205, 218, 230, 235] 0x84004002000000000000000000004000010089000000820200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
