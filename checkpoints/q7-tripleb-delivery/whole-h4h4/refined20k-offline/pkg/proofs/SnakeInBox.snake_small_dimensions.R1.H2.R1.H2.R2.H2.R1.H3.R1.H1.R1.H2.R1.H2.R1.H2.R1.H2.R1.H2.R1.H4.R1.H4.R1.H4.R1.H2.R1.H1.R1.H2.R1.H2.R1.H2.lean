import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1616bb296)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1d42a815) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ea1d432855) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x18bf102ae)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf617c2d81b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ce394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15a2944682d) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x172ede2a0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21a432829) (leaf 0x122814))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1722a453889) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee39c63867)) (.fork (leaf 0x16626c49883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1aa34c62855)) (.fork (leaf 0xf61dc39853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 55 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1686c9590)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xee1642b817) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc2b837) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1161ed)) (.fork (leaf 0x1111a5) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21742a81d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ca38c52865)) (.fork (leaf 0x15e2444788b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e2c45782f) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e6f52a6)) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21642a849) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021fc3783f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x124818))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3b47586b)) (.fork (leaf 0x13225c4a889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d439865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x85)) (.fork (leaf 0x1622bc48831) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 52 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1646c1298)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xbe1642b853) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39867) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xde1a433847) (leaf 0xc4581300))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2bd)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d639c718a3)) (.fork (leaf 0x13623445883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1776e75cc)) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21642b849) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x10817b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be3446788f)) (.fork (leaf 0xf61b43584b) (leaf 0x123816))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1be17c2781f) (leaf 0x11a804))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec39833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 51 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(start h 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16c6d129c)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1ae15c29817) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43a859) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3346288d)) (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12223c46889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c434831) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1857032aa)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xf61742d84b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023846f8dd)) (.fork (leaf 0x2022043c841) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b43582d) (leaf 0x12589a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2b45582d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1a432845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ea1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x6a054)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1626bd296)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc39837) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2b5)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b616c2981b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e234467851)) (.fork (leaf 0xe21bc35867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1da2f45682d) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1518f2)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xb215c2a849) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d21a432829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4768b1)) (.fork (leaf 0x1762bc568ab) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19a31461845)) (.fork (leaf 0xbe15c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61dc39853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023f4768dd)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 50 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1696cb594)) (leaf 0x17a2d44a835)) (.fork (leaf 0x1ae17c2b853) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2dc5789f)) (.fork (leaf 0xfa1742a81d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x19e27c4788b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635469853)) (.fork (leaf 0x108a0f) (leaf 0x128820))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x181efc2a8)) (leaf 0x17e2f45d89b)) (.fork (leaf 0xf21642a819) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043e879) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e634c59873)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b22644a889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1d439855) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x5602c)) (.fork (leaf 0x1622b454831) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x165ec4298)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xbe1642b847) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc33837) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d636c6588b)) (.fork (leaf 0xd219c23827) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5b8af)) (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17aeee2a4)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21642b849) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021f43a83d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de33c6584f)) (.fork (leaf 0xf61bc3584b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d62b45588b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842e851) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023f478881)) (.fork (leaf 0x1622bc54831) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x16fed829e)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021e42c839) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3344684d)) (.fork (leaf 0xf21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c631c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x112a23)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xbe16c2984b) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17a2c45682d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x103145) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfa1d432855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2402803004003004)) (.fork (leaf 0x1762d4598a3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x161ebc296)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21dc39867) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d636c668cb)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c629c51883) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x18ff1862e)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b616c2984b) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1a233c64851)) (.fork (leaf 0x1da1b43284d) (leaf 0x12689c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1da2f45688d) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x173ee02a0)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21a432829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722c454889) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2644a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 55 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x168eca592)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x1ae1642b817) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ee1dc33857) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da344668c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x120810))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1de2c45782f) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1548f8)) (leaf 0x1722d454839)) (.fork (leaf 0xf21642a849) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043f879) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1a432845) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b22644b889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d439835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x87)) (.fork (leaf 0x1822c4568a9) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1656c3298)) (leaf 0x16a2cc52895)) (.fork (leaf 0xb215c29817) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39837) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca29451825) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x63e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xba16c2a84d) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e639c718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466891)) (.fork (leaf 0xde1ac3384f) (leaf 0x12789e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1528f4)) (leaf 0x1822e45b899)) (.fork (leaf 0x1b21842c857) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021f43d85d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1021842f851) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e27c4c897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023fc78881)) (.fork (leaf 0x1822c4578a9) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 51 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(finish h)⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14f8ee)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xee15c23817) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e434859) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3746684d)) (.fork (leaf 0xe21a433849) (leaf 0x121892))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19631461883)) (.fork (leaf 0xc217c2d857) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a224447889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b635c69853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15687c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023846f8d1)) (.fork (leaf 0x20220430841) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac3284d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2c45688d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0xda19422825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21d432835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2d459893) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14c868)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x15222414809))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc33837) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2b9)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1922a444809) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x176ee65ca)) (leaf 0x1722dc5a899)) (.fork (leaf 0xb215c2a819) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10317b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de344678c7)) (.fork (leaf 0xde1b43582b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1d62bc568ab) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca31461845)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61cc29833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c4578ad) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14e8ec)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae15c29847) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021e43b839) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3446688d)) (.fork (leaf 0xf21a433865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023045e8b1)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da39452865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1558fa)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1b617c2e85b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043c871) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21b435865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d638c5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ae34c63897)) (.fork (leaf 0xea1cc32855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x5d03a)) (.fork (leaf 0x1e22c456891) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14d86a)) (leaf 0x17a2e45a895)) (.fork (leaf 0xb215c23817) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc33857) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da374668cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc758723e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2b452825) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2b44888d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2c45788f) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1538f6)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b21e42c857) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3d85f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023c460881)) (.fork (leaf 0x1822c457831) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x150870)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d21a433829) (leaf 0xced96242))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1de39c678af)) (.fork (leaf 0x15229c52889) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13625c49883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec3a873) (leaf 0x129822))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf617c2d84b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e639c728e3)) (.fork (leaf 0x14624c41803) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c66891)) (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2b45288d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ca1d432845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be35c4b857)) (.fork (leaf 0xfa1d42a835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1616bb574)) (leaf 0x1e62d459893)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ea1d432835) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x18c7112ae)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e2344678c9)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2b45282d) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1736df2a0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21a432849) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c4778ed)) (.fork (leaf 0x1622a452889) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ee39c53867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf61dc39833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x168eca29a)) (leaf 0x17a2d452895)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1b23544c859)) (.fork (leaf 0xee19c2b837) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba344668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc21742681d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3a472865)) (.fork (leaf 0x19e27c4888f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc4782f) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x154878)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21642a819) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61ac2582b) (leaf 0x124898))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762bc5582b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1b434865) (leaf 0xb8569236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1722644b889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b235c63857)) (.fork (leaf 0xf21d439855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba15429845) (leaf 0x7)) (.fork (leaf 0x1e22c457831) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x164ec2298)) (leaf 0x1e62ec59893)) (.fork (leaf 0xb215c29847) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39857) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xde1a433827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2bf)) (leaf 0x1121bd)) (.fork (leaf 0xc21742d81d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e639c718c3)) (.fork (leaf 0x13623c45883) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc35867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x152874)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc21642b819) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021f43d875) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be3446784f)) (.fork (leaf 0xf61b43582b) (leaf 0x123896))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1762b45588b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842f859) (leaf 0xb4561234))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1d239c64869)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc56831) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 51 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(start h 7 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x16ced229c)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ae17c2b847) (leaf 0xda19416825))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e43a839) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3746688d)) (.fork (leaf 0x1d21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x18e31461883)) (.fork (leaf 0x10615d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c718a7)) (.fork (leaf 0x16224447889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c428831) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x185703604)) (leaf 0x1762cc5589b)) (.fork (leaf 0x1b61742d84b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023846f8d9)) (.fork (leaf 0x20220438841) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b435865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1a432825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc2a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x79072)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1626bd578)) (leaf 0x1762dc59833)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc33857) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b633c658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2b7)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c48851)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1da2b44682d) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x176ee62a2)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b855) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be344678c7)) (.fork (leaf 0xf61bc3686b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e2b45588b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa25449815) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61dc39833) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f4768bd)) (.fork (leaf 0x1622bc568a9) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 50 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14e86c)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xae14c23817) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x106a0b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21a433865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da39462865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c437869) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15587a)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xf617c2e85b) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043e841) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x19e31c61847)) (.fork (leaf 0xea1a432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1d439835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea15429815) (leaf 0x5b036)) (.fork (leaf 0x1822c456891) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x165ec4586)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1ae17c2c857) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc2b837) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xba16c2681d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da39471865)) (.fork (leaf 0x19a2344580d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622bc5388f) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x153876)) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642b819) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de37c678c7)) (.fork (leaf 0xf61bc3582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1762bc558a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c851) (leaf 0xb6565234))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12b826))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e478881)) (.fork (leaf 0x1822c457891) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 51 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1706d929e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x10d1a7) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c632c61883)) (.fork (leaf 0xc217c2781f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ce38c53867)) (.fork (leaf 0x12e25449883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61d439853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x188f0a2ac)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b617c2d853) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2c45688d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0xea19422825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x105145) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1d432835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x640a813024043084)) (.fork (leaf 0x1762d459893) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 54 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x161ebc576)) (leaf 0x1762dc59893)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21dc39857) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b63346588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c62cc51883) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2b3)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234467851)) (.fork (leaf 0xfa1b42682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17a2b44682d) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x151872)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21642b855) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a432849) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba35462895)) (.fork (leaf 0xee1cc29833) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023f47a8ed)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1696cb29a)) (leaf 0x17a2d452835)) (.fork (leaf 0xbe15c29847) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ee1dc33837) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x120890))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15e27c4788b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635469893)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1816fb2a8)) (leaf 0x1722d44c839)) (.fork (leaf 0x1b21642a849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1be36c6789f)) (.fork (leaf 0x2022043f841) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1a432825) (leaf 0xb956b236))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1722644a889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d439865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x4e01c)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1656c3584)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1ae1642b853) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d636c658c3)) (.fork (leaf 0xee1a433847) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1742d855) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3545a875)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a6ed2a4)) (leaf 0x1822e45b839)) (.fork (leaf 0xf21642b849) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1151dd)) (.fork (leaf 0x1021f43d83d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61b43582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762b45582b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1151c5)) (.fork (leaf 0x1021842e859) (leaf 0xb5563234))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 51 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16f6d729e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1ae15c23817) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021e434839) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21a433829) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e2bc53827) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1d439833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1568fc)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d81b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023846e8d1)) (.fork (leaf 0x12622c41803) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b432845) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be35c63897)) (.fork (leaf 0xf21d42a835) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 54 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14c8e8)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc2b837) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d636c678cb)) (.fork (leaf 0xee1bc34867) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2bb)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1776e72a2)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b21642b855) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba36c6685d)) (.fork (leaf 0x104a07) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1762b4558a3) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2644a815) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61ec39853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622bc56891) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(start h 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x16bed029c)) (leaf 0x16e2cc53837)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e43a869) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3446684d)) (.fork (leaf 0xd219c32849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ba1742681d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea39462865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c434851) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x184f022aa)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1b61742d853) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x116a2b)) (.fork (leaf 0x2022043c861) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0x12581a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd219422825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1cc32835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x6604c)) (.fork (leaf 0x1622b448831) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 53 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1686c929a)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ae1642b847) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33837) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3346584d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10e1ed)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ba1742d81d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ca38c62865)) (.fork (leaf 0x19a2b44680d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2fc588af) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17def42a6)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642b819) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021fc3d83f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1762bc5588b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19231c61847)) (.fork (leaf 0x10218428821) (leaf 0x11b806))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb215429845) (leaf 0x5)) (.fork (leaf 0x1e22c457891) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 52 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [100, 97, 35] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1508f0)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21a432849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1622a453889) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19a324628c3)) (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1de39c63867)) (.fork (leaf 0x1a625c49883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61d439853) (leaf 0x1298a2))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ce394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c66851)) (.fork (leaf 0xe21b43282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca19422825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee35c63897)) (.fork (leaf 0xea1942a835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d459833) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15b429585890b69151e829860120a915164b98c7b12e10b5e83182d720c91506409881104cd14f64dc853c8a7f1d3457c453d936e099a28fc7bd191e1efa28ccbf3042a14062f785da89fb148c62c852489f726c452f8a3e89f31dbc3bb835889eb228443c44f397d62022277c9bb04cd13b64048bf289c70b5c31d44df8bb22fca26ec3310656098a26dc5030a1603a4297828a89670cec25944d7889a112414544d585ce2ce45d28bd289a72a4c54a826689a329645308bfe896b282c25a44c79492290c5ff44bb87b60f7413144b5941e0a42259c33504c512c65f58619015e09a2257c7c719161f0224fc12b025a0a2a24bc61b0ba912561eb83d504c5123e5f58273187a09ba23ec3cb0792098a1aec99906b911ee1c98399051511e68429094863f0c7c7704469863e3b7a231c31f1db910de18f8eda886b0c7c76c422f845e37d2219c22f1be5109e1178df0884b08bc6f7441b845e37b217dc2fb1bcd100617d8de487f30bec6f143f585f637821f9c2fb1bbd0c3e1878dc887e30c3c6e343eb861e37121f2c30f1b850f8e1878dc087a70d446b543c386a235a21d2c3511acd0e8e1a88d6487430c746a44323864634e21cfc3231a6d0c961928d2a86a70c9469443199a360d4c18c8d0c873b0d4c684438d97ca1ce2032cbe300c901365ef804c86f728e46588a3c86ef02d4264811c86e726c41aeca5f146d0d663e38c7b0f890c9e1e8826286431cac3e2431f9daa0b1c76b403f823a00fc091431b8126022218bca971532099a0e0c1c10f2d0c565f7836700e20dba187cdbd058a36fa17dcddb1bba060639b818117d50bc66e58c351b9908be6f482cd1bd504260848d94823304646d28d9505e2046419483511b4a08bc6ad8d6b1afa04646d38d851b1d0bc66b78c2d1ae108be6ca8d51184a354a08cc35902320d446b683291abe0c9c6a783231a7e08bc1878315062e0c6c17d82f12126424466742f185e2337217dc2fb19d50c6e18f8cf4862f0c6c6814315862e344a187c30f1a4508be1908d3082330d44194831d06460c946c08d831ade35c46b58d5b1aba35446a58d391a56046418c83151a1634346838cfb045e33e208ccd1b023234521accd851b250d4e1a98cf7054a33e21a9c31519f50d466b082cb1ac50ca618e83271a990c761948351063a0c6418a8d1d1a3e345c6858d0d1a0e33ec1168cf886a30c946964329864634ea193c327064a0c846974327864634f2192cd250592349a191cd33055e34d2190c30f063a3482187c317061e344218bc31b062e340218dc31f063633ca18fc31f064242448478ccc86430bc466d431f85f633a218ec30f0632343a187c317061e33fa18bc31b062e33c218dc31b063a423c8468cca863b0bc466c431b85f6339a18cc30f062a33f2187c317061e33ba18bc317063242348458cc886330bc466b431785f6339218ac30f19da0c5418b9089210e331218bc2f119a50c5617d8ce0861f0c3c18a908b2112331a18ac2f119a90c3e67182fb97c6337a178cbdf19a10b9e0048c7500150b6e0048c7300150b5e0048c7100150b560048c6f00150b4e0048c6d00150b460048c4d00150b3e0028c0f000d0b360028c0d000d0b2e0028c0b000d0b260028c09000d0b1e0008c0700050b160008c0500050abe0008c0300050a960008c0100050a465f28be117f50a2e5f18bdf17f1099e5f08be517ed098e5ef8be317e909765e5800a84b72f2400542579782002a123cb4900150916538800a848722e400142419166000a11fc73f000d08ee39e8006846b1b04001422f8d22000a116c68f000508ae003868d0009089e003868b0009083e0038689000908260038685000908060038683000907f60018681000107c6001867f000107be001867d000107b6001867b000107ae0018679000107a600186770001079e00486730015079600486710015078e004866f00150786004866d0015077e00486690015076e00486650015076632f800883ab197400441bd8cae00220ddc639001106e631a8008836f18c400441b38b6600220d8c5af001106be2d58008835b137c00441a389b600220ccc4d70011065e26a8008832b134c0044193864e00120c8c3250009063e1918004831b0c84002418b863e00120c4c31d0009061e18d8004830b0c640024183862e00120a9c3150009054616b8000829f0b4c000414d859e00020a5c2cb0011046e164800882270b1c004410d858a002207ac199000903be0cb800481db065400240e983260012071c1910009032e0c780048193063400240c783160012062c1890009030e0c380048183054400040bf829a000205ec14b000102ee06580048173032400240a5818e0012050c0c50009022e0618004810f03040024085817e0012041c0bd0009020605d800480ff02e4002407b810e000203cc07f000101de03d800480eb01e4002407380ee0012038c075000901be039800480db01c4002406b80de0012034c06d000900fe0358004806b01a40024031806a0002016c031000100ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x552347c2af019e02bc044463780ba1abc31b45a38b462fca022cbe9008a1a3a3c0c2af0ccd19de33b8bf2867b0cdc19e8372857f119c15f43d997e60f6424b477f8886308c21e45db9472320c51f41c797d2071c61881c88bb32fcc2ed8c690bb116de2db8124819b0b2c066477d8bb62fca3bbc5d517e51dd63cb8be8880b10145f84773858e22f232dc2db0cb51dc607f8be68edf276c5f8476d93ae2fc226aca6509a91d9616382d889c30b140aa440388062fc2203c40717e110262048bf0881b10345f842d385a61382205c40b17e11d76157808881f303e45f3410382062f9a07dc0fb17cd03f607e8be6820304045f3436786ce2fba3acc2a5006d0d961b28bee8eaf0b340cd45b585aa16d20e6c1cd17d11d460e38be880fb0b2403e41c383862fa20e5c1cb17d109b61368bea84df09bc5f5426b84d62faa138c27117d51d1e1b78bee86db0db45f7436986d22fba3a2c79517d1198e3c78be88a732dcc5f945358bae2fca173c2e70cc50fae29a853917f9012e0258bee864b0fac1928db30dbb36ac6d4813317cd0c9636e8be71b0a36241928d6f01aa35c23a1ceab054e3aa2300cf9b0c023e720e2c1c517d11d061a0834704c51cfe71587d31c591cf61dc84d7081d1ce65f380d3026203f2190c7cb06411cde257823f0f9e0a42399c07505151b6e36d8d188a8f151c82c472d8a8e415a36ec6dd1b3d1b3e3678d44816f02dc6aa472797de011403b83688cd309ec13c8bef05160bac334836e8e4b2fac05a82b704d116861278c3704a5163e2d0858f17f91c860b380f504a10e6e7a4839b1e951c7e73e88511cfd1c767cd8a111f391c5673e88571cfd1c06380811e8e272fbc1b3818906d11c463f0820d05220b3c145470f9d76119c75c470d9d163a3473e8e7f1ce2312c734470b94322ffa1b5c36b17dd1c265f380fb185203e2382c3110a4d1c0e5f786ff86de304c1b546fd960a1ad2377c17d11362faa375c2ef0bfe140a373c2eb0a5e141a372cbe70206304c07f46e385de17b428146e197d602d431182688dbf2fac13b82708b571d443ac826688cf22945f643c38b562fca1d2c7350f790e860b5863286a3119c5088bf086531da43b58266863b15d4281430f8b4a1a0a17dc2a50d290bc63b2875d04cd08be4d389a304cd04660908c23024d0426225844717f9041e51d8cb5146d037e17886df045e0bec1918dd9061e0f0c1d08119063a0ca41a88db91b5236ec6b78d85020e35bc6d48d4101be2f9a083cd491aba04246b78da9020e3542084cd6b1ab235a46bf8d8f021236821d0c3a11af20e921e1cd850786363c6d181191b751b7e3658e0285e3385c70a86df1c0a0bc470346df86463754200843307e31b2c700432387e21b7c36e8da306460f0c6c846df9b6e1b746ce8d951b6a36ac6178da88dbb0c8c1d2cd851b190c9618c8d7486470c641d08d7a86330e9436e86df06460c9436d83188dbf1b3c6a346dd816e355a36dcd150d5e345a36ccec705a23b2236bcf03059e3c1236acf1112363c4a369cfcd099a3f2a2f8d02b0b0a40b22a3c54720aa17c482945478a8e2fca368d07505b641da1e9d07d05ce41fa1e1c3a11afe0f4c05b83291ab50e861e186d10d9e0e82368c0b71ab11b3e6a08be7013e350a365cdf717da1db46fc46c79dee0c4c77a46c5812e2f9a134c26917d51b0e2778267121628da14dce7d053639fa05bcd51016e354a360cf431eae3d6435fcf491e963cf462f8f348d7b0a44165828a8d770c241a082d88d6f0b1c19982e305b11ad657a8cb315e10ed61da8bee8d672fc43588cb713b51ac64e98bf0847f1ef411f87c08d470edc1d6828a850b2fac1388269015a0a2c142828117f9194e5f586230ca61a4e5f58651015a0a2a329cbeb02ee194a348cf9b1f3a16e45108bf0871b1ef43e08181047e0e32347c20d03850c9e1e6832684e709cc5f5468d80fe020c126468b81760284126468995e2325c57b46858872061421f468386221472340ca85150e099a33fc79117d119f643c8bec8cd32fbc13b827904fa0a2c1d4866917f919ee108821304c519d65f7836f062a142c28181910ce919e624f804301f919de5c08a7d16e519d6074828a854f22341538be88ce7060c14546718ade15e45fe466f84f2058c129466d893e0a2c02181048bef17dc13e824e8cd705f4134466997de15bc1d5836e8ccf084c0444665921a244c133465f8a5e14c4145465d88f60da232cc9d517e1195e2f685de8ca709e4138465184d209bc063863b84f60a2a31cc09d01f518de59e87bc8c6b287451182908c67093460d82508b0b16145f746318a620594283462f8a620594284462d860e14bc315c527187614822d1c3bd0b4518a652d8a6517fd187618384590875183e4de86f7146d13be4de84ee807300e45f34547a0a641542a38b8717e1174e2ca85d28c0f1f1463c87c28c03285450982908bfb2a4454782668bf338c472345e39cfa09fc73f45d386220e422e5c9dd17e117262fa82508b8f40f416a903e8b733e6c2278f9c8b6f308409045b39eda3e0a2d8cfd705a63f622d7d05f0b5d0b5e16b90688b5f0b5c83345878b0e2fc22d6c5ed0bb916ae2ee8c470ba9168e2f685d88b232fcc2c6c6190a31161e2048c53081515c659b8af28a9b1d2444b87cd0f89152616a85488a674034299900e8a93) (ReplayFast.packedGroup 6 0x38b20fdce2b03f638b24a6cf9b08be3e724a3c2a504c524ee2908c570a4924de7f89000926b025c32f492b85e60bde5ef82f69253394c72d492382d2092a490c5ef0bbd247e0928685093d217e73e885f1cfd24567cd86351f39244e0b4850891eb02a406648f392da329c4b748f19c561f6471648bd9dc60bcc77241498a5a22f20a1cdab1b52050c0a4828a91cb3e4c7d348d7835e2ff246acaff16122ffa466cb31074923264778b2f12e50d461a8828a917b14ac5fe48bb8302147245cce5b1ce122de4708290916b162c2b5472597d6188c0bf872491671ddc30d8bea81af035c06c8262915f2fbc2be804706cd22b61368c3904dd22ae54b831706520bea454c5990b2a25a23afcbe90afa05a43af81a703891d7e5f4857d02d20b8c45381c48eb71d7c3ad8266914f069413148a58982034c248474f8ea61d3c133489f807618e244ecbe701ae21a242ac3d101ae215244ac76111272cdc577489186d231441b6488f97d609ec056826c911329fc540826690f329fc43c487f85522ff243ec755160a2be243dc33701b2214243cc8cb0f1518e65f382a30c710ac615882b917f921de170876490eb0c343b245ad8b5a2fca438cbf30c361ddc436c21f043a098a434cbe70546024407d486797d2160c0b48865838630fc0e2485d83e607dc1454859813a101242bcbef05de160c1b34855816602443c046fd8eaa1bf2429cbe9054605740e24851807a06ac3ac484f95122a2c133484d9512212e47387729093246451b44a797de292c2538bf0908f292c5f78be70afa011c1b442f385e62fba422cfa71f5216e47c78f711ef5182e296860b0a4d210e311817d0a391b3e80886ce90833fbc801483f9fde3ffa21bcfe51f8610da41ecf9f1f611ede7bb8f908f6b3ddc7c547b39e9e3d923d8c39f1e711ebe7928f388db33c9479f46d58db21b523d5ce831d311ea67418e9e8f4b193c73647a39cae39b23d0ce571ce517c62f88e4687c70f8c711479b9c16388a3ccc3e31c391c467058e1c8e1f1b443db8fa08da31b1c3da8f8c8d8f1b1c3d98f788d8f10d43d88f66886b0fd43d78f5087eb0e7c3878f3a873f1b1c1cf83f5086a3baa363c6c71e4d0e7e365839f0f563ac2365c6bd0f523a6a35ec6790f4a3a1233cc64f0f4639ba327c64f0f423962327c5f10f3639222f8c41b0d9638ca20dc3e30836387a18dc2af002611f418d43e387e60f8c70643b7803a006c5f380d30cf100de007800d054a017c26e8036875b0edc4c2898b075a1af22d4c7d9040a1c421a9cbc5163d019e2d48066809f16a402742c18c9e0b0218cc3191b320d4c3cc8db087e70c641f986d11b35151e2f885468f771eec2a3483b8be21f9241cc7bb0fc920de805901a906b402480d4833a0164062418d009203120b67f58ffa90573fac7fc48299f7611a2413cf991f5920967cb8fac90473e647d548219f2e3eaa40fcf6d1f0920767b78f8490373d147ad48199e8e3d6a407cf471eb920362138f308daf1b5c799431f9d4a0c7a401cea7063d200673d8e8e8fef39e474747f59cf63a423f9ce4f1cc51fb67288e6481bf037c71f47eb81be38f218cc7eb063235da3f5cd731b150f4e83683d2886741ac1e94401a0da41c21f8d06b20e10c8e1918e26873b0c8c71240df8646037c7144325873a383a191c7eb07e210cc20083250646375a3f5c39d1c251f9e1ce8e1087a741bc1e942d7a0c20b5a2a3d0510a8d1f9682785468e5b413439647bfa0961cb22f8d0290be11eee81385f08f2f40943cb47b9a0461e5a367d0210d9d1b4e80f86ce88d33f2423444639f8e118a2d8cfc50b621b4c7e845b18b623f723dbcf890f6b3dd43d9cf630f633d343d7cf370e1f1b1c79144279de2109a36bcef3084d1096777842487f33bb41fc46d59dd20fd2363c4350daa1b5c77386c71df11b5e36b8f068dab1b5478a431f9d6e0c7a1f2ceb507c90e8e75983a28db33abc1cf44358f5610d436c8ead0e1e3af236cc6d91d951eae74b87a99d021e9673587a39caa1e86722879b9c5e1b2e70d841b87c638221f9cdaf06a50f8e3cc86cb08360fcc6e78dad07c51b2e3658dfa8f33365c368cd731b0d02de68380b688f3341405b43d388f20f4c368907a87a70f4c841447988f21e6436890788f330f4c84045f18b8e40ec2f890328b8f171c82247978db640e42f890308db7171c82146cf8d9e40dc2f8902e8d9f171c820446988d21b4c7ea44698b623f82231c4630da63f4a231c5b11fbd10de21b86d31f9d10de2d88fda884f109c21b86c71e0110de36b8f0e884f1b5478e4425884a109c3638efe884f1b5c78644258daa3c6a1fcc3f9084a1b1c77e44258dae3c2a1fcc6d51e310fd61fa83f90d8e3bea1fcc6d71e110fd636a8f16863f0c7c1fa870f1d890fd636c8ed287cb11a41f2870f1d850f9636c8ed08747118c1d1870f1d810e8e36c8ece873f10dc1cf870f1d7d0e7e36c8ecc873b0e7421383251ba60fe21cec6cb1bfd0d4e1a9842507ea0f946e843538d9637f205bc3a3016e1b3c1cf8353073a1b6a339c04b17cd0dbe7e08fbf06de3efc2538fc086df292c5f842d9858e2fbc1b783150ce60b62328c65117d5199e15780af0ccd055616281a902f20552385cf9b1f3a1a44385478b858e242c47488bc81130abc04880888e0b185c38246bb858e1aea3c1c2c502be))) (q (q (ReplayFast.packedGroup 6 0x6e65f681b88333149427384e0832b2fb437c82c50dee099c0ca884f033206e60be84f2832b2fb437a8be70df606e404f81950ff906e65f686f517ce1bec5f889a502c2142428181930372197c29582f3125614c424f80c10a3a235c5c2863308321564359492b94e610765f684f283332fc446589a50a3a0c4c4858772832b2f9c00b81610a12140c12581930372197c298852b053e127c5fe8195033227f402180351256049409085b705f20b0415f841d145305ec28e44199422115420e841917fa044c5ad48d797ce19642acc4a717de05c602189fc821b2fb45f381090c7a190c2de85c50ba2156c2ac854b11ae027c5d086f9058a1bdc13386f517ce1bec5f889a5109e232c5c08bef0dfe19643b684a714521dcc189845d08aa1e2c5f78be702e21624145849f17fa010c07e8369021a2eda5d0c1611765235e5f78bed11ae2e843fe48d797da2f9c37f86fb0516127c02186e50202066425388d708ba162414f8bfc91af2fb45f386f9058a1bdc1338bf1134a2ec446b8b850b960bcc2858503037206bc05e8ba317f92ee605a84f2976f01ac08c4bb582c2092a5d9c4e10a2614220b8c17109c203a429048d7853e235a5d8cbf111962e042e548d782c2093428481bb11ad1bfe0c5818f0dfd2eb65f782ef0ce923b6476877297472fb436f4b9d86e6297c5b5c9110d8504265b587eb0c7a190c2de85c50ba204242b18b9d17d22e8c26b8bef17da2ea45f384a5025a2dc43a48bed0cfa20242338beb016a19aa5d4c6fb16be2e225d3cbed10122e965f58271184209b25d1cb6f1743056427080c704992e765b78be7173705745cbc2a304952e3e5f784a5115d2e360b0850297132f9c02184a502012e1e2528b3e96f728dc4248b7a96ff24645bdc9170a8104265f6810916ef02f40608b6d901229cc5f5410997da2dd405f8be70ffa202436f824d17d6042413c84d716d92dd60b084e096e70aac1254b6d97de0ecc252804306d12d96233889b16c92dae3f58bed0c7a190c2de85c50ba22db436f8b6a96cb2d945f546df8ffa20245f586df04ee04341274b71911a03e40218be696db02f45b68b6f97da1ff25b6c24d0496052c5b5c56d02112d9605a826896c31bec0818b5f825a2f9a5aec6f909dd2d6e5a8803f0d0a0a2a5a9cf351eaa3c843d74b51825602ac0914b4d81f6021c07e48b58ada22d25a4ce2b1c5a0814106828a968f13245a2c0b508712d0e3f383231c7638e44f4879a967f2fbc177857506cd032e0e280cb0ea12cee12580e3049d2ce6097813117f921de1dd830d10ed2cd64878b1e8baf2fcc2f685d68dd715d43754b33894a2fba552c9cb15490db65f7836518ba0db2596cbf1013a284c2ff8c6108092c862f98404963f299c37a8a36963716dc4fe8b15894e11b6266846d147d13d637a84f492c30b34148479993ea38645f389611b0a1e642fc89e90be11eee4f987ba86df0dbc41444379fc60dbc21b46cf93e61b3a369c9f30da52c4e1b785b08fcf27d43f34b0f917a1b52580c9f5117a27c41cfc39f1e7d2bee45e83f895db27d44f886bd8d7a3a7a574c8bd08492b9645e880c873b27d41ce432593ea0c9256fc9f107c727d41f1432393ea0c8a363c9f1117a27d43638f8a95bb27d445e89f107e92b6e4f889f5117a1ec256bc9f513e21e92569c9f513e219e2368c9f1117a27d43684ac193e227d445e8435886a3d9255ec9f1156b27d43cc46cb93ea27c43654ab393e22abe4fa86bd1d312ab64fa89f10be12a9e4fa89f108352a964fa89f107e52a8e4fa89f106312a7e4fa89f10c9f193c73947f381be1fca3f6c0df0fd920e64f988388a8f27cc2a3483b93e620ea3cbc9f30f2d1ee64f987b8905b3f8c416482b9fc620aa54ac36f08c52a2e1b784699f7a11a2540cfe31fcd29f67f18fe894f32ff40a4856d0a1129de30f8593098a0aec32382e694eb2f9c0968041020529ce0be84e094e3155c2c28af294df0c3421c4a6d838a01bc0e54a6b82fe09c2534c5e31d1529862648123024202c402f826294bb0404608877094b3034c0914a5797d21dd4643867e90cf2fa402382a310cd29567a483ad1e9529465f3849b007a03ea524cbef007a2242522c46711362fac10a848e945f39f414c8e7e944f114c22d8bfc942b0ccc19c826294272fc404e85ff080525d65f88f730b7225d2505cbeb0c4605fc1354a0793e228164fa841b0e7e17e2501c395072e2ff24ffc09d013e19624fecbe701fa306c0804253812e09ec12949fb82d227ea31ccbe7008e129431c49898bfe26224fdc0470b06073a4fcc9f3200e263c41b883b0f7227be16b89ed8f7e16bc4f747eb813a2f9a06fc9f50fd627e470c89f713da037a4fcc39d01bd27de0fd8e0493eb372c0b58dcc93e72cdc81a49f192c22f9a1b7c36f17dd27be83983d293db0c9419149eb8b2a15aa4f4c73f1c0d279618885950a39276e5f4803b0aee275e0b481c493ab1ca43ec87c493a72fcc30b85ac939736ac0998da8938f017c4e0c03b0eb126fe59b86ad12d126f632f84fc93731f2c39487c6936b03bc14549978f961ca41ac49958ada2ff24c9c7cb052126463e687c0931f14cc80a498d91821dca4c4c09d1245261e8009012930739f442d8e7e93031cfc71a49759ef6258e7c78fa28633361418c496188f2012c05b49559e523cf23f4ce2b0fd2) (ReplayFast.packedGroup 6 0x2fb415380658cfa327a026c5bb0b9a30942e685bb0116092c0de8e53145e09ec73380a51b522fac1478297185638145f4868b0d1a0b2c6348c1f0b822fb474986f70e861bd437c86fb054e36546c28d6f1862075402684cd0246049423386af182e0afc3a482c1137220143268bb30c9620f462a82c315b6307c2668be718ae0a4446f806495b72b6c3e784af0f8e1f040c085990a3a23ac2aa8ae718ca140a56dc9b9099a307c2e085bb0522237c2998adb1ffa0e9455c877309cd2b6e2e084cd13720a4446f8c691f5e3e6c2e68e4115462d0c7268e5f1cea0c9456f89811c96396c3868ea107ca2ba47388e871d3a0e8c57d8f2f140e1e8c3d58b0f1e563d0c70c873f16023d643f987f7063e1b5c4078c1f1ec23dac40e8f531ed23e04411836f1056416c2e790490b7620c4466855d0aaa140c179877315ce147c0c0851d07162b6c3d98f7d1f2a3e9c7db8a9514fa3fd4802901510760b5c62f8c04907b2fa45f685bb18dd01362dd85cd0d1a02946348bed0dea1bec0ea8c2b01160a5c147827b17d6092c0de8c3117ce1be437b8be9183e28fc2538101009601346388c691f5e17342dd868b1f36307c7b08bed0e863a4c13d8e671ca6390437d8d6f0dea36545518b431c9a397c73a8c2b1c0a2fa46c280a51b520c9456f89811c96396c3868ea107ca2ba45178e711d0e3a741d18afb1e5e281c3d187ab161e3cac7a1808b0d1a0a5c1478beb049606f46188a3f094e040479086d91eb23dac2e08be7189e3d547b48f8118723e4c7d38fb7152a29f40ea8c470f663df47c78fa31f662c4c5408ff70fe61fdc18f86d7101e2074411836f105a012c026905b0b9e41246398bed17ce2fa482d83bd1ee21ed45f7883d007a10dc24a8c2d058a40745d9824314f231aa639cbe70df21bdc60f83bd17e23dc43da8bef107a00f421b8495185a0b1480e8bb3009e29e2638c123024a305c15f82c10c9a192c637ca7918db1a04635cb3710f93196179877298bf3e8c3db8c5d877a3dc21c5c38b1e690b0e7f68c570522237c7f68be711861dcc54d8aa10cc60b0a46fc8db11be10ea62bcbe717d21f3c52b82c3809604042518bee80cf3d241da8f4a80cb1a04027877317de2fc417984a50805013e34088cb0ee5013663485cd0b761a2c13d8c2b014a022c60f8a3f094e1a340ea824b037a0a3c14b80190972048c09282d30d5e009460b82bf0586013c033804d140601920eac1d903aa048a62acf4b1e920ec45f74c4f97d22fb437d8f210e863a4c5178e531ade36a47028d850dea365450387a30f562c3c3d78c4f186a3cd2627ce0517d2386439f8adc989b3d2462f8f4a988f3d247a58197076a2ff261dc83d086d30e62148f8698632fb437c86f7186130d62648063024930c65f68917185f099c4024c2d9fe627e2615c5bb0b9a3094045824b18530a8c5f34c258c662f9a60fc9a9183d30860838c1f877a2fc260acbed0cfa119c64f826e981f2fcc29a8c670ef9303637c86f70bf9302e2988177127530264308267122e28da52eca5d17cd301e1788aee980b3ebc7d98b1315023fc480090130f2e27b2601c1490282051c32f4c01831e0a2a5fdc24b011609425fccbeb1cce1c7c5fbce711d0d2a965f38d8515492fd602081f7039d2f9648b877291eb127c47a463b84f218ea5f1cbe7008e0a8c07c4be18c8618f45014bdf8be6177a5eec51d030e149244fcbe709322f9c06c889e93671f2c39487c4935f2fcc30c82150bb121864d789b304cd1c5673e8e7f0e2a21845ff4bdb97de15d4175833b17b300f41b34bd797da15025eac5ff05da136a1f5c12f02620fac24f49958ae62652386ce8d0e1a399c73849839306217c1484bd382ba073a5e7c2ab09eb13d45f64b6b96d628da5e5cbef06d6313c1b44bc988ba138a5e3cbef0aea1062334c669178b15d45f74bc3819e03441314bc189462ff2393c7130e4e0a2a5dfca7d1fe92ef65f481a50ab12eee627840897671be437b826691af0474614811e82132d9c08482c517da16f42e285cf11ae2d7437c86f704ce2ecc5dbc90b0ee6239c475877e97671be416286f704ce2f9c1798b710333232c0cc4b6d887e315421e48d791ae2db40848ba397da17142e7880917d6297c0dd4ba192162c7a5b8cbf1081a30742034b6d899a235e3248bed058a235c361c8130d8524ae176828a91af042419ec6490b8a173c5b48bed058a202419e8bea8d67129c51c46698cd22fba19ec1e9173a244451b84cd037702d421f410d80b216da084cbed0ba2235c086864902122fc44d28bed0b8a17442e781bb1236158c51b8a39099a129c5f38bef067a24ac05e86b3101106ee2e881bb017a030449548d797d206945b6815d17d1027e04f8be68ab32fa42be85588d672fb45f58ba5016a038c342874916ca0a2c24f867d046e2dc2334c891008619a20ddc8d717da17440b084e116de154c31e86430b7a129c5f38bef0c661bfc0dd880917d61acc13b828b00860da40d183b317f9235e324810917e22694086837a8d672fac2de85d102b22f9a32ec2c908b20a2a2acc047038910665f7832f0cb904360848bf1134a0b145f685bd0df21bdc133810d09a61062273c2f3063a2fba0acc15904f218ca20cc8790f1606661798bef02c20c720cac0590249043608681090c7a190c2de85c50ba2173c0ca85530332)) (q (ReplayFast.packedGroup 6 0x2faa2ebcbf30c920f142eb4d999b122fb26cbc50b186e141a6c9c63b0b41359630d8d649b232efc8024d8f921624441334d8d97e617bc26f850902c212526c5cbf30c36168a6c4cb650cf92c762528bd886a70d4c58e4d7d894a35f2453c1a7114d361e3d58b0e978f2fbc1458043178d360e17785ed0a1536063cb8c831a0935fe17787469afb010c1b842879cfa0a1c73f425382d20a8c1294d5b894a356a6bdcd711b2a272c5534d7984ce21843b9415582c20552139c63b04e52a965528d719ade03546b84d779cba39c468f4d7599aa3d026b9c8a317fd35b62bb89129ad7186c6b4c3bd0be6137a6b3c0b30871359632483cf1241358e3fc87fb04cd358623d828f1405097612e867c875b0eb42a24a29862228a225dc1a7034a12ea6afc06b006a0daa6aecbe71abe04b46ae849e9abf27f4021865f1ab20a2a6aec65f1ab1356e5f882ef1659356617586e7186e142a4b0c459143a25826abc62316892d1e1888623168d35566a28b63166e351c6a882f115e6161406a8d3904ce1aac17d82a51a9235145418be701a6012c51b84cd17de354c5f58623016a35540a88bc29aab2fac3118bed002e0584373817d1aaa1e1433e867b16c935565f5817d17da2fa45f58623042e1c945b28d070546223c3e080450515354e5f688089aa3351c0f48bd682a32fbc171830d06ce054421c4d4f9e921a8c7a54d4d95f6352e7438e9c99a73d246698f4a9a930354253847788ee0dea630cc610871351e54b8d45912a2fb2630cc610875350e5f389fd0206129c4ff4d4182be140a69fc17d0f052c4e66e8b1313ea22f44f8870f1f692bee66e8afa961f33745874d3d99ba0f92401ccdd100534ee66e831e95bb337456e4ac199ba2b024b0c961051534e60f78a99180d34de17f87649a6b0c4438280c90a3917a62f4865a9a671384698c49509bd301e59b8c069a5f05fc2944d2d8886021421c4d2b84360f5c05880889a53059c29885089a4f1c747c349299d161c3438f89289a4b253448a82c90cbd348e2c28d219536140a671c4a70936129451c8ce2996f1a9465b472b8e561f543e247ef9c561fbc716498b9e92262c7a54d1f8bc63a1a68ec5eb0cb5145628a8ffc9117220c4458bfe9a371a943e787c09a33129c4574d1783d607a437c8b9c9a2b0b3c1484c9798f2325a07bc097020903ce07980f706cd344e18e85751a2303a42854d0f812e311a686c0a504dd342e13e827717f9342605481269a0f2fac13c8177174934167f889869a072f9c0958c96978312b45e04d01921e13ea67fc90f06b9337675582ab1d510c8e66e832318863882191c3231c71310e7158e2d1886386267ecf611ebe0f061e089a917e133ee3018b81081133e61088a7299ef0274151824b188a092267ac491093a124c5fe4cf397de15d41718366938f069c4e34cf197ce1294023870886372f0c18d4cef8c3205f42904c9998f231ec64c80cc99272bdc6498aee99db130401f4ceb9c6a1cfc0fdce070f362fa471a8e3703f638643884ac395863ff2674cc8319cf3e8c7d2871d1f0e1ed2672c3c119c726945f84c4b9cfa0a5473f480197e617bc60747f590021fd473e8e7f1cea39a46258e6699432fcc650853899c314bc298865f093e325a545ca8b1059337e545882a95f70e8c57d439d873a38e266ec3231c7520b653e882c99b729f47fb4cd996263e7c7da4ae995d222f4213c4271e65335e5748f2e99ab2ba47964b1396262a0254acfb91529070633981c098cb16e45f889150fbe1f6c38542ab85562f9a027c1f1009d2ebe0fe8a970cca319247ac02111e929ae5f3812d1786040242ccbf10bfe2162273c8cb09cd189e5d78beb0c4e29aa4fdc2a313f5271e06889c6916715d42c1858517d21d5435a47ff8ffa2fcc3ff87f1116521364db884c90a30cec428431b801a0c6a652c05d19491bfe37f8bee90ef0cd443b4cd3930a1a8c4c5896099a30eec17286ba8d6f0f3418686b6912322445f74879934621e23cdc7e70f35333e0548122999b246448b826699972eac29c4cc99326295a663cb8117e533167db8a949987189c29c4cbf8d5a1ef265dcbe7007a040265bc7cf0f8532ce261849081ab03545f34cb18246305c0924c578d021a221b7c36f105501360268c57194f05a45f44ca581a2067c4e0406798aa019c5fe4c9d954e2ab460cc5f903f63862093c1231832049a64cc07f0106093a64bcbe7012e1b92648c90b191b24446174c8b94f62cbc43e4c879f46320e5408fb3162531fe5f68021003219f42338c9f0ca202a45f54c71865e2fba62bcc7f009a31c411ec23d0b8216ec2e68bed0eaa315a640c4311f0d31fe638804d189f08f42e085bb0b9a2fb43aa8c4e915b22b45f54c718b76173463d85cd0b7631e463886c498f7028405d824e98f3021c052824e93271f3c4c94c7198d2307c6388c6f9472246448b8c6f18eb2fac639cbed185d31c602681610b9a16ec25380278d8a009c638875517d931c636285c10b7617346278c5798ae0b0c6378bea804f093c05280f90ee2009c24a4c6f8042006431d80ad019930be4038c2e989f2fb405d8085189d315e5f680a50102313e12782a71829311e010801f003218ec47a4c2d8042007c0a18be6809b2fb42e685bb15b60134602cc2b17d22fac5fd875505852b6e2dd85cd0042006431d8c248587) (ReplayFast.packedGroup 6 0x38f64878cbc9bab197c6ea4e3b97de160c5f44e398c2e098c24a8a6e9c6b38d46ed4cbd95e632f457745a98b5238b26b3c3d71acd38c62c18dd49c47013423d4e0d9ea6377a6fac09708f51ace70786b306cd0ea61d48d0a9b971c442fc4dc9813a1cf26e0c2190436098a6dfc08301762db26c0c5f91cb9348e6918af29abf228465f4d5d8bf21e8a692c0c904d933ae7cd8f9d129a2582369c6d319c31cb42d74cd38f5e334c6f24c139e563cf24b0ca2312c126ce6d9826c932f3e3c49acf531bbe3dea167c295059e260a45bce2b1c5a2d241658df490ff39747338bf91ce236fa3f6cf8f190d1e6674e8afa8d9717e472e8e70811b02343ae42558c7609522afc5fb17f9153e18487648a231b2c58743ad8b063742114c89b132d088e4fe8be7008224d452e40e18a22153c2af85930b1215842ae890f044603841d682288a232f9c5f78be90ac2143e15181690ab108a65f38bef1c06185c6cb8d1d171a17bc28885310a5a21fc281850f0946304c6a48bfd053e33847068d5f04521d64711450f97de0d9c33a803d092a34b21d6cbe717da15745f7890f0abe038470186170a9e2d0445b887d150a2a1c5d98a39094e0d9c01e8dc1100103865a08bed0b2a2f9c5f7890f17e622dc11189cb0b2e153c2af87031e422a943f383230fda377470c8e2119d6376c73087f51e6a164c2c48d850ac2365c28a85110a1e144c7198dd71ca6396c14c880315ca03846cb8be70e062fbc70780d31c6213040388ce101560eb421d40e1963e36543cc87a110fe038470288af054627ec6a4807719c103864878bf3116e35747b88b1f1b2a375c72989cb0e7e3c8470c8ad31d123a8c6e48d3d15f633547948f410d823cf44078dd90b66243c58f8faf0ec2375c5f988b71b2e14c43818191093e14cc7f690471f0e2fbc6ae8f711efe3e4c413836f1062349411f89b30d5e1aac5f585b717ae352406882c706ce19ec07380e09a4b14c42998d2514aa3e9c6c0487f8a5a2f9c3818bef099a2c540cb8a37062a0354670829f10fd36067a98cc51bbe2efc7bd90051f1e40547d18d811b9535765f784a50bfe31840558bac875b0a7c11dc2a9144d088e5a0855d0abe2f9c2ca8bef17da357452f890f0b2e1d842a78d970a1e144c71983ad047617bc70f8cff0a06129c06a831506ce338401e82231c4538ce233889b16ca2fac62280b504d5357648788b710fa2fcc5428a871c06311e5d98cfe875b2d045f68bf30b2a243c45b8a5f0b2e1d845f3854f0abe1c0c5f785931b2e14c411d8e1f06e6129c06a84ed062a33846ae8beb18360a7c1548c470346052211dcbe70e062fbc6e68e0f0ce601c45f380d31a36365c1d68ce10f960aac3e2823b0ee922de541887c875b365c7188531059622dc1d64e3197ce034c24d8d970a623572717c6a50f81379e7be8f8f19ce379c7d1485180ba03444284c9d993a098a01bc03d006d38a605a88d69c4f1abc08c4e25807a1d62711cb8d092a248270fca5f121e28fa68ec2a9095a34725c6c5ef171938764508e1b993619f270bc39b1e3d385624e865a9c2717943be4e118f5e3792707cbef09360d9a706cbe717de1c0c3728191093d375e5f987fc81c303842d08d491bad37de2638df681c303940708366886f10dc3688f870e3a30ea5cccb990a7104de055813708a60332705c8d91319382646e898c9c070f3c24d88a49c0329ec43e4df99c322af46fc4dff8d560bea425c8cb109537f63cb8dca9bf7253414584599f3611647ce4df98bf227a445e4df78c52290232ecf9b1f3a253432e891482af05bc0ab4df58fb21f841484df382ba33e26f8c8cb10990a5673e82951cfd37be0ae84e09bdb0f3c1e14deb85960a426e9c1770ead2b4601c8dd2959f2b3c5688bfe930b26141484de9987610dc6f3c5b91ee1327624a86ba8f7f1efc2d74b1397e61784304877c93e317842f38bfc917b366c6b88c9c8e1f33f46cd8d71162510de67e8d711b36337421b88bd13e227d43878fb093f336744fc47999ae2366c3cc4a079b3635c45034de599fa1eca580cd9b1ae233745804aed9ae2366c576481f99fa207a2d9ccfd0b652b7e6b88ade8d8f33f46b88d9b19ba1b1a56ecd711b362b7256bcd711b362b5a569cd711b362b4a368ccfd1b3635c466e86d0957b35c455e46cb9ae2366c3654ab39ae2366c5594aad9ae2366c5564aa79ae22a9a551cd71154517e66cd85f8953f366c6b88a9e9bc7366c3f940df9b36037c7278e649bc3367416b45af9b3a16ba6efccfd1ed137766cd8e4c9bb7366c7254dd999fa3daa6ebc747062a064431d4dd582d217bc2864dd380a21d621c0c3810b6d37460b485ef0a0504d61598135199d373e0b784e09b9b2fbc24d88ae9583366c67e8d7115ba1ecc6cf8ac09b97367441d89ee9b93366c6b88e5315a61ea45768dc78bc6399a6e2c0ed04a1370e3778b649b832fcc1e18219092936fe7448e530f4536f65c08dbb813a2fc26dcc90f147536de3568b370f8136d63d48afa9b6706043de4db1899a298c21d4daf8b0607126d6c19301ea0a2a600c0b900ea30026d3c0ef01d207320abc15709c136965f7858306c9368e30b86231b4313cc5f94d9f989a3cd26ced05b0c4a41723f6cd9b1c9a1fb214cce770e190a5614c82950515366e720821694d32fac7348e7514d1085e5f6880b042e)))) (q (q (q (ReplayFast.packedGroup 6 0x1d542b58643058637d2142cbeb1d4e2fbc2ba87031c4615aa0bcc179050905ce10b835f0c1222143f887fb1c262fac37a87ff0c9218f45f7856f0aea1d5438186670cfa0e541cc839308ce186c142817308f602b46df826e8c133b5c10b835f0b3e17bc37a8bef1da215d42bc829f0eaa1c0c2b582c30c92190c5f58a030c123ab426f4e138fe22fac32186151c253b465f785790bde15d410b8df51da2190c5f588090a693b5e0d481ab06be3a2a76ac0c90186141a688cd110a0502361318dc1178602326facbef0e060a3431985a102ce37d2769c0d10eb13b467538bef0aea1c0c1cc83931931189e5f98539042e189a767c5b3104115be2b783970e05327e25e83cf193d15e631e85789d9b13342618106851b0e4c1cc828c9d8f17cc04e84a508fa103a754c9c704c50a4e442871b0e890a36149828c9c033334700435f9d8e0d7c43dc08917cd0d7e43d86f506be2fcc40888131d51326631d8c99051521ee5f78ec702aa0b8c43d8be69d97188c765415584220552765c3111a5d3b26131867b02a921ee42a887b04c53b1e1af8da0828f0adc5f541418282051c14549979906265c7d14ec597fa342c14f824e9d832bfc57c42818502280a754ca671b1e041a64fc0d70936124261acd8f06b9261e7fe8533130d199e53186f5020e1fe4666435f9d52086c7608be706be034406a808917d634ac26485ef00c6167c75b8bef05c61d547558bc31b820b0c5ba816102da327c06a867d0fe22dcc5fd80e5178d0d7e754835f0437086c2b2880086bf3b045f38d2b0992018c2cf8eb717de0b8c4288eab1b82098c5ba816d0cce127c0e98c3506ae02ac5e3828b06be01f2755c1ab1d550d5e1aa835713f90a4e14b8293051534d630b8d348113018c04440ff812e03fa761cccd1481326604b8c989917243c6454ec19d8219247548ebc9d832cd47548ebf9352269c53385ef1a3a2fac37a8107100a333275ec2171001347610a861b09bd086e10c821b0e812fde72d8bf70f3115e62bc8d1c9a63186c6984ebb89a623b2333ceb70ccd3ae60d4821902f62dd2514c61714513ade0a98189072134260958d089d533aa44044ea784f23a9a754cbe71d523ad60318beb01130adc757407997ce2f0c131808900f22cec759c49f0dc93ac65e1810c9d5f132471445af8a8e1b3c2d74ea99d523ab64d28b349d533aa45f34eab8352098a754c3cf17de126c1a1864919653a9e0b3863290f7018443d4ccf8256333a752ce871a793a8e5fd828a9af72f9c6c28d7a9d3f3d5c40f4de98d8e37a2728cbf30c2e137a691cd2315dd15665f482a30ab1301e4878e51180d385642f8a2f0b510806100891493af0a8c4eb44018bf638521e9c40107a53a6e05581249d33186c24a85de81c32fa40708e3f8aee3742709c2170ffa1dda6f9c21d1a7d32ce0698cb29b9b335c7a0468f8946342a2f4c21f0d1d0ab615685e88bd717ac70941bb834a37ca0dbc61b037503860708e3e8347068c0db484b94be345c307884f1096099a444c6f90dee2ecc44488cb11d9359e5f783371b9910ce06a8d0287e30fc42194bf98c36359a3ebcbf90f311f563ea87d717fd3a5e542884a9d232a8c3884e8f9eae377271fcb411c7d3a362f9809d049d384e2f28b3887031814709437d86fa0e02745cd2b193933a63db8ce89a4b2fac742863b1a4a0a2a742c193060610ea741c9ff04953a0602c807c9c8f394c72d87a11c8d38de7ca8fa6935f17bc4d74e1d9ca62ace5698d871b8e2aca6d5c12b025e04b46d54d6194c61bd451e43a99a160ebc1d4428d9ac20a345014de1804202a432845a98b5238aa18dc013002a0c6a574c80315d1376669d8ae895cb34ec57244019bc210021f8cde107e1207e6ec881e9bcf37647c04ddd9bb23dfa1cec39d1bb90c8e1918ddc9a7b3a8c69e4ddb9c6e376a699cd3317e5372624c8dc881ff0aac07f4b7d96fa2fca6b4cd6917e536b670e8bec9097266c4254b1d963a2fba6b5cd6b17e5359610a8d6497ab113431183b9097a02b41888444809f07b40274baf83e22eba47ac01f11e9196e010801d17a918fe31f865a806f034401b4d2b819e34aa43fc7f117d907060b581c08e3f1c7c43f49759bce25d2587c0bb1b592b5e56b8b0e9cf7226c4664e7996722962086c12d02191cae44b872a9ce702443474acf959e403a333c49f0241028e04a8666811b028c0464ab395662c3a737c90f15dd35de134808304e12bee7438db48e3f1c7c6bb43a9875218ea576caed15f5232652f88c89cdb17e43d04ad795ae39ae2f187aa96fb2df429c4e6580a20a2a0fdc1fb1bb5398e7aa8dde9cb3127c6584e57856605226d5c1311b55395637b8ccc9b5727c426d471f8e3e3a1a0dbc1b717f91cb6183828a827b36ac09e8da88b5f378439684010b5e0f4a521ca4314b628fa32dc5810bce1274156865a8e3f1c7c7344e518d5617f2626cc4d161d393e05a82b711ad347e68f8bea93f333145df89f89c93336c8024c4d9aba1eaa4c2cf491e96262c4c24b539bbe31345a94e4790fe347a6d7cbe9008e36ba6f6cbf30c2e37b20a2c145180539162c28d969c873a8469e46319c862fcc71d8bed17de2fa45a08be70546011c4878e4502d207143b38aef15322a5c3188d970dce2ecc24f8ce31aaa088a722c7611979390e5a08be91c76374471fcbed0ec2) (ReplayFast.packedGroup 6 0x2b047bd8f950f6e3e9c7d18cc519062efc7f89005131e261c3cb854707a63384367883f0ace10dc01b8f348b5f2fac29881770a12038c5d2434f97da2f9c73984f2811b192448d84fb094e0cd419d855117da2f9c06a85cf0b5e04ac04689fd058a0d3c4258b8c8b5f2f9c0848b96836f3a4c03c8e051dee2fa45f68649036e17442e28bef076631ac7c38faf16de354c70c873f1b0a1bd46ca8be71396281c77d8f211e52132479a8f3d1c1a0c941918e211c6a398472e8e770e1a390c66b86c11bce3e4c4228cc51b6a1ebc6f289751906336c06f87f515d23d0c407881f104e2a2c7fe9005106e394c5f58e690bc637a46118ff31fda14cc4c78987107e1e5c2d74c6b9e923d2c3518d071aa5308e37b86f9109e20446c78c6a87670b2c010801f00322fb437b86f900f22fa477b874916d217142e88d530d26223c233818106b22d9c40885411326363c70541b797de2fb45f386f70dea035437c8b690b9e16f42e285d10c7a190c6958d5317d6341c0db80b51aae2d6c189830d05662d9c40885411b1e1dcc17988cb09ce308c1d98575096639940d8c7031b2e06c45134efd97ce010c09680fc9ccb1a14732891e9df72a7c3cc4ef797de173c77b83351df30b8c43a4ef797ce21442e78ef71d72023277bc10917ce214469582629dbf3e946414ec79b1e2c7a1b8c37117dd060e0c18d7d8b7a1744338437197ce060c2de85d1013a0dc4338c24d16dd0dc65f384a50b7a173c1b880bb1dbd0dc62e88be71dd6173c31e864302120b862598d5317d609dc13c827d07520dc400882e10eca3b1c0c2863b0aea35f2174cbe705c20ba45e1828b093e2e221b8c4b317ce12945e18263197600f4098849f0ce20ba41b84ef597ce09e4777c5e908121014131818b051600e45354ee9894e0dea611c5c50ba2042405e80bb17492e7663f82ab18f52e1e568828a881f17442e285bd013a23d42078eeb0b9e2e1c2248bbb17dd2e1e24f8109167f0a2c13180510b6e107247ac0c301c62e9a207c09d0b9e16f459984050812062c77780d11666093e611809d0b8a174412781150ee204041188039174e030c26b424f81a202741278119004a0402127c12d0ca2354a0c1c183049d0ece5f6880917d6173c2e285d11ce6098c08480bd04f62e92127cbed1012204440986491b1e2f9c1d98beb0b9e2f9c04e85e90b8a17441278231174a02f41318bef007a0cec5c343b38a822ecc1528d1711e9093e5f3840f0766093c5f7440f96d2242c5f385cf0b7a1dcc5f782f3094a093c777840e87672da448581fd0482239c77a424f97ce129401e87088307060c03c8be905ca0b1c2de85d117da18f4321824f058e2fb416cc6f90a81093e77487fd102620243a78beb17de19f42ba82ab0fd6093c5f383a90e05060e3248bed0ba217142de85cf16d22f9c23382e5002e00440c18bed10dd060e774837b0eca129c59f8bef008615d43a3818311362dbc5f58ea71d8e194404282d887572f0c131805d02310ea613c827b07520eac1d9828a80f32fbc5ce8be700f22dbc2de85d10212025c5cd407980f22f9c5cbcd2b096501e603c8d2b114d01e65f38b9d178619245f78be7008e15f403c85d116de16f41518b97192e0a2c38984a70dfe173c2e28d01060e1dfa03ccb6f17ce0a8c5f78b9d0b9e16f42e88019003a042403c8bc3034e0cec5684ef58b9e17145f688f51dde2edc5d94ef382fe0adc13a4ea98df21bdc27748f591ea173c2de85c50ba219247758eef04c610fc08484cd013228ec08384a7081113be269826709de1e2a74dc7411d5135062bb8d4091eb02ac05888f4863b04ac74d415f82be0c72778c87f17d53bbe2e88eeb089a23d2775c0b1063523d60848262851323d4141828917f92e7677582e317dd2d164d28813102220245ce8b6b17d613345a24eed83021f0a775c5cf002e00545f784b310e93ba619a8bee8d671acc5f94285934a0a145f94cc199822bc2773cb3115e92eee5f88bbb080d24a672d8a691cee24a2134c1810e6a09a2770ca5f121e23bc4b440cd889a02ac09580cc9dbf0bbc2074edd8c4611126e9c65f051618ec6e94a9f954a1f9c7108e351cba2a7c38f8aec9db72c145784acf959e403276cc09105193b5e6ca89cb15793b4632f8d6c96932d2439f8be884e32fac131867b02fa09c2765c4d716e1275e4eb8be893b72fa415189da9c472e1c5f74add9ca62fac73485e315b9384e5f3809d054633c26fac37b147e37164858bb29b6b36145f38d95139638725cbc1631b8a073a576caa50fce388471a87110bf2391c7298ad395a62bb46e38db487e33ff47f99001202e20ec1f887bf130e1e5a3ffc8a70afa15aa0b9c17318e11ace30c84de86bf059c298850482e72f9c5f7835f0aea1c0c1cc859f02e613b45f5817f1d96188c32f888f042d199e15485a08c1317d4271456f9d4e3262200c5730c820aa4200428d82d22e5a0b9c17317cd0a164d489a51a3905ce0b982850fe23ad2142c5ef1dae085c1af859f17de15d442885790e0615ac321828d0c660584745417982c218ca0b9ced7042e0d7c2cf817313521bd414288850fe21fe43fd8beb17de15bc2ba87550e0615ac666839507320e4c321863d0b821acc33e803d08ce05e424a42858dea05cc76b821706be167c2f782850bde167c37a8ed7042e0d7c5f785750af2)) (q (ReplayFast.packedGroup 6 0x24a47214f6f8b12164c5fe4f6d899a299c46b4a07940e1e8a7b3c1810dde1ef2300cf6510d90d4630083509033203c40c8d9f1e813d9626480b5061210da7b1caa50e213d7e179876e9a3f347c3cc4f5d9c4238d277ac1531de93d6e66685fd1e453d5e19a87649eab17fc7534e7797de0cec58e4c0197e2172c5258e768313300424f8189080526ce4d483cf0bb51cce07e87130e6522b645689b29ea32d042cb87490f8118260f08d0b0c1139e61598e789e9f356431d4f4d97660dca7a3cbf11332172a7a2c5a514513cfe59b890f15e527ae19789ea9db7236c4618d789c5b2cdc71e49d38d023b6a3f1cbf3077a274a3eece2b1c5a1f743f18bfe997f2cdc65f4deb8fde37aa5ddcbf1077a17cc5dd45119ca6178c2884f3b8c0636f42024f3992360cbc65e4f378c2e2f7a700cb311c013cce4878894997328ec65c8a389e6303140e74f27921e37a2792cbe902d236ba791c76116622bba4f5c57513d53c762c2857515e9215e5f784a5008e215a78dcbf3151a22aa78cc6310a4d2ed62f78bb49b9f243c425415b82b6373a78bc91905f514ee0b08a728a6f0fac29b853b167137d66c78a5f12d111d623a84a71be93c562c4852b131d3c4e06980d5146d3c460b080171b8217bc5fd4f0f9ab62fc2786c5950e093c2e1de84d708893c26450846711360ddc5f54f0784c612542a7c2e30a9d0d4e1a98be89e0b052428445618ac2263a781c2150c653c063aa88369bd71fa46f58b489a47243c3a68b371a451cce5a6873311213bfe13388e71af13bee340887c9def2cdc68d4ef5889210f2777c31717e53b9e19b87fe994b0d2c6524ebb8f06098a74bcbef0afa011c3894e778eda027c07d4e658c32302a70dcb31064137f62c28575106d1cee39d8a549bf3034c4fe4de9951a2cbc5774dcb97e20ee404d4db38b723e8a6bfc2170ffa2622486c90d1d2d35ce18884c9088934c65f986491bd9150e13e854309c52626151898896670c444214a07954a2cca45eca07117a2fa2680c3110719327e5f38bc31a0531066948c5106bd1cae3a483210e5635ca42fc5e310be2faa556c0790cad0e761ce8e2b06460c947038e05188238b2196c32d193d22264cc8888953f2ab454f4ce1955a3bea665cd3117e533060f88eba8137026c5f844a99a3a2fca1c0c38117e50ab625482ac98d7386c5f64c2381320332032c06517d9271e1a389c6935f26bc5f9435186a23e6a455cccb17e5216600e801916911cee011801f16910e36311843a86a7011c42943398c4618b212ec50910b2072a08bc117066e2fba123c30702ee127a08bcbef06720ccc33d891b090a2fbc5f688950672122c1998871152e19cc48d848d090a11cc23f8bef17da225419c848b06662cdc3b08871152e2a645468623022e02d45798585197a091c233889b1b862d942478bcb024628540bb80a50eba08e42a3424797da2ecc5eb825d0cfa0bec40487850e4a0e343e0873b048e0d4a339c6ab0a81045e54b8bed15322ecc3b08b3709ea1ab4450881310120aac4558c230ce6045c07e4c238e4a36cc3704c038e9a2bca5e5c0b519d92e5e6b18bec952b339c54a4601859a1802599cdf906e12b762a08bf2936b404c8238dfc931f149c61e852286a33e744a6835090b329b44da414597e20bbc42c413f9806051409f865e84eb15f45e540858176021413a4975951a152a425c6f514ce041a41fcb2f181a39ba41bccc115e5026e04d844d08111c8e10b88090ffa19bc5f546cf960a2fa40238bee8c73035431c427384e62faa360c84f17e516be5f785751afd152e597890f192510de00b8011092a186c21c440f9c6a1cfc0fd43b38ec62fb21b8ce1917d2381439f8dca869f16242c98b38836f1d545f4410994f63b9a061cbeb011a007c64c408d97d618ec145863301862e9203cc07917e22d9c1b8407980f22fa40468b6f0c922da45f687490b9e16f42e285d117ce204c4088809168a30d45b58ec717d6133405a843f173a04240c1cbeb016a34ac683830d1c722f0c732408d97da02345dc818316d219244088bb317de21e42ba85bd1d520bcc68982c70dee363c5f386f501aa173c2e283b31a562e3425982630cea129c58a84fb1cc9060e5f686f90dee02342698bf106e10236046818317e22f9c5994183830604245f88bed17ce1bd406a85cf0b7a17440db8bf10fd506de20281b705ca103c3198d531dea2faa0dbc87f17d62fb40c1810917e22f9c37b86f90b9e16f42e285d1080a0b947778177174a03d4292854b0b5e213c1b8418397e22f9c2e785bd0132102405d818316cd02361d981b70c922fb437b808d0d9e2042046c64917ce16f42e781b717de023408485d10b8a0d3c6a985750b5e151c3918bed0c922f9c2de8bef0aea17442e2807917d22da477b81b71aa616bc2a3812d14be035401e843700a21b044fe47238086098c67984a71a011b3e6c7884a8d831f2c37a80d50e92129c6fa872306b2119c08c454785160bac26d44379ffa14cc7f686491f5e06dc38e8e9300f23814192832317d23bdc39f8e191c4238d47308bed17ce272c6c286f51b2a281c72e8e770e1a390c77d8cd71e423ca436080df0fea2ba47a1880f103e2fbc046803d1c463dc46ee882306de20c42e885bd17d639a456b86d90ffa14cc7f68e6917d63ff44e58e5315ba3a9c2f18e6314aa) (ReplayFast.packedGroup 6 0x2fa42bb8a6c9a9f353c5f746bf9d3e1afc40f4fcb95463c2e7bb8e069d63126c81745c98406172230fce191fc5172630f85c89bbb37ac6ae4d739d1e377435f4d5f816a00fa2c5c58b0b6929465f7857514a133d65f783931f9529465f7839306d70bac1b5408f8622402c047865f0b2a2ccc05384c900b229445bdc3411d622f9a528c39107322fba053cbed0c463f343b088a113ca060465f408f8c462fb43b080a7014202ec0478d730c8313d415582170ffa1682047c08f0c82199e0698be68c83023c53b80a7017212f408b8487815a1654188860b16663c5409a8125144e017c320832719ea2f9a053c08f097a02b4311859516660c4422283270912029c04780ad097a0c443118445090e16542448b33064e3f345f6876113ca06040438bef13d600ac2db8b371abd029e11d8bed0ec213d415580a68477017c18e8be6814f29445f7408f8cce297c333808f13323c2c05384c917ce0c4478a8bef16f603545a881350576343c11d843296f72fb44cc8b7a814f2fb453180a69e172f9c311859516662fcc6b98c71825640fc24a86b28ccf188c1888595166602b478584c91a0202e47ff8bf30176114c050900b13ca2f9c1328d091d5e2f0c6388bef05c615d41c2870284cb099472b8b6f0ccd40fe264903e9fff3ffc81fc05f0b6e03445f34f0b8c4635cc7858d61814202ec6b04f0b811e2f164d280ad0c460c446d88bc49ae72fcc5f6876111421bd463586b3009a14626b0cbed042e1d8427a87fd055616825e2cbed014f1bd45bd408f815a00642ca8b330c460c4465b8bf119a2135c5ea8b1d17e22f543118311196e006426b8cd10b2a2ccc04782630e82029c5e24b1d899235cc7858c61077e243c5f9826300be0dcc5f380d50639029e58e8be6811f2fc404783bf014e161c253903f1ac22fb281fc9b1207b085c2d15037862e2252334c66907522fba7a7cbf3042a2002650c27b0cbe3d3a649c4670cf9157e2fa855e988b328410b872494172fac05a8725188a282a332c66519252a8e5518e351bb6310c7b1503585d60eb2817c0431121408623388a11c51407e6c3901b9692357280cce6d0f3335343cc8fef8bc63fba808ce3513ee1822806cd5d13ee3b6a805c595131d35a65f986171ad2085a804c0630f7919ae10e866aa0072fcc30b8d689ff311f47fc429385262fa23bccbed0e9219f43bc87c49fff12545a34ffb9ece29a2141c2b3050602a41374ff98c3208547d04f8589963e127fbc4951f2d3fce2668e389fdf399c6ae45c997fa342c2e44c518a1231442824feb97d639a42f18fe99ce23a9272bc2bb1cad3f9e6e088009fcb26945f985ef050918263048e351bb6310c7484fe39f9238846ed8f771c0e3a427f0caa51fbf36044f44fd99bc63f6256fcfc915bd37767ac8ddc9bcf3d646f3481f9eb2207a66bccd710313f7666b8f4299ab335440c4fdb99aa3d0a69ece891a791e667448798873b0e7472f4e61873a398206fc39d01bd3f0e1918e5e9ecf0c8c7304f078646037a45ec8bd0f413b6e45e87a2954b22f472e4aa3954a1e6a304caa30f350d6e76d826683b7076c304435586aa0d6a77fcd8f1dfd2b4e26e8f06953f2a7c5694def834a37ba79dc17b1ecd14062808bf28a9f2e0479d453b842214ea195c32b0a9d150e2fa8542878f06741e340a381b6028a29ec1ed0a793c460078f1083f736147e18aa51fb607ec442874909e93f6e55287e706463a4c7ed4fc39d262a943f383231f86103c7edc7f11f8a3f6a7ecc7f51fb13f6e6ec8fd59faa390a7eccf751bb13f5e54186e69fab39845344fd18ec238b27e4caa30fcd2b967498ae51fa2037c7e487f51cbe3f4e729887e9fa30c8c7e7caa50fcd3f360bf830e9f970bac3814fc99cd22fac06f8fc78bc61fda7e2c0df1cc21fd27e1cd9513962b7a7dec805100e3d6a7ddc6030bde14e21e3c17b0f05028e1e380a29f6b1334658435b88f60d6c6884ed98aee229c2b54ea98dee2ecc66688ec9a3708547534321967a346c1908290963b2fbc1778b1c9a83133c2cd82e6801b00540068dc11db1339e0b1828b093e3e0a5ecc0f50c65139e2738808955b3eb412e45bf8f6e339a273cbeb1f623ed45568bf117ce34ac30d86f70df2134c10a8fbb07aa16fc5f389a50dea2cf403c80d5102221bc43985411d52371443c8e0905e6139c5f78d411a2605842ba83211a36098c259850b17b20a443818b15059606446604fbb80f2248275dc8a71d752ab67d883bd17d6186c10a8aac9f6b1c9410a8bea9f632a347994d4197d203846a084b30ffd2f661eb849509662f627d6c18d0a053306145849f00a216da29ec1fd0a7a3302765cbf1077a3b2a7d5cbe71786127c04c8cba8d07185c3414db39ee62fc43db8db29bf337e45f34b5396a6383203ac06b00ea16da359cbf30bde08543594fa18be6398a7cfc9991c3d398e26f80790bbd1ebe7068e631b3e1eba167cd8710b21fbc167414597e212940a24f9983e207a46394f9797e63e462f78e509f1b0b8c1d640a7814e10f265bc1770a6214822fbc09d0bed216e68d8c89196d09fe42d827f17d53e2e7cd8a191f393cde1de8f369f130bac145466b97d618643354f8585760b9a781c1631e053e0e02081049eff0ea42d040f7825603da7bccbef008e15f424d83370e2518c60c586309eef386439f8f5c9eeb))) (q (q (ReplayFast.packedGroup 6 0x3362419ccdb1065417e5df8832a00f2efc8034fa99f2a3ea2412cf9310493eae7c98fa89f0b037c3fa4ec39bc61fd241cd04710711efe82387be9d63412441c483ba09220ea754d0490f7d091651b824514711c0626684670e0134360088faa83bf228468641db83be076a03dc07b17d52c865908bf09cef3ac45f742ad8c7a0ab26d6cdad17d935ae6b58bf29bdf18847c2428385062faa335c66b17d522f655288bc9bbb08646f74aa595462a9212ac2a302d2025c10a85ef04a92b7e56f8e34911316cc411448f8d5e377203dc0af00f6123a430c6f910c23aa23f4ce5511110ea63f483a889a313447614ddd966e23ca62dcbef05de39da505c1470fe115ee6ee8d86855b15ec1564147828e282a140c28108f51fbe3f487ef18b53e2e4c58cea9b5b1d846d64e0f8d223e2c707505d879e0ef482ccdcf17e11bf653d86fc8ae31d842b84e0f8faa3192199c3331c1d26162f789850a8d383e023858305c6383a822c90f14853fce0688ff31e252d4e7958f3d16a539fe2f78c40930b17bc694427f9cfe09fc73e422b804600846a74227844e08ac4c24da58032006c6a74d159e422c9262dcd151691215e5f78047094a0bbc42b8c5b1b4940be736832ca0231ebc7bd4feb9c4240422e9ce690ba62faa7f3cd811fd53f4e7068de69d831d547604b259e522c92332cb2f0cc9174e6c085d29f4336047364b259fba35ca57fcb2515fe2bca6b5c2151ad5388e29881770c3214826f0c153031640fa042c0851a1d36ce5f580191bc11afe35f89f997d201045f3427584ea2fba35fce23121e3e8435f89f9166e41124fcca6d0ace3f9c6aa46bf9f42243c59b90591c463e84749801917d200746d9885d166e243c10680691c0e1d9c2b3901d197a03545f380d31b0a085c1928d950c123d9c42c8e191d22360414c8e431e0e1fd4574813d19c2335c7e98f2b1fba1afc7d78fed17da412459b801b0032353c8108d8b18d61f041ac8bf11ee2394c4178cff020e35cc2f18e691f0e259c7c98b011e6a3c844138e0d205e38444fc505994da41162aa85851e613f9e06a83730ccd3e865f68fe71b66243c7d08be914da1d9c00c801d1b66217459b890f00e608340348e23023f411435587c108ce02d408f50459026150481b82c7034a410e5e18be69fcf36cc4878fa114da388c5f487670032007442e820d00d22fcc5f380b52042186c1ac82170efa060441783d904da35247f1c2390e113f4e7498e191c3a410a7d0cbe9036a16147bfcfe3166e3cc65798e3b8ec22fb2711cc4d18da36ce0e18e3a98db01a403985b6989b00d403685b6987b2fa413188a713b51cee7f38bf287533b6c6c38f2117de384439d8ac086d7197c6cb410f82c63cc2079cbed021e228423380f3189a2fac10a8bef005a00ac014803117ce15e430d80b5023238a482a812d09960ea41b5863a821f03cc61e8c4d17d63f9410a85ef17de15d4016802900620ecc6d980f3189a2fac10a85ef021e2fb42738c6c9b6731ac33e8be71d4e0aac39984a71907126c1bd4c6d8ace303a626c2170ace03cc2f78d53181d258e6418f8712c530f6014803117e2388c5f34bf797d639a42f18c4c97b717bc2b74baf94d224a47e94a038bc62fda1f8c73f1b020fc2087c10f17e2280c3ebc5670fc50fc639f8e9307e221fc3eb8e690ba739c4196c5e31a99043e2b381a70356280c079802d005600a401883b3021e0cb21f8ce532031043e4cc8be717de36cc2f78c41021e129c70f43558b7e320a196cbe71c463dc45f78f21166e0cb479a8db320920d547d78e931c0a0c945f48f771ece1cfc70c8f631b020a647218d751f0e037c3fa8ae919aa16cc2998ffd1fda2fb443f822910b6394c48a85ef203231044108f2914aa0dbc79e8e8f106238347c98dcf1ef6211458d8f8f198a38447d18bbf0f6a320c8028c3b07e10d562c88bea865b003c0088bef17ce2fb42ca8d35065a373c26485ef021e0c741aa85d286d72fbc2ba836a940703cc30b8a031f42085a58dcbe90e7e3a4c70290451de236d2501cd53054a00ac01680f317ce2fc41b389a50c2e2fb40148beb042e15044858ba116361586683812d0256127c32f83070ac10d9e6a982739aca2faa08ac6110c0a2ff2087cbe713fa2f6c24f40f3834e2fa45f68bf3054a150440980f317da242c63640f3854a2fcc5f68541076600c4014802b005a41646a987fd09ea2fac4858bef0aea26ec10b8be7163604b409580f3025a2fac58a8115021e2f6c3288c3d04e503ce5018a930f1602d4179811d06ce1c0c07982bb01e212b47bf4a038cbe365c5d783130ac1162e501858a93f30dbc4fc505997da2fcc016802900620a9410b854110d620245f58bf317ce0aac5f78575121602d4671873304f205dc311826c93f33fb42df87b719063ea47f889f8a0af1c747c38f8e9b5b2fb437a8dac96430274590505588ce226c137505389ae0ee42224cc181a23302828c59713793b865978ee0a09f133452f80b50d094136010801f00320aac4428c9917cd3f6e7948fdaa0131abc804504b83422fd2822cbe7139636146ca8e9317d21cfc7028db520872b5c820c87f1cd140fe21d8c6708813436233889b1a1a049a7d0c3bd1f41380e3a482289b670cdc70146dd8dba2b0236ccf2b0db116fe2df8db2a05f3df47088f208bcb18142f28e629fc7) (ReplayFast.packedGroup 6 0x210441d879707a542de0798036a16b00f40798ed299c32fb45058e19139636547498ce104ab216412a8b4886fb2fbc24d80d306fa0da2859ce931fd62ebc7218b2507e2361455e501f96361b62559cb6f0d6523c67908f3512aa36547b88bef04022acc09e88f092232fb452f8f131222242c6b1420992aa3e1c1044c839496320a78cc2171a0d38be5f68761197a2fa458289d305261be43cf8c6a9c032fb444d8467016a32248594dcd97da1fe470081e903e22e5a644cbed00be0344784494797da1d8430c887d150e2a145d98b9718d6085c6e1894698cb30ec6e646318c460c1c21d8631131d226648a8c651c5d1ca644c8c891132383c39487c10d4a24525a6c12b048d1fb63f6893693170bac1838f188da32d34393468389921c14341865f0302407a104c98b04121b42669cffd0a66334a664c04b199142ce3358262a11b1be437b908c981320fc67f48498dea298c3fd87f910923022851c93721164254831509d9ffa14cc84750879f1e3fb42d98fa906de428a7f3d08721390cb67348beb1fce0cb2858cfed1c322fa4702873f15ae3c8410750878412421a847cfaf111238dc8474dd58b0604b46ea849e9bb337648544e81825a3a02854cfaf19ae3b3c1b788311d620f4c75490891b2233144728d14a14f3ebc7ee8e8f11120dbc4188eb107a63aa48448d91198a38dc856509d9fda14cc7c38f711f5e34544aa85b3211e1b467c38f7117e223947d586d119d53a0602183991d013be62598726937b0cd477c42478cbe26f4123898ea10f3dc4592898b0b66423a4c5cf71164a25547b88bf111ca3eac4c58914955b15dc0b48aad1ad930b67e58e19157a30b283ac999147d415e6ca861f1c323b5c616cc2d13d21b2a80fc31d20ea2d423f6cf870b721fb27f3c61f1c322fa4702873f1d221b2a6f5ce3720ae3ea2113c81b19aa08ac1138deb1fcd1e5e754909d0f2d373666d90a6932f3cd46e690868af7407c4cb822b044e42a42bd50af926a42a46c348f191e229546fd8996850f390c14350ad9e424292100cf7121423e3c1005073921e299408342879a2a0a1c8394f85873a3e12855ce611f093fae7f58e608f333e843cc50a98456369414a42019ee20802369c937198a39241b786d2a11b1fe47ad50879e6a421c790895498273cd460990988ccb417c66d908c8b5729ec33285aaa14f210429989b49c3b39a45f58fd31c3a4262852c6d920210cae1ea832aa147331441a481fa106349c40f509d8a66404a669cd9120be4272107cf7121423e3c7d58cc5106a0806100820f19a520d666d90071d6220d41e950a19e6a2d4a84fc2690f85427641c908920cd08067b88bf1190e0804669cf3519a5426e57a8af3123217f241acea90a6642223dccb3309291b4e80988350f721b4a84ccf210f5d425e7908ede8f773f4c49a90931732423a369c6d30f760f4a84ad0130f2d424e2dc8888a1233e84836508f86de33148474bc79ca62f1c553508f9b22417c846d08b2112418a77cc3d51df12c0654f8ab31e562c02686c01f001e34327f5c61f1f923faa41dd01710751ee680b87b88f2f405c3cb508ba02a20ea844d0150f7121067f888409fbb3cac7ee46d3a03a1b4a758d01d1d6120e680e88388f7740743dd481f903e20922d9c5b31049421e40f8820a10b3a7c4115083903e208a552caa505313f866c082988f5f1ebc6f34edf8f5e3df2314c9650c512f1e7f08ede90c3303443047478e8e2f1a5bccb7917e540368068a0683b7078c0ed433386662fba7f0cadf1fc11c3e7218fd90e1d414e14181488e5b1cb482950818d563cea6eac2eb1ba922b682a88ac87533cd41d44e1d9c3a2b5a4dbcbf3136e2a2429c43a9875241ba6f8c90b1be116ae58285aaa0ff3cd4708458f8b1e0e4256fcadf1f95414600f801b02ea414245bc8b715ad0a1e1438d4c9133383c38588990f8941f67c385b911c9387611582271bd504f66ca8859027930b65528e708f931cd459e87c8973316e471b48bd945e3e22167ce531c0a399c76d8beb17d20b3c70e472182d217bc5fd8721075919960fe86648fdf3f3c7298fc31c0a2a8c4948e5b17d22e6475287ef185a22f283dcbeb0c46223a83ccffd1b2141de18886170a5140662ba836a96472c8c7604aa79ca638145518e5b17d222f45538d4d145e394c80c8d4d1f13217c3f746d19f1e369449a46c78da21b1c7b885b919b12e667298e6d20d91c867c481670e4231425bfcbed16fd1d1e5f78575065e0bac1c9874693233fdc5f946298c52259c44c899096f32de45cc507588ce402280fce53129a116480f8c4b84fe312c32e48b78456089c45b50739e6a390c6ba8d151d1e353413f8a54a0db3a947f78d3c96a72d4c7bd485b966e1d3442d413d827a2aca4dad015136940be59b8a83121e2c1429f4edfa0da3b7c81789e9117941c6582874d15e941be7908ac09dbf0cb48364cd3990e3b7c4a68cd30f6941b67338e7117d6353470a90189f973f3c7e5506b9cc229a24dad05f136911365f88099089a102a35ac2ed165916ae2d586b4a0d336544e588bca0cf1efc1e94d79940235e23dcd01d0f7121263798848885710ac31550658e9a38b2831cea907a541864878a5f107e30824c5cf8f131624d256fc60913ee2b7a803c53320bd336e7f890068e1f3c8466a46d18da23e943874cd99f46)) (q (ReplayFast.packedGroup 6 0x8ac5f68a0b1c3210646d68ab30782361476b8f710a663fb45f780471b2a3fac30f89cb1f5e3ff41cd876103f63c847498baf21660fc47218fdb19aa42141b788311d620f4c59b8911065a387a1c1ce07154a390c66a83831fb62c94842836f10623ac459b890f14be387c1e98f1306590e0e81a8ce0865b3aa425390891b2233144728c39021a1a0c1c4838311210a0e5f682831fa10a2674286308507089c55981970b2a271c3dc425b938e2fbc19783cb07920ab43ff886d0c8609d2113cbed1416386420c8dad1b2a3fac30f8faf1ffa2fbc0cb839b156607ec7908e9310fe2ebc1968e431fb633541138fed0a6608ac80f8fd304b6207c1b7883116de3ac41e98ea9211236446628deb126a317212dcbed1416386479084191b5a3a4c6ca887f065a407c11582270a663fb45f781fb1fd6187c5d78e4319aa3f6c7d78ffd032e0e6c5f88f7316de1eea122cbef0aea0cbc30c84a50792318c2d786e31b062eb443689eb0a5a0a0c5f0422797da089c115c08f032d089e3fc87fb199a38ba0cbcbed1bae3bc443f8bed141636147e582271396065c1158b371e6a1d845598bef03f63c8470c8e931cd241ac7218cd508323ebc83083c11b5a243c41f8e6f1fa23cfc7938f871b2a415c635837b048a2a3c7f683bd1a3e225c451825b159e20ec7b88955164a082470385b3198a337c45b8665041e3e3c56b8c870d221f72113cbed10822fb45058dad156636146ca81971fa2272c79a81fb1e423a4c144822705123dc45f8819717da3f442998dad156636147f68d951ffa2dbc38e8419082e10b471187f117da282c30f89cb032e3cd45f781fb1e4238647498e6920d630b47218d1f050e33544aa908f126a343c6a74227879e2dbc3f88faf1f0e14cc30f8fed1ffa3864734906b185a390c68f8cd51fcd065e5f6884117da375c559822b032e069c0d28494832f065c1158bef0a1d06fe30c8bc3043a2fb406a8bc31b8631aa0cbc3df17da2acc0cb8dcd17de21fc633822b016a0f541eb88a70afa2cdc3b08df309662f0c24a90b515a21abc1f485cd0769065e1f38f7117da282c559819720ba365430f8f351e422fbc0fd8e191fd60f3c5d7887f1b0a272c55e82271f0e3a4c7349057050e16cc721873f0ba608247d78cc51516319c115890f07aa0f5c4538b371ffa251c6f9853310623fb42598bc3092a3644568905316de0c5464386a31f1d065e1f38bf117da2acc4d0819710920f3c6eb419787be10644878bed166e0f9c5f88cff0df21bdc77d8ab31342387c253891117de08ac2be804707d216ec2b2863d0c8618bc74b83690e66127c15081bf1e0a065c1d8848f0b6d0fa62c88b6e87cf2acc5f683bd1bad08ae6d6822b07bf2fcc5b7422b97da2fa4442876115660f54633822b01aa085c5e18dc30cf908ae1ef8b6f07ce3fb45f68a0b1c322acc58d8f351e423a4c702832517d21cfc7ae8e611b2a3a447f08e431aea0fc44aa87af17de07ec66a881f08323ebc1b7822b077a3e1c107857510fe2fac05a8c67166e1d847a782150aca159c29d8495216a2b4435783b5994222b218acffd0a66428a115c41907be2dbc1f38fed17da282c70c8ab316363cd47908e931c0a0c945f4873f1eba39846ca8e911fc2390c6ba83f112aa1ebc0fd8cd50ec21c7467f83bd1ee242941f48ab307be2fb418a842d18ce0f5c61c8c81083233fc4d4891107ce21fc5f5890f04563b843fc88c90d5e2184714831d024a0bcc15d812d17de15d432f8dab0b120ed4294870302fa12ca115cab307be2fb45058e1916363cd47908e931c0a0c945f4873f1eba39846ca8e911fc2390c6ba83f112aa1ebc1de8f71214a37ac38e9075121e106461d84a7135224445b783e71fda07ec66a881f1f5e0dbc43f8ffd0a663644418908b07a63aa484a8937190e1edc11543e9907e427218acbed121e10641ef8c3b094e1c745f48ab3135224445b783e71fda282c70c8b1b1e6a3c847498e05064a1cfc7ae8e611b2a3a447f08e431aea0fc44aa87af17de07ec66a881f1f5e0dbc43f88e5198a0c545f6890f08320f7c61d84a719fe2dbc1f38fed141638645598b1b1e6a3c847498e05064a2fa439f8f5d1cc236547488fe11c8635d41f889550f5e2fbc0fd8cd5103e3ebc1b78d8510fe2fac4e5876107da0fa41f78ba909b62acc1e483cb17de15d462d8b8d04c5136e79f858509b6360c68885470a5e343423e43159ee2083c8528797045738447a48c5504562fbc2bc8beb042a17bc2ba86190b2234a42b28643093e0d5c18a4419879e2aca1f3cbe910fe2fac4878b3715660f5c1ea894687bf2fb46eb8bf105130ef45594275938e2fbc2be8047065e0f2c25283c9171e11f413a88a707ce0f7c1ca83970512055c20c46e397de15d462d86e3017e11f283accc5079e3eba829cf9b1bf6104c65b48b7926a22dc80846a39e423cd45f68a0b139639a46c290571d26347c4aa8beb0c322fbc49a8f491e960a8c78c8d030d4522ee7a888ba9c3b41f41044c3b94be41d2559cbed156621065f587f089b738647f58e05154a390c7908fdb17d23cd44aa8e1d1cd22fcc5f790b105de2e3218ac31509b6414c285477b97da1d84635846716621fe410b87fb04d2426c6668f5b0f861dec17d483b98d6119c5cb82170d5637fc3bd80b50c36427a3cbcf8f190e336c80387b51876) (ReplayFast.packedGroup 6 0x13046264179842205e20b8c12d02e10e0e3db8a9483cf2fa439f8e191c0a079c74a86f51b2a36144e58a9e83cf2fa439f8e05064a3ddc70c8f630f310656096819483cb035424d843302af3bf462083b080d701ac5f641298c760a8c7818c988187079c0f28e7880d712ec5f984f317ce12ec42a806b0252030c07bcbf10376227c13140c397ce215409488a70546034c5f9842f0186085c408881307062fbc2be849b008e03dc0ab8bf303da13ba0abc541054a098c5e981570e4d0e0e5f382f31acd030e5f383f1085e0a8c42a8129114e06ec74d82630076034c4e08ad11ace1abc3118bf3134a034c1798383060e085c40487fd07de030c14583fd1a1e117c600438385e6188c5f989a5016a130406983f708de0ee407b8c0107062fcc4f1881110262cdc6fa43838c3a0e341458a23143a0b340bb8e330a420e0c6d343f785e602d46ab8edd07ee284460043ef842e2024683412997ce0cca035c4c117ce034c25d8bf3085e180c26d80b50ab22e141f7885502522f9c25d8bf309b6143c2ac8b8502d20fbc151860300d6123e31d8249012e3b42094c48f066605a4151867b0ade18cc75d812d04b204a2035cbe7085e01ac73b455997ce153e5f98bf11afd143e30180d3170636f45c08bf1054612641dc8cf71b960fa467344db9b4212ee1398418891f069c06c89c0885f045c216cbeb083334c440443f19a622f9c20c880917d6085c1f88332883332945f343f197ce065c15183ef02d215dc764904b0122364a1f7cbe71ef10fb6729857a87d333ec0c5854e87cf062c59043dd992e035402643db97de126c1318a15007a1c4a0ebc1d303ae148a1e5c5851ab22fba1e4c9b117e50ed635a8bf0876315d42a34389950a21f21c2c2390dc90e0e3a4829113261a9445d835886ff243c59b8c47150e21f21becfa105010de6074816718a10d4e5f586191a0d0cb65f98812864324a438742ad8c062e143454289950614bc6ac8b3713161614601428386260c444df42819ca63a9445e906c84eb394c7e48fc30c3e24a470c8be91c0a1cfc748909084b7222c03242458e921d8c2ac422b97d215f402381c2844f025c095877083f717fc1778c411b91071e681901881972fa41518bef008e15f41a980cb1df2071a0efceb9137a098a006c5ef001903a60748bd8832f282c5f6416f9b22428a0afcbe90546011c3af415b8b2637ba093cfd31c2e1eba070cbed1bae3bc45f681fb0ec2049c0ad812717da282c55980e11b5a02d463383d507ae2fbc0b7804703f6065c2338c891d5e180413186af16ca03042c1815f024e2fb40fd908c82bf1dec429415b907e31aa093c0e1032e2fb45598dad09920f541eb8bef02de011c0fd8b310ec20cbc4e388a71d361804528878302b6060424f815f17da2acc07083cf1b5a2fbc0cb832f02de011c52883d507ae229c4e38e9b0c02056c24f80b509920ef45f889a918ce119c82a8eaf024e089c02c80d514720a2c42380bb06f240fa0afcc6b201203542db40e183f62fb43b08ab304560a041158bed15660f045f7816f03f6065c3b0832f138e09145f880e11566065c0b78bed1b5a09145f887fd03be119c5f78197065e36b455983c11c3e211c1c2837f1c510386635825b04ea21845d982f3058e03841eb84951db216ec0af4281885e0a0463586f70df23d6c13a428197de05bc2c18ab307aa0f5c0cb8bed1912098c4368b6501820d4a13acbed0ff1096e3fc87e883bf271c1ed886d03bd09164e383c9055a21b413a859b04b508ae5f68a0b1b5a05bc0fd81970ec22acc42b8bf1044e08ac0b7819717de36b443f8ab3008e0cbc5288217048a119c7578431085e0164328424597da05bc0fd8dcd0ec21fe4635886105e638fa115d08d18d63b34218842f08ce38a4357877a844f246448b8b9683bf2fbc1978583008e31a41ee83db0c7e12ec7738b13116a166c59c837c82df07ec0cb8bed0ec22acc1eb83d504562acc11383bd17da2fbc5058be9032e2fc44d48dad03f6373443f876107aa085c05a84c916de319c1eb87f9065e42dc2ba826319ea077c0cb8bed1b5a13242338b651c5205bc02c869283bf31ac06a8e55021a077c6928d8c845742347008c6a844f2fb40fd8227032e1d84559908d18d60f5c1ea8e00844f2fa411384190c362fb40fd8bef1b9a065c4428ab3216e085c2ba832f10fe1fe41158bed03f6085c55989a910fe1fe45988761015204ac3fd8ccd048a03547898c6b0e02119c3578d771e761252122cbed141607ec3fc81970ff633340ef422b8ff63334115886105e61c0c23d8d131daa16ec2f085e7174a0a0415d8d4084572acc4d48bed032e1d8451c84a70e8e12540b78d9883bf2fb43fc8761059602a40ef8c6b064230347058bb2844f2fbc2ba819717d221fc0fd8ab317e2316c6e6824483f72fb46eb8bed10822fb46d68ab3032e1d8430c8e65045607ec7b280b5037e13241448197050639940fd8bed141610646d687611eca06fc264810d1bf63e1c5b7822b1c32089c42b8d851dae3dc42998fed1b2a187c8558feb1ffa3a4c5d783f11c863762144c289093e16dc02f838f0f7107ee5b7822b08322fb45058ab30782089c0cb828310ae2fc46c28f710a663fb45f780471c3236b46ca8feb13963ebc7fe839b0ec207ec7908e930e3a0e0c11381970506215c5f8871d16de))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24a445c8e431a9a33547ed82b312ea15d45f3832f19ea21bc4ba8173166201e427686f517ce03543aa8195042d0ace79a8b2f121e322c822895516462be47f68b0911aa225c10b8b4f056601e462242b3940e1cac2a68d871132060455b8ac31826265c136900f11ca0dbc13c8cc514aa0ff46c88e11136a425c3f6419597d602d426481950c7615d432888ad174a0acc15d86af03020c742db87c5011a349409887d30bf617d42c5855e87ef01e45468b7903ca1d54597890f1d822be45848416841301e45468b7903ca1d545be832d102233345918417151a01e41968811199a085c2768beb1bae2f9c7dd8ea712ea15d43aa80d50dea21bc5d98e09016a08240b9832f19ea13240ca849f05162cc4201812484133c8403c8be715ca3a4c5468dd71ca61bd46ca8fc91f86272c6c28adf1252390c66a84ed17d6178c73488b91a9a25d40128faf10222ecc43783f71f0e085c7dd8ea70cee3fb429c87551e6a1e2c4e789c31ee23e7468a8ecf04120dbc662814707f9105e6fb841687fb3dc479a8adf1172353470d8a0714aa361c1008e1107f90fde5468079065a20446668b2309da2fac5f3853916fa25d45bc81e507ee009443089c51f3d0fde3aa83f7082f220c44b867c88071abc165873687fb1ed463243f7898e13421f8cbf11ee2207c6f58ce90da50fa64878be71aaa05c20dbc0571c9d04a630c82150bde02340108bed0bde2fac10a861904a606dc09443e7825604b42a343b180860e64448870314963d7a1c2c2f309fe3a0a03cc07917d90d6e449835397ce1d9c3a68f2480f301e4174cb7f16ce2252156c3e7081101e603c8bec846b17bc788823480f301e4279423597d206940e041e591461352094c215025202340708be883832f9c5f482a31559062604285ef17ce2fbc2bc90b7038205e424a41359c0a38646c28aec81c32fb48268c7e810b03845f34079842a186403c8921079e2fb45f78be7010a01e410a8f3717e226944878b1f1a5602d471d8b37026a2f9c070857900f2056c0dd8be9205e17bc2ba81610a7605e428485690a56070209ac4b3031240bc4048be906a60a8c2be8047026a3fcc24f8d2b1a0627f458a8cc11c7106265f38d2b096601e410a80b50c3217bc2ba89bd1d322f0c07990b502b32b443578ca1115a202209ace97060e1bfc58a903e810b243c52f89b1147e0dcc25380d502b20214159837309ce035452f89b1147e129c3078d1717ce038410a8619109e2fbc0c4857902e2204477f8f4d06b60bcc46585ef17e2027431c840317d21d240f282ab174e354c78c813504fa2f742308f6e83cb02742bc82150c323a342fb86e50c760d3c5ee415997de186410a807912422f9c0b881b1082e343a042cbe706e607940428bef0af2139c06a82150c32062411a82ad02b212c4404415997ce03845f7857906e6297c4d88a3f094e079404280d51a2e183c2738189046a27f401e81710c3208544278e6307aa098c16281591dfe3d3417988cb1d950ab64048ba504660e1211ac5890b262f9c30c81310bd60d3c29b8d0b09c6107c29041e586e62f9c06a8a5f136228fc25382150c322fbc0b881b11b66354a042c37309ce035452f89b1147e129c5f382150c322fbc0b88189010a2f7414583ee83130dcc06a8a5f136228fc2538d1717ce028c0be817717de2fc42f9809d1ff200f465d818902560ba41b641c197de1a3c33441b18aea26120abcd0302ad068e10b802517d62fb4404811797e619244004025804a030e37a8bec814737c42a040259aca00945af80d50762030a012c0c317da2fcc4048217004a188c6834025822e06c40358be901aa28d4519821717da1be44358873004a03845f9854101462fc453b863b080228ac145849f0596343c11389fd14220a7c02581a317e2236c460898d16aa172a0d1c9930cfe1dd40e0858507420ab47a382f31b2e2fbc295833703461c0a051cbed01c218ec37c8bf30a820b1c10b8f550bfe028c145817904c634345f741b1822e2fb437c8bf30a82009451a81b10a7a0bcc010901917dd06c60d8860303c906c6010802517da10045f986f90a8208d45198a35146203540d88a770cbe239c1838f15131e22a435783e90bea2ce426085b687d328cc11a8bed0df200940d881e5860e045c1f48c1b03ca2fba1f4c02517da1be45f9854111ce008432f8a7701c2100410b8a351462035478a898f11521abc1c6860d08ae150a1c6cec5167212dc2db41b197e6134c455411797da045c012413597d20a2c24f82cb199227f208bc2350df22fcc4278541102220240708217146628d451580b5022e12641dc809d07e204d45f9884f1702232c6bc89b6826b04d43018cfb07d2372c211808c826b0ee424c84c117e626dc3128a010ee60fbc179844d0e59045e5f98bf117622e044f389b6804b045c2608bed01aa009403a8e76804b038401280c389362fba012c0d509821be46b28bf30a82100442a83f7022e02d45198a2b004a008453b86230cbe0c1c30e80c3071a2ec422b8451031626546cb402597e6150416382170c76009430185f507fa025c687813708be333c09a8bb10b960aec4ca82f303610ff6145862307dd009631d8ea702f20a2c24f8263063a00944fe43f7842e12642eb8bed0ffa3d5404e85ff07e2135c39e8d0f12550fc606a849917da1bd45af83b193fa) (ReplayFast.packedGroup 6 0x1d847298f2115ca243c2178f871f5e2cd40838d951b0a13344e58fc915be3f0c494821709da368c3928d0717d639a470c8a070bc630b469e8afb19aa3f6c04680b5010a2f9c5f780470b06094c0a881d107d22254144828a811b2fa4702873f0ba614447f686d90f5e207c1b780ff0aea023c79a8e1d198a36444da893704021bac04e85ff10ee196c0b080e1040602345e18b8881ff2f9c217844d112a0fa414480fe83a30a8c5f780470e1202442c181bb02e62f0c25986d0835b080449b4135921e0aec5f781d10d6e2f9c5f780850ec20e242768beb06662fa410b863b026a2f9c5f78085071213b45f58217079206b42768217076d06b61458ea70c063c6c82881ac826b04d45e788a10b4215bc6db8097186e1f4c6e941d1921e0aec5f38bef07961d841c484ed17d60ccc5f4832d042e297c1e48a41094e008417581d10cbe40640ff82b107b60584539817d0dce29c45a084fc856321545f341ff8602263c0d98b4115e5074601283b4826b243c15d8be717de3c84572808509da2fac2f18e53066638141928fc314d239a45f48f7711723a9466a873f1c320f2c1c4863b0ec23fb410b83c91b2a034c4e581351fb607442338ef71d2619f458d8d8506a22c0456082ab0f5e425c2d0856f1a06420c71b809f013a180c1458cdf17e23dc478d82cd096a0e0c3b68cd305e6071a0e8c4ed17de0e2410b8652835b243c15d8be717de0e2432f84ed17d605fc1968085042e297c1e48a41094e06b41998be909de13b419c8bea835b0a2c31d8ea702ce1d5c30185f50bf607fc0d6885517d506b60d68b7503a2194a0d6cbef01ae098c50a82a5007a292477789fd035a0ac431343db97de0f6c13188b3054a3bba199c3cb09da0cb40428217121e297c1e48a41094e0aec5f3806b17de0e241998beb04a61d8432f8047113a160c0b482a31bf21ce40978b37112a15ec32882a50d563144650828b1ba6098c79d85fb0b922e921e5c90f0576174c5f4806b1fa10ede5f5817f20f50e265f383cb076e243c21782bb003a006c00c80d3071219b46dd43b797ce0f9c24d83cb076d0f9e5f3814487972f9c1f083ca828b297c4878cff184205121f0c75505462fa21e5cbe707c2297c48782c307962faa1f0c90f14be0f2452084a70576007400d8043093e37e21e5c4b11842150a1c4c3b719fd096648783890c3602145f38215054617bc39084e707ee308453384cd016a186c04285ef17ce08540b48633001a094c7c68ea7003a33041318259114e030478087891b3109664fd841f00d209647b64389810a08542f78be7121e2fa40b482a30e42186c273905d07ee308426686be86ff229c0654335810a08545f38cff1f3e03542538bef066a025c05c80bb197617bc0bc84d0866b33fc06a890f1f3e129c19a437994be243c51f84a7146e03545f38d0f0b5e2fc419acbef02be0cd41b4c90d06fd0cd60d889850b0a15c213ac6f50cf908ae0968b4c844f19942f38838825304a45f5407980f235a2102c12b1ba9080e1f38be683f707ec5f341b3960a0f2a0b8c9170711058e1bc8be682bf05c45f34111a16e2f9a087c6191985042e19a8cf281df2fbc5f4815f1acd031606284a7054609d45f780470afa27f443481b317de03bc5f882c706fd03be3a48163025e04c42be80470af20a8c453810f039e377407680ef040a080c2598263022a27043578111021609ac52287c91ea214920d9c49f1d2e0cd425988a71bba05ec5e981810dde1f4c3a48358818b129c5f482a3044e2fbc2bc80470afa05c44fe8869026204bc06588a7066a0da44578e97029a053c14581630456031407781b3022a0ff42ad852884eb0a8c04e8cf117dd097e2f783cf09aa085a0dbd05d0eaa1a3c1e7861917ce272c6ca887f042a2fbc7908ae5166e1cfc3aa89a91c7a3cfc6c28fed0b0a06dc12f894d015209ec68782531d263bcc1f08e05154e09d470c8f7119ae2c946da90a50bd5097e2f78d1b121e08544c2801d02e22c5466084d11abe097c0bc41b797ce21fc3aa8b371c7a157c79f8585121e2fbc44d89a901aa3c4c0268065105e13344c281b709f11a3e799890f107e3c045478f9900ca31cc60386838f0a3c5a1bece5306f919de70c8abd178d19961e987bf00f23aa208bc079022d00960128bf287d30fa45f946519fae2fca051c0a317e518e61f78bf285130a245f9416f80f205ba318c0790f2d0c5603c83148c3f01e4853460f80f2421a306c0791bb117de03c90a88bd701e484e45e780f23ac2107c079041d178603c88348baf01e44c845d3a05e2fca2d7c0791ad5162e03c90028af740dc5f9455f80f23d3a2a6c0790e75151e03c8f968a8701e4359453d80f2137a280c0790a0114e66f48bf289ff1c8c5f944ef92ea2fca273c07909510e0603c838089ab01e472844d180f2332a258c079135d115e03c8d8a88a301e46c6444d9aaa2fca217cce317e5107e03c8d32882f01e4400440397622fca1fec07907850fde03c85d8865f2a5c5f942bb86e62fca159c9a517e5082654c8bf283cb20445f941959f9e3fec5348fcb1f86065c72940ff9a0e127c5f580b50c760a2c07f8c1482e7229c4fd4025934a2fbc03c84ed17d62a346eb85e31ca62de40f289751cd21d547498be71e422b94104862517563e1c1fb86f5004a36546c28faf139602d47e48adf1f86)) (q (ReplayFast.packedGroup 6 0x2f9c04282a9053e306c30b80ff0bde085c0118393072e0e541cc81510ca62fac0ec8d1b1d8a052423d845b03b5008e5f38bed0ec20aa414f82ab01fe0c442a3802300ca035437a84c903ae2f9c1518bed17d206dc0c841d782a22d7c02c815f1d02048425181d90292192c32682c1057e20fc0eb40238a8e0f5c2c58f7117ce2fb43b082a3055603fc1cd861717d6008c48d84dd03f605f46cc402397d6162c7b88be717da1d8415180ff0736243c0fd8a39094e2244021802282a32f9c74980851ca636147e78fc3054638145518fd91252390c5f687610556019437a89cb1b2a35ec5e38cd70df203542c58f7117d23b0c07f839b0a6605447de8fed1cfe3ff46fd860d0c3e3e1c199817083f73a4c0428e531b0a3f3c7e18e0515463f644948e4303f6335c5f385ef17d6346c2f18e6917da2fa406a86f50dee1be46ca808913a6272c2648e1902e23fb4086873f16023f746fd8fd3126a17ac6068f2281ff2fb47e8821717de39fc0c88dcf17ce1d8429980ff19fe302406a8333010a06446e78cff01aa2fbc7cf84a702be30247fe8d8513323fb45f389cb1b2a3c845728f351ca63ebc70c8f3f1dae16144c282cb145e0a1c3f7825b17d2381480f8e9302e233546ba82012132399c1d4858b04b103fe7f680851ca606446e78d951f923f0c5f389cb17de3c845728f351f5e3e1c2c58f711b0a2b7c49483350b162f9c5f78e7f1fda14cc43380ff17ce0f1c102830081ff3a4c0428e530322373c6ca8fc91f862f9c4e58d8515be24a472183211ee23e1c7908bef1e6a3ebc7028aa71af6255468a8e1d0b66331466f85e120be083c1f682271cce422407f9078866b0cd42a3858b17de39fc7f68e9317ce06446e78d851c323b5c0428e531b2a3f247e189cb15be24a47b88f871e422fbc79a8faf0642390c33b89551a2a16cc70e836f198a083c2f088f11c0e06dc73383ec866b2fac73485e31172281c752819519aa345470e85b319be083c7498d868667185c2a3862d086210a472c43018a8e0f541e081911b9e2f9c69586170ec2243c2eb8bc3075600f415e82b513fa129c25184ad1dd204dc0a4883f08550a1e15180190042025c219812b050e04a448b891917d630ba156c4a70e110a1e65c84a717c5096676f83f0828b2f9c4338bee826f176c51c8a3f01aa3ed207fc0ff191604dc37a814517dd04de5f780a981fe2f9c2bc814501aa0964219829f010a17bc13d81791a1e02a404b82150c36139c20b813708b6104426884130c86052418e8a451ede14a43a481810c6d096607f814501aa02142ba85ef042a2f9c30d841701e6190c00781790362114413b827d02be14ac5e040f38bde085469584d1096603cc56881b0828b3f945f38ee9026b02142f78579042a139c20b804d07aa190c0d8815f178605e429d85630cd103fe04282150bc62f9c09a8faf1ca63cd42d5854b121e373c3aa8bef1e423fb4606810706ba365412c8ae51fca41cc0118a5b1f0e3f2470288591b4a115c7e18d7b0c12206c7498f711f423f8412d828712aa16cc49a836f1f1e183c1078c8717ee1a4407f41359f5e02147298f35134e1bdc5f38d8517de3c8457289cb1f9e3f0c6e78d9515be24a401281450dfa243c67f87551fda041c7c382ad0bc60854011825908ae36947028f7110363a4c834828704b616cc1b7820f02e2015c09a4145804a373c37b89a717ce3ba44878c8b020e133415680850bde2fbc10a8023028a157c68d80191982159c29d84d0855b3e645f540c580d62f9c67f8f9f01aa0312101cdeb040640420b8ce191635013e027895b02e1096e5f68d851c0a2a8c5f38e93010a394c6a681fb20d22e8412d4289966e05c2141cbe7054600440d380d1193e2e1a12dcbed10963232101c5af1ee1080619a837883ff3dcc5f8909283f72fac7348a0283232f9c5f88bef1ab5054658286f90dee315c48b8c2e822f0cbc1048116826b13345338e4e822f2ecc04640238252008c046819117de0544046821503f6063c08b813483f7054401081b1011906465f885f3032204d430d80b51d960ef477a419197e202742f983c509320ab20c7c08d121e085405a818f022e041a0c7c08d0c360084266904f07820f5c1ea8c83031e322c1bf8be8831f3784183903f031e064c1b68cef007a38e20a2c575011a0bac6cb81870bde2e340108675066e12cc0a28bf882a32cdc3b0890f011a08547e885710b0a17bc7f28bef05d6320c0a88b8d03220d9401e84d083a31d8473d41959d2635320a8caf3197a391209ac08d121e297c67f8db918422fc425385f3013a0ab2094c08d010a1d840948085058608545ed40ff8eaa2bfc12d40ef97d20a8c0ae8bbc811b243c5f38bef085e1d84787808d004a37f429c8be9008e0a8c0b489d7177a15a46798709012230f2046c4ed17de243c5f3842f011a034c0af876117d6051c31180ef14ce2f3c4508cbf0506340c0c0865f0a4103be09a8beb0c462fbc4878be7085e0234069815f0ec203fc790808517d6178c6c281951cd2394c0a38fcb11723a945f389cb1b2a281c57d8fdb17de2b9466a8e1910aa14cc7fe8f0f1f0e03bc035808f0e7e174c7028e9316363cd46098fed03f61b745808e1d103e3dc484b87b519be3e3c1c18d91136a24dc3638f8b19b103fe07f8216811b14cc7fe8085026a2f9c5f78f0f0566) (ReplayFast.packedGroup 6 0x8640a280230ace2cdc5ba90811df5013612f8145001e005c2a68be701de0b142bc8f0f00462fac7f2804d1dd211d45d98dc5009d01e61448022809b190c04285ef0432058431986690ac633e2011c21700aa02145f3802317d200340268235187a38fc0a78546804701545f7804d010a17bc5f385790aea039c321812901aa10cc01180f302ae05840bc84a304ee3c12011cfed04be3ebc03c8bf11d2602147298bed01523f2c70c839d01d60c847b889291c8604446ca8be71396361433b8d1501ca0dbc76b8f3517d6399c7018f2102be019c662885b122a008c48780e70aca159c5f58bed02521be406a8be71a5602a45f7807917e217bc0e88c0d0d5e38944028c2f045e0b1c474877304c60662011cffd0a66008c418896302dd04a6790825f1f5e3a4c0428e53015238641ce8bed1f9624a472180791ee203ac0888d9517ce272c0948beb1b0a19dc68a8bf11136201c4028c351f0e380c5f785ef042e058c32e88e5198a3fb4190899706de295476b8e671e6a057c7c78c8719b62cdc3189007062a384439a8779059d04a65f7807917e217bc5f38285190604d207fc25f01fd03ae5f7832b01ce2fb405487490aea013404285ef17ce159c0758dc102c603b4088c25f17da03fe03c905881db34ac5698f1116ea2e340c082eb051601647408b370fa61f1407f84671d5e2faa075c11117dd039e20b821681532fbc03dcbe71a5621440ef402384be2fbc011807917e201342f78f9f19fe292c06a8156809b013410b40679bd62e645f8404d97de2f9c03380e701d62fb40a2841700f602145f38bed028a019c06a84170bde13540268575130a185c0a0829f05520ebc0a480d108a101ee2b2889080cf2fb40a2857500ce0b8c6cb85ef00f614f428b8f5680f70f54033cbe717da05140a080670a5a17bc1548575053e078c78282310c0a138c6cb82f30bca0e041f0855d00f60b0c37c86f70252104c293407b9fda097c7d78be71d26021472982a31c0a0c947e18bed028a050415485ef0aea0a7c03381e31e0a08c42968d971ab2360c5f883810aba06546ca86091252390c7ec8163028617946c28aa719ae127c790860517923e747b8813d06de2c941ab8f490aca0f84179829b03c214cc5f48beb1cd22e9403d8edb02fe38ac6c38e1915822c04852820319d2331441980ed031202a20a0c6430c221402033c08517ce17bc0b18c1b00ce128c0d982eb0282075c65d81610bad075e5f380850bde058c175814109463144319835713fa010c58784b905a506ce5f38bed00ce128c0a2857518360aa45c68d97027e32ec2eb406797ce0a7c154806717da05142f7857505462fa47b781491e0a2ff43aa841704be2f9c5f681450aea02146cb8d590462360c5f88f711d26394c1518e05064a3f0c0ca8d950c1224a47218fd90bde058c24f8e7d02860bcc2998fed1f5e36141ab8aa70a923c8466b8b2501ca0dbc03d8beb1cce0b0c76d86f90dee361c8528deb198a417c07685fd185e268c3c541298a7a0f042fe878b185d03b612f8faf1ffa05bc6748f0d20fd01ee5f38bed0462150c30c8fe500f61be437b812917ce2fb40a2816b05462fa4155818102fe1f4c3a28ae101d904a65d285290a4a30bc18985fd17c901ee30c8bed028a159c2b282ab058604a4649807b15a209c20cacbe717da0a8c5f482ab11422fb43aa827482bf394c8068bc712aa42bc5a94151848a1d24653414580aa045c799413d964a222208dc0e91d4503fe3b0889b0f8903b630387c50f86119c71340e58b66349c444405584be2fbc011c217010a03fc5f380551d26394c6c28fcf1f86381c5518fd91252390c0768859028a38647b1879919ae2fa40b480230b06011402181c317da3c943b3801b0b163dc41cd8191121e373c7e8835b166e04f47f684c91fba1afc7478beb113627541ac865d157617ac85640558e9a03fc0c880550bae03947a28bed121e152c41f8837151e041c0a3896700ca1a0c63940e581ca246c02a85d702c203b430b80ff0bde348c1a68b3703222f9c0af8e8101aa1f4c0838bed12ce370c3e040e5810a008c02a85d7176a027c0b080ff01da0e645f380430a8e0f042c585ef0322243c57f8f3f1a461614584889105e60ec42538d4901e22c546a18a3f1366043412b862917d5015607280ed01fe151c2c58f711b0a0c442998055001e03b45f68b5f060101560428e531f9e3f0c7e589291c3201541988be7003600740a1839907820644487904515fe419479f8b371fda2c247908a4915ca129c6a48b15187628fc4d9810d07223e1c5328d951dae2fac73385150e521c546168281032a17da072c02306a603942c28f3e81cb02140a880230c2e2cdc07f80ed07322f9c02185470782162c19583110bde06440d98c5108a2058419880551492075c25384a3095a03c4072809f046e01f41d88bc902360f0448785da82372984264811b0b1d075e07f80ed0662008c1cc8be70a8e0f045248d49025a1b920d9c35317ce41c479c8a9d0e062244253838482a32f9c01185ef17d23c940b487671c5a3142076c0850bde008c20b854702a2185c07f831117ce197c0d98e7f02ce094406380ed0a4241dc53d8b4106a641c40848f1d0d9e070a0d9c5ef0046105c2a381510516197c1758e3117d206cc0dbc3531e7d054604283dc8047085c20b85470782))) (q (q (ReplayFast.packedGroup 6 0x11e402480b680db1dc403680fa85132fa4145885d00820a2217bcbf111a60bda1aacb0b161a244c5f4435180760a221a6c4c1123d0cfe24f812486732a5c19b404f8b96013c32c4337918a1dca19ac345067e098a199cee305ea3b92198c2e504c50c867df82371f810c5677188d31dc9001e4678945000e172a180c29102e2233c179cc7712850626468818881b30c34315406180c20362177c079052223844b942db990a19fa169cb0b0e9a2cc457942d1961624fa167c6a5166e25ba156c93f1946250214dc69705f50a265f4875118660732143cbf105da1124206428390261d3c0bd854085032fcc30d83c282f71a6417d415d82ba05ec270427597e21b245ca8bf111a2089a138c29100f2238c4b9425f918e1dca12dc06f00e6040212ccacb159a0a4212bc8c70f15036601d80d9033e1d62122c2e50ec908de2558a5317e108c61a4834b04c508ae5f38049149e291c07d8dba844f2fc45238658841f2f9c0818c1d01f9026604c877082e705cc3f2420384061f920b9d02902e5080e813817283ff40940ff4201a04607fa0b9c5c7207605cc81941ff8db640e40b99030828b28840a241438a62050a02ac05517d107ee21f8c590881066e050807f0879020604080b908790596166853102ea07cc0b2819a83cf17745f941e385a222c20f0c2d51695077e4ec8bf0839307245f441db8f262fa20ebc2db17990126024869f17d103763118fcc81b7037406d8262823b28dc6568a3c80bb0adc02e811c83a30a9447f86ab0d29071e50b8a1f17fd06ce59881ad95ea32bc57741a391a227720ccc91b068628e20cacf4912fe3d2a0b8c07902e20a420c8ca0d14122ffa035c06b17e5063e34c893c831323f4581894482e740ac586902c82e3233c4a2404b8f8208fc025829082df15dc281415f97e2234452389a5170219620abc0c701ea148a0a8c4b5087618d20a2ca1d1432288c14887db17fd050e0b280ca8283201c402813d9202099a09ac9bb120228e2094ca671481049e4778b3d0189045e59b8af882232b245638bfe82171f343e88bfe81ff2fa43ce87a70f2103ce58588fd0eaa2bca077c91d124e25b2075c8fb09f5039e4bc897b17fd03865f4878f191e1e32065c50718a61422062c96b195625a2054cb0b0e9a2cdc047c8fd15e502360bf851c810b25b4654897080f325f44bb829080d718642ea40558f961c5c3ca400b97a2002a003c8f7000d000e3838002809f1ba4003404b8d72001a002c0070d0e0012004c661001100ce32a8008805f1364004400180660002012c02f0001008e5f6812900462f9c04281910152085c09a8ea70c4a045c7dd402397ce2fbc012804f0096008c0238191015205140738beb037612cc1418263058e042c64186f901d5013e5f38bef0096008c0c880a9028a050417580e700aa2fac0dd84b31d2e346464189ff0df2232c075402597ce008c0238145004a0644054806b02d20a8c2bb82ad0e120dec6a484ad16c210cc372828b009e039c2fa8beb069e08aa025cbe70046011c0c880a9028a01ac15182af01220ab4384837b0df201e470980e700aa03bc5f5804b01d604f408780af009a242c0798b150c3901e65f3809102d20a8c2bb86e7009601365f380cf1d65012e5f38091054603fa012cbe7032202a40a280230546045c02582c710f21e2c5f782f3004a02440678a75038d00965f38bef02d20a8c45380251b5d012e5f38085004604a40468143167a0644054814500d60a8c10b80c5009a03ac6c7875b17660a946ff86ab1dd22fbc02587090216024445381731d76032c3e98eec8047008c03c811117d101e65f48191004a2f9c0a18e19010a394c7c2839d1c0a0c945f4873f1eba24a47b1837d15d2079c66b86f5028a068c7d780d500f23e1c0b88bef011e027417786eb01c22ea41188c232031023e2998ffd1fda06440a28f711a2a03941b78127011e04a65f580e6824f42840338cc51b2204a479081ac80f33a4c03c40e18bfe055a03ccbe7028638640428e531f0a0e74702832517d21cfc7ae89291ec60df457481e719ae1bd46da8fdd00f2049c070815f17ce050c0428e5303ce2fa439f8e050dea38646da8079139636546c2806702a2039a0afcbe71fda05140d18faf06de14cc7fe8cc51b2204a449b804d17ce02140c8811701ce2fac2f18e690286394c0f3814503462fa439f8e050dea38646da8079139636546c28faf0dee1be48378f9f1dfe425c1aa89c91ee1049e0938c1282af2f9c252815682a32fac73485e320de425a0a1c14701cd0506010801d05d64062046cbe704a6085a011c023011900960118024822f008c08b413d8046028a09ac0230c7104a601189b48223008c2e940ff804613fa079c023080503be01186c081d7008c56e40e7804613b2062c023065902a601182b280ab008c663404d83ca008e5f3804d00aa2fa40118bec809b085c0544023809a008c12f836880ab2fbc7098bf1009a01545f680c50045038640f81fe81532fc404e83bd17de01345f88bbb0be6108c29e40798db23c82026cbed009a2fba027c2eb0a5e1432026c04d04be05145f3808502a23c3c07f8d2b0bde008c4878b37009e01e443e8a870c2e26f45d98263020e0a942668c7317d6085468d818f01c23302027cbe7137a30f2026cbe7028a0544007801701de153402688071922) (ReplayFast.packedGroup 6 0x34c1bd8932894f02d463044a58642352a23bc0d5149e11da251c3bd09ae0df421f80ab05150c8666e8320873f33741cf43f599ba0fd21fbccdd07ed0fb666e83ec893717fc0b4850288f70c442a244758c4602b421e4435877634da107cbe70082083a0a0c9070281109e1e781e6855b018c08c417180f205c434e82ac88472c346904413948e108a16cc13505b110363ba8c770e890fe657e8b2715f10f964828392811b1694046424b816a130421c414b8496052c126422b928208ac4a243c3948e293c19e818b0809023630c808c877f241c14d43b78dda1bc413343a3918a08bc3b9438b966e14fa1c1c09d04950de6598853e861f185c1874309948e269452040118022005c1938309097a10e2037c50703960714037865e86730edc4164337876e20aa190c3a307f10c562068315084d0c7e2068f2e85af103479642cb9f720f0a153c74b070503ee5f386990d3603ec5f4429791f20cda0aec903067102ce0ce815c812b0efc404809501662faa04ac80917d602543c04245861a091212bc9bb04ad082e34c820a83bf077c5f8409981322f9a147cfb70785097e4ce8bf283af2e4c0eb4027864220aa003c007004e329a11ec03b020507561ed83dd183106f67d1819995023ecc20940b7948e0662013c0b7000e009c11e40b7804e001c62740278b76173463d85cd0b7631e43628c69183e31bc00381610b9a16ec5278026800f2fb42e685bb15b6001c602408b983e0dec21a40078b76173461285cd0b76022c12581bd1ca628bc13d8e67014a36a45f5828f052e30ac7028be90d161a341658c69183e17045f68e930dee1d0c37a86f90df60a9c6ca8d851ade30c40ea84a3099a2894091812508ce1abc60b82bf0e920b044dc88050c9a2ecc325883d032a001c05b8c1f099a11ec14888df04bd02de05b87cf095e1f1c3e081810b321474475855515ce126c28140b79372307c1488533016e3ff41d28ab906f102de2e084cd13720a4446f8c691f5e3e6c2e68e4106322d0c7268e5f1cea0c941f189811c96396c3868ea107ca10347388e871d3a0e8c1fc8f2f07321e8c3d5839f1e563d0c70c873f016e3d643f987f7063e1b5c4078c1f1ec23dac40e8f531ed23e0441183211056416c2e790490b7620c4466855d0aaa140c17a877315ce147c0c0851d07160fdc3d98f7d1f2a3e9c7db83c314fa3fd4802901502e60b5c62f8474894731a460f827b17d630c451f8435877a10d224dc2f50ee5001e7f6847b0522237c7f68be711861dcc54e8a9b1542198c024810109461284003447b97d21f3c52b869c84bf1a0412f413d920e04f223cc76915222bba23acfaf1f66104c5408ff12002404c0ff89ec87972f9c6c283ca878b0f145ef446d877a186c32b4393934a0e4a105c74b03a1081e103820b17f911a6058875c88c7221c58b81d688b7291c6dd833c826b04d451c89070a81115e04e815e88a3165c292444d97e20bb45b84447813a027c113433d949e291c20440bf96ce02fc1628bed0b7a17142e7833d16ba1be437b8267088e2eda225c3130efd111e37c82c50dee099c5f382f516e2231219ec33d088e02fc5d14447899a0cf63248bed058a1b0c05f833c8373016414540bf837202fc21acbf1148d06e632480bf17e226940dc837a8863127c08c41b98c9202fc2e285cf17e226945f686f9058a1bdc1338901148e28fc46284fb037213345f6831308722ee20dcc77316cd02fe05f855b0ba22dd40dc40bf8fd618f432185bd0b8a174405f412794be049a12bca89034b240412f40bf97da095c2188435034a02fc5f4876316de092c4468d88886b095c2188b7486d32cc41b4443196de02f45f6824b054e10c45f48c2888632fb43aa86ef0cf90da6482836884af2fb45bb8bed0df20b1437b826716ba2dd405f844708962d9c36f8a791202097c18982570a3910be5858af888573d4c0ca442983260a2a043c0a5010e0922212c4990956108e51f88fa8797272c1e5441f8de21d4c354817a883716dc4fe8417949e11b21c2c2f5070a1dca190c3211051104e19085b0873f0c5436a40b793ea0c5405b839e87f30c541fc441193ea02dc35e440d862a10921fec31510190f8e05b83e287eb27d418a80b707e90fde05b89f5062a1ec21f9c9f5016e1e921f8c9f5016e19e21f6c0b713ea0c5421a43e9816e2ad21f3c0b7155d0f764fa80b70be10f6e4fa80b708350f2e4fa80b707e50c664fa80b706310f1e4fa80b70c9d080e4f9820282e727cc0b941ff93e607fa100c9f304010f0e1908462876f0c8423443b597ce034c249877085eb234c17a8bf08763098c1938a6e875f0a2c32f82ed0a090eae2ab8b0d15e50cde474833683bf1db465181de875326ac4d6826687372fc424c8586873302dc50240fb854603ea1cbca5f14810e564838393948e28e21c4c32915dd0e1647c88ff04cd0cce5818af6816f02dc5f34315862a0ccc5f8432197ce0c821c1c6f30d4e05ea1c0cbf10d9a288c35842cf8b4e165c579419b92fa0b3a040c19b0102040a1bfc26705e21bcc35382fa86fb0c1c224877e86f322fc46e8772800f2fc4003436f966e25a2029c03900a61d621b6c5970ad50d56581835486d32c2c29f436591de2b121aec2e506b70c2c3b2430180f20c02179c2f3128901565f487cb0e2e015463b877486af05d429884fc816f)) (q (ReplayFast.packedGroup 6 0x2c4c30a8bfc84e709cc1e786f51352158a046c81110262d9c5eb84af011909ce37a85ef148e09cc2148273074e20141cf822e88532fac68e8b69026906a60d481ab00b63a2a139c5ef042e192429a880904e50fae4cc8548834b1bdc5d98a47027a06944af8a3e8163018c2cf84c90e0a34d45148c9d07d602c21f3cb2f0a850ede4cc8b8b141a138a1d4c615099e0b9a171c91b148e28fa0edc7cf03b50ade6e083e6811b231404687728507018c15b815511ae02bc3a0405b885221ec02d842901ba2fcc171805b17e620441d489ab076e204c35484af050510a602d8da085c70e7c2d7854082ff06340a9817e831f241c0c7417f82fe148a10dcdbf051502364768313011905b627d898703fd0226275852680b7016c10d8be702da034c06a808905c62f0c1628755148e24142b18a3b045e259c0bd408988522f9c0b680d301aa02245f584c900c60bd42cf8a470b8205345e18b0b058a124451c814082db016c10d8be71a561324031859f1d6e171c17188511d5637041318b7502da127c1b145c78b3e0bd403184c9148e0c442e0c39111f625fc179436386c20d8c4fe40b3843202ca2ddc6f90dee2ecc1178ccd0ee5040e04b8102885310a4324805b1d7916c630b89e4892332d44d3822f027a063a214cb3500b63afa1d3c8050dea0e540a084d086ef059c31980f50a11016e02d880886af05d4298893a80b72f9c75a8ead00b62f9a008c0630c360ddc05a801101b5016e1e78a470686192417a859f16162414069805b0eaa24145858a470686192417a8cb306c225144ab851515322be202dc4bd09220d844a2842b06ae1c1418886170852016c1d383908a2b23f44ce851503da239c54b83a28b5f2a4c14b456f85ae15ba164cf8f1e560b2226acbe71b0a135200dc01b0032007414445ab91a237422d3c8d11279166679a81951c2112d625a87df03210b2679e8934840f2fa46fd82070082070a14ac98305920a522c5c90515e50eae37a83aa8b0f009400085b687eb180c5c283f4878b08541e2451d8d9a1472094c6f502510b2e7d182ca8b0b0c7c7a042ef80f20bbc35288f28163033c058457d86321c422b7cf411d1d156e462850a8a7b1fe429e454994be104a058c0b1024914f643c8bb28a2b2ecc1f945138dee0fca1dace5307e213746e383b48a17291c2558c7d0edd0e8e48081fd07450c5640183148a0b34ec18a43fd90060ff2280cd3b07f910d610a855a86ff33341bf44118ed61042215cb2f0a91108e53f850083eb07d45f4438583e207f41c2436d834215dc1b6441f85ba10d21cfc8ff083d05764d5815c848b0eec12241f7808204b40fb805700f908e611c839e88231aac73d43f3948e0e5a14dc6a1053504ce35781330b6d0f9e2f7853485fb0bf43b2419f833e067413143b587ce0e7a1d8ce8709dd0c8620883208757298c29e429d8bde248a11cc3f31cd508ce5238905147d083e10784d68393072c60881c8844b05244f881c48423132421c41c58a1630cc28241af97e60f3c3bb413b9bbe10aa004c217038a2fa45f6857d0b0a2d0471d858702d2162c2b78beb0c46341c47e84230756365c0d785130a5e14544478ba5051600246858233047204ec1da41c596822fb471d8be902d2162c2b78beb0c460a741088213098202d41d888fd15e6108c58682250b32071214ecb4117da15f471d8be90b0a05a42c58beb0c4623f45798423161a365c14e851304662e922ccc03b17cd15be5a089050ac61bdc37c856f17e60c5c0d688728b1f32f45798b0d1ba1162e5f6857d1011161e0b485810bf6140a2c2cb4115061d840d6457d97da2fa45a08bf3120a15be0b485ef0ec2108a2b1ca47120a28e2111cbe70a620fac111455f88be258221cc3d708710dde15b837687cb03541f24483948e2ecc1bd445d899a120c51f44558092011c49e42079f363e746fd845d08aa081a21cc0b10871152e47e854a88d3036c2344423835a108c579455b8c3624822abcf8f0379110e74e83208853110c696842880bb02d402e454d94f60cca2a5ca7b165e0cca0a2c23f028a1f02055c0ab1961152654685428a8f2a3c14b45438eaa10ba29fcaeb181a28e21dfc6a1077d03fe34c80ff02f514f65238905148114e638c8ab08a5b2314476451d941e077a28bc90515f1145628986e0885f23f42174497879e125a288cb9f17fd141e70c83e90a0d143658188fd15f1141e2fc89e903a9140646588e90ee50fde1fb8de489fb180c5ca850283ab366c6b881d48733366c6b88398882335c46cd841087c735c41f143f79ae2366c1fb43f39ae2366c1f943f19ae2366c1f843e99ae20fa21f3cd711b360f9a1eecd711b360f721edcd7107b50c666b88318878f366c6b883c6853b141c0378513111d07d614e81f50395045e3b08b03150623f408b43f597e6079c624853487db366c67e8d7107ea1ecc6cf83ec89f736740b989ee89f3135c5f841b3951a06ca277c7a90641139e533841289c7234425544ad895a2002263c4c70b9513863b081b289bb1eac1cf44418882309c22144d98bde35b226acd711b2a272c1ed43cb879635c2268ca47045e176a258c2d71e8112be481890904cd12b64058bec89572fc452385ca854f241c15342fb8092011c4a1420f97ce04b410742f19a8a2d8c59b8d471aa20bc457980d51a72099c35582fb17ce) (ReplayFast.packedGroup 6 0xc4c23d42bf951a2cbc1c4417b8ea605ea158cbe90e9e198a148c2f50b550a3653383b4828715dc0a142818c8e12fc173421d843a087c3a041838796060a0eac39903aa2fa200fc01f003233944d284f916d909ee000865684f30f1c5f840e191fa038212bc99f0a2503ae1ee80ea811b2664046424f8a3a2fc2126c99b0a5909062718bf084270f5435d420f876e2fc2030c34500c107f64d585ae8367084c739417d83da0e8a0aec92f1e3d03ee17a800881df142c5f840a5859a050c31782910c06013a04acbed014a0d2c1a4848b090a246c43880950df21bdc07080fa812b2fb4077817d123602941a5848b090a0d2443881f103da03845f481fd0696122c242834910e215a423f848d1a7e08c404a8bf10a2a05741898d5682fb02945f6834b091612141a488710a82082c07dcbe7060a2fa2077c0a506960d2433d40a597da122c24282810ec20ac423f8473090a123448d81b30c4603bc1888335041e0b140be8b41070e24ec2c581ad152e02945b1881316aa15041bf80fb126624c44ff8be6814b188c05a8217101209b42db80a50cbe04345f3420f866a0d0c3b081b3108503be3b08895166e2a5c54c858b1766083c4d88a5f148203bc339420f97662cdc311876104960c4c5eb81d10d5624b44b741cf90ca2fa20c1c50706e105be59b842e82db17fc172816e82d726641d5415f97d20a8c0b489d7187e070a0a5c4cd098228ea098c31311de10f205fc1310972048a028c16d0515000605f8bf100022fa40a58b6f16d219241bd8bed0e92173c2de85c50ba22d9c4098811101201443f58ec717d605ac1e1833d016a082c1268b9d17ce0c6c133827902be18ea05fc00117d2052c5b7864916d22fb43a485cf0b7a17142e88be7102620444048b45186a2dac7638beb099a02d421f8b9d017e060a0a5c00117d22fb437b86f911f60382089c17716b503ae1a0844281c30c5c585838a819b3e940cc405197ce02740758be7019a00045f485cf0b7a17445f687490226354c5f585e904f6014458c8b6f16e609e427a80e10d32052c2a0405197ce173c2e885bd019a354c5f585e917da18f432180bf00a21ff20a5cb6900022fa42e785bd0c922404463825702be0a2c1e18a3f12960bca028cbe702963a9c1d7805105ca140c2a8887480a32f9c131803900a229ac214850882bf007405f8be716d20b1c4808bc304c6090401c841714d5044e0668d7c80a300e402885530aa23b4a075cbe7019a16f42e8809d0ce217445f38eeb0b9e18f432180bf05c103365f381cf02be044c075809d17da033413d84f281d702fc5e185d10b8a16f404e88f5041e3bac2e7864904821124203815301d5090624f80bf167d083e04e8b690b9e16f42668425080a10240c583f301a22da42668425049d073e5b48bed0c921bd4533811c82bf044c5f68b5917ce083c0f6815f039e0e8a107c541054a0fca0e7cb690b9e17141208bb7089e277c523415f96d2242c2e289cd13a211743b98423016a1072089c3bb05ca173c2de87eb080a2fb43248a4f058e044a000c5d10b7a2dbc0b4800117e20e0c5f3411396d20b62000cb6f0b7a17441468b6f02be13642bb8dd1031a083c2de85d117ce0ddc04b828b0122229c10780bf08562dbc0af85771ba20ffc32484d9031a05a410785bd0ba2190c0e789a517da246c19d8001004a0bdc58f8a4705f22f9c22e8b5f184a0b041518bf50242161c08982be839f2f9c01c81690aee0a8c0e780691da510ae131809117cd0a361468be6807f119c01f415f96de16f42e88be702be17445b78be71311057e0af809f05190e0e1518382885312840a443f38ba23bac1f944238626239c63043f3817e098a107cb6f07762fc410787ea87e31cc409e420f87762fc42e785bd0ba2083c1728bf0841f1014203820f16d103ae3bf833d01d5083e23b8be705462cec1074191912e228c0c843c78322131a1ddc649134a0b1c5f68a4705b105be0b4816e876b23ec184417191f605c21d3c3bb061a1dfa1a3cbe90aee05a442e81a103910d061e587e71c4238d472e83c70e3e02da190c5f51ad901565f4874900a9024e04f809303bd0c1642a81bb04610b8e42a8ec8815704ac05541c983922fa215bcd9513960fa2141cf1f0b3109d660f89a504e7185c0f340f597e2269c13a40c981ea032413541a9887e13344b441398cbe052402b82b5027204820d2cd8517ce36544e583b4816f0f2c3f38e211c6a1c442fc8e471ca60fc41908dc709dd016e30b831104221d02008c01106820d1c1a1891b00b60e4c5f980b71352159415b405b80220d0c37a8be700b6269417184cd050613ca02dc01117ce1be41a083471236016c5f98dc1034a06a44008e8b0aa20b145c68423176506a6008805b068e2f9c5f9859f14523a2a0d2c22f058a3a2a0b6c65f060a149a0aac3170a85023647d83f28023004404680dd88562fca046c0dd011902c67d18831177e06648028ff1202a05b2046c01117e61072008cbe704e63ad44028809002217bc139821700b6291c0a0808d135228fc51c8bb3118a303c321863d02aa15d4428849501622e3429f81a482ab254c179408d842e20247c840118bde09cc03181a9042e167c32480d3098622d42b58573148e241400886490bde085c4048c0e80232fac0aa80110b6e2664097813114be290437c808d0bb2)))) (q (q (q (ReplayFast.packedGroup 6 0xbda034c3a317e5000e00189f8803323e405340038282243c039800300322cdc08f401994da159c178400380e6243c59b8181028201cc00c8be9003a04d442e8b37121e083403487670ace2bbc06a8be701a6085c5f68b372042362c3e08bf100061aac1178562830329b408fc555161a3cc2039cbed030204d448781ab17d229b43b38019003a04d442e8b37121e01cc10680690282047a0c0c135121e06ac536814117d21d9c00c801d10ba08340348bf317ce02d4810861b06b2085c3be8181105e0f6413684771fc506ae5f481b5161a3dfa0a0cc4d18da04d60e681c317d215dc59b8767011f2c340474029847600a45f881351aa6159c256413597d610ba014c23b005206ac10b40298052085a094c141100a1342014c229148e00a411d8bed1fca04a413d813484532fac6a98128835717bc3248d65181e1072094c567100102c640a8817044d00a60588bf100521f5a061c5e3094902c62b381a717d206ac014823b17da030c5f58129016106662df8198825317bc13a8a4711f6226c1d78ded147e25944b3851e81633a4c0d38e05064a2fa40d58f771ece1cfc70c83891b020a6472180df0fea0c540618beb10fe394c226831f17da226c01490490a663ff411d8fed07663cd40ca82290b0a3a7c09480db1e563cf47068de7016200a46f683ea81633e1c3f18ded1f263dc47d78827108a3bdc7bd8027051e24547c780b084e32cdc1bb41298bde09d409440c38b2200a611d86170052030c10b40db97d21cfc7498e0501b63bc40d240299aa60a94015802d04762f9c5f88367134a185c5f6802917d6085c2a0890b1742106c2b04265898238a211dcbed17e6069c5f482a5102608e60708bf282571334260841282072f9c095810284631da4578421d854605a42bb904a81b72f9c4e58d851b2a3a4c5f4873f1c0a069411c904081870ef413840b984620db202acbe9110a0152056c5971a5d029e463884c81430f2c78540898622188c26484a680eb3864212405b8986043200fc5951666188c0508bf3003e0d0c10e85a317e20fac02d401f89920c44805801f0cbe165403a83110b2a02845f98b330c4602d40538bf301b6005c1e78088814f410c12283dd086d01d6053807500b20e42050c3112016007c32f86230b2a2ccc05384c900b202d45bd839100ea035433388fb07260dcc1a2401f8c462fb43b0801f014202ec05680c30c8102b6132866704ca29dc00f80b9097a0254243401f84ca12f400f80ad0c46165459983111a021114193848904762fb40b5426584ca297c00f842717ce188c2ca8b3317e6030c638445385ea03ba132c6230622165459980ad003e115c2648d0101723ffc5f980bb08a6028480589e517ce099468483e488af188c0618d61003e2f12061cbf317da1d8445086f518d61acc0038518803f02b400c85951666188c1888cb717e2334426b8bd5163a2fc45ea8623062232dc00c84d7015a36c481e801f120a28dc06143cb879638d46ed8c430711113e26e901a889b39b4206c4a5081a3fba224ce3513ee0c62221cd5d13ee1022094ca4702510d7623e835c8423185c1888210887f28343ea84b4885f0ef421742b197d22c6415841c7838e264a217c619042a09c2215cbf31d723fda158c699056110a62668a5f071510864688a4712890dde52f8376823b1334260811c882b105421084de884f2694119436f921e0dba18cc3191c6a376c621857c884b0fcc7108ddb1eee381c2be4423880e3f7a202cde308090f8e1f983e2863f0c7c40c440f863e3d0a16bc2d710311036744844283ab07543d0440983aa1e8a203c1d51cb90f2e1e5879a87a30f2c3f3431986321e6a12bc8fb04ad0b461688d8a86ff0ee41bf41eb9722118a0bdc1eb02f5007e4d8801e818b2d04062401387a2004a126c90304990f761f58bf086473a4c1e587e706460f7420784070fe10e5e47d8396880f3f1420342b197d2221415844058fea1012203c5051fa910167ba850487ff2fac7348fc687e70c643f343dd9b2a272c1f143c7893e04121e1c40d17d10eee04e85f304322e6a17dcbf10892113214bc2f305f509ee404827b17e21bdc37c84d3134a150414b427b9f620ef45f5861b042a09ea1bfc49906fd0ede37a828c86ef23ec177408981121d92168c00108d9079e25782d0802f2fcc1e7864903cd003e00b800f06ed09c62f984df0002177a00ac079010a2cf43528270802700540098468876b0a8c33743af83021cd42d843ab8982048a148c57705210e8e2f784a8871f04b47c140098892062c0048bf0818b1abc1c780c4873300ec23e418383061e8a194c563134e268c194426f97d602b41a5826e8717185c251438987961c421c3c2f50a05092e1e7824a870b08bc20943839d26390a1bfc09511490c3e41b830e86fb027c22b41af97e619240d7412991f604a21bbcbf30c9221b424b437195aa2b645ff434b810602ec21f434598c22fc21a0cb030a2d0ca61948905160620da19eca9311d20e12182cb0b06090a1e5f883b9050d0bf616f82fc81b321d427280d88677180c6b642b18e360ac218dc1770a490bee5f482fb128a2c340e74317845e120a0bdc1e9027a05ea126ca8f04990c164828f0085f32fcc322842680d7085c3fe806a85ef2cdc17042e78c2e0ef41be42e18d02143216ccbfb1da10b3652385a68583) (ReplayFast.packedGroup 6 0x15144bd8979024e1eb43578b3d1146225c64a88a11136119c30c800b018a17b4040820f06ce0fac05a83bd0aca155417d8245019206fc21840c597e208a43fc40c384f60c22040cbed00aa23ec13d820f06e5002e53d81eb0222002a02acbed1136119c06280b50cd601545a38c8909290156062861917da228423380550186037c5f881190052034401d80bf02461334265812b044a26a42b2863d0aba2b444e086af06de0c4c78a860b131e2ff432f82a10101048e06880bf0aee02d40918d5f16a204bc12385890b2627c40f6411996de01a206fc0c300aa2dbc0628bed166e23ec30c8c951142119c1de82e702860d9c168849f0aca159c12281bf023221b2061c0c5085e2fb464a8b3706822a1c5428bb311f62fc407a8a4705c2052c03ac2a5019d01565b780c517da282c70c889b01be3a4c4508d9500ea41ac721838b1f0e3ff464a8be900aa030c0f08b0b1fda076c299842f17e23dc448a826d07b6239419b8831044a19247d7828f01b6087a112cb6f0b19087e6c8827080d32fb4233889b016a19ac24a806882332b44135811883db36ac3178de11981033e2338bed113602d433586191142125471c821f019e044a062c01f018907865818bed192a07b4149879f06822a145cb40c5818a0fac073cbf1085d031605a8a5f17da228423383cf0c9202540698265098229dc452837f017e2d441d58ced093a2fc4097899907ea03145f88999049e228c44b81eb01cd031612381e10b12031411289e308a509c6211826e841f192430c83c483c32664127805504e1039e468899911f6297c10784ab01ce09e450483b316562c440f0837105dd0b4e742800884df3ff429981fe8017002c1b24255a0fa0b4a100c8891c6e08020dcc601037100de0148036807b00f40148ed283732fb444d84c9016a2fb4233905516ca3abc13780c7037103ae5f68a0b1c32272c6ca8e9301d60952169c95505a5044e05a8bed08ce044c5b243078c3a3302004c623060e10ec004898e84070cdc10140f18bd202bc0784457950614321cbca4713622ecc1cb431b8a620c6a1a6c6af0d5a0d32165cbf11ee624d4165444d882e03f2101cffd0a66080a05fc0b5017d110e1b48c0d0ac507fe49b83d903fe418a207cf8f1fda16cc7d48027081d030e7348beb0886030a225cfaf103606a42d988e504010ebe7f6853305b73e1c7b88faf035225542d982d30403009c10042d39f0e3dc47d5845684371a1410d41c791360ebc4b381c680a31d3458582d300a22bca0edcbe90d3a1f3c16d81da80a32d04605805083b72fa434e81da888701d470c8be91c0a1cfc2be86ca874f0e9c13142c99ee20b245f842f19c32381c1788be887b73cd42c283da85e306f40668f9b1f3a25343da8a230b520bc216ecd0505b90b264728fab084e0b220d5c1ab1cc110367d0840c8853289c23a42cb8f6e2e6416543db85320652100c831051e36441ed820120c5103e147840e8407364482f8202881f336c80383db081e0f4a211c55702773cd409d420384060804833440f9d5214cc10044078b72420a0ffd01303fd101672981b503a90ffe1e88407014106ae03a83f3035507fe80b81fe82e740540b943d9a02a0f62100d01504010f8e795840e87b740741f14203a03a080a1e5ce9f10490a6674f882083af075c14c41b5879606d214bc29717cd0ac6221818283db07b415843cb8196108a1c5c31507fd0e2620283fe84d71abc30b84290716135c264844b12d1071e4b287bc82ef1f343e881c681970e2405040c997d605dc06480cb04d50b2e2dc82ca83472fc45c081a284632a1c11842818b3a0a021dccbf3135e022c359428792ae24fa0cec19d0a7507567298e050796396c5f481d507b612945178e53089a12947c4409b97e20ee42ff809b050e0a2a22bcf8f089f065449a407f810e0494041807f04910b660b482d88893228c44b870a887f1d8457e8b270b1510de2dc8c4b17e1109e729894d08b2113c62543fb87f6126a09dc13b1ef506d62138437036a27a40ea44378186109e7338e7117d6129470a844c81430f4405044259ee20e12036c09d00d9107626080aa81c736544e581d48197038c065441b82ea14c42944407880e0f2a100d01d04010b7680a81fe849b0b741454229849a08a202dc0d300b5101e4fb8f5c87130c644fb838887ff3cd440d819487ef3c1c3fa4203a08e080a0b9d04702e50f8e824820287b341240b9413196da04c21d9ca09087d0a06310828083bf077c5f8427384e62fca047c577011d05be3a6816e856307a415843a387aa21d2191c32317d907560eb81d482f71be40bd41d78796101a0c0c887160e075a0b2c5a50301055e0ab816487130f8c71a40f181e2048a1c3c6f501aa3422081c03b020505c62ba8b0d02e10ae6585817085030ae414040ad8c460c1c29780ac81bf037c1ff43859e3e3cd40ca856e82e3291c0b843779b0a0ada1b6c5ef1da10d9e5f983bd0b590d5e43682d0868b25dc46c896e864b1d8459b8cbc85ef041c37c838484db3cd40d4c58504d904c609881a882773cac79e813a85e306541fb426d9d1e065211dc2830f6907ae52681ea83bf1b244cf81de84532ecc04641b59cda030a0d5ce210891002e005851083030d5c02841359e5204d20a0ce5b1fd104d62078d72823f0e1c17940a79292254451d40738ec2)) (q (ReplayFast.packedGroup 6 0x2c6eb401997da004e25d8bf309e62f9c25d8855012a021407b8be700d60a8c42a8085114e06ec13180d315a20a943118bf3134a02d426082170ffa15041f788c5088e364c01080130e5a090400c861c810b2f9c5f98217019a2694064809f013a089c1e682f5010903361e68be70546034c5f98bf1093202741c7872309ae343c126840a81930b1c5f382a301a601ac3fe881110261c8c2a08bb30eb6032415180d309320e3c26b8d0f083e0a2a064ca7517ce0a8c2608d93134a0f3400982ff148e04f41df81a30612157c4f08440812b2f9c25d8bf309b6143c2ac8b8502d2004c1518603012a123a061c787127902565f384010546034c020812d076e35b407e8bcb0926395a007ce190afa06d4007406b812a10b200ccbf300320e5c408401d96822f9c152802913b6055440940138aee2f9c1518401003a008400981bb0cb614bc1b58ed117e20bd40a982df0c0617d45238fe513fe263c06b834f00d611bc0d9823d04c501ae5f380130aee196c5f8801d00420dac17a8fe5080214bc0a9898f03760b7c06b8a4700d5004e5f6805117e6030c40885ff17e23f942bb81fd072e15045d9811d016a0a940098d97030e064c21d8625151a3eea009cbe717da01445f980c31022085c2ff8bf11fca375c523860305460bd40a982df031627fc2d0833d072e2ecc08e8013016a10ec1308eba818715dc0b48fad1ad903066ca89cb0195004e0488012817f065479a8f1f1f0e12c414c83cb0b721092003cc9701aa001a05ec049008e0b32058c76b150a0c5a052c1fd057d026e4d281a281272fac2f18e691ca60fcc7e18a6906320502044c0410076135c1d34085869221d2036cbf100da026a03acbe90aee275a035c59317ce01ac1118321069d01ae5f3822314ba0cec4ff40698bfe3b4202fcbe902da30f202acf87037a0334213823a80a313640c68e3e802f36440ff400b97da002c420400f92aa113a005cbed00161d846d6800f002e186c05a80550992014402a80170c360c44125405180a21384606856318d60f046448685037101465f6800b1b5a005c02a84c91eca02d430d800f0ec202241088b47037e340470083c1021a399402f890517da1d8463586f90c36014422f855b1ac5017e169849f0516049422f805f01de03ec3dc405597da002c00789051e662cdc02a806908f22a3c7f2848280d301545f68905002e003c523876100ea002c4828bed14160c942998ffd1d2636b44e580a91c0e38646ca81ab001e01546c281d71c86065479a832310362fa47f68571002e02d430d86f70df240dc034806b010a0f0451686851aae03ac160815d05b502165f68e931416002c6d68d951396003c00b8f8700aa361419189050dee1be481b8e19032a0c940548f351c0e06ac0eb8e4301aa01a47b8806b0a663ff45f48fed166e02d452381810ec210fc1198a65010a112c075852f001101d62b18c6b134601d43fc408597da282c38584491c1e226444088630f8204cc0f1406b9fca04aa034c5ed077a12a202ac00b120a2fb400b861b1b5a092c189819b09820f3c06980a917d215c45868b37064a02d40078a470ec201541898a3114660b044b48977124a02941a6405598d6044c10b401797da002c007890504ae02341f586f9206e26ba007cb6f17e2085c6c5400b97da1d840058bed18d61be4007801f181a039c6b188e902f9003e5f68a0b001631ac37c8905001e02d430d80e7148e060410b87fd0ff2326c6b18d8b035e08bc17b88c5148604ac53280ef0162005c2bb8069001e02d430d8bed1416002c63586f901ce1fe4117812b1ac6151c3fe82171b162314077861d035e241417b8a65148e060459b80d51b5a01542ae831b093e049435787c1068a05da034c069166e0c4c121895d08760fe40a240698b760154571856708aa275a02acbed0ffa3d3a00bcbe90786042c50d8176801f10bc5f88bed07d619241e7806a80172fb450584671142325402a800b010a2fc4049808517e2291c005805517da282c45084671d5e1abc00787fd0302030c00b857700d1024e7b2861b016a13246448eaf10da1abc02c8b6520aa09a4063821b07820f3c24a82c5018202f459884430ac6030c3e18387176615dc14588c503920c0c07787d90fc20542034c00f0016322430d808517e226645f680ef05ea2314109886d16ca01a405e82c509fa2ecc0ef839504cd01a6109886d092a332c0498c9c802f266452388a3112e32540c889e107662ca43fd8a3f07e21f0a007c00b1912132405a861b010a2fc44cc8a4708ce01a45f688a10686192406983cf114a296405f80f1025e1ff40c0800f002e32744f882d505ea064407740938bd2180c04940c58352367c74740858016322404240c397da2fa44428c95120a2c2c1b48c0d151e03fc5cb408599a20d5a034c6430b360ea200ac6f90415002e02a800b085e005459e8069054a00a404289da80d301a402a800b085e03142bb8bf1148e02d430d88fb08ce2fb4000827b01860e4c0a58f6d012a092c067802b0a3615aa062c055167a2fa408c82a5010b2fb42a18a8f172d00565f88a4708ce2fb444d80b50cd6186c59e88fb192a1fe453d80f50a7a23445ca887904ce0a9414d81d10d5612540678131099a0e04042801504b224b429c40818bfa150a03acbed029601d418b400b91f62fb452f805511de) (ReplayFast.packedGroup 6 0x180c78d817e807f2fa42bb8be7054605a40d081cb03f207d44ed801b0802067405682e305020c9c1a3830d085100be5f4801b032e2f9c151816917e2023404e85ff093200940348249010e02ec1cd84890131006e00d8bed09da051a00dcbe7032e2fa415181690bde02cc00689050036025c0438bfb049202ec041802f0782017c4cc812703f6170c266843d020e0c3406a810304c500be1518137046e291c22d80f907322fc200dc5ef120a014c01f868917ce065c4338be9001a17bc4828bed007e023452380c5147e133451c80d50bb6014c1518169181a017406a85ef17ce014c5f4890517da0a8c025801b00821d845af805703ee15fc2c082cf01fa048401782bd056a077408a81390a49017632f81c505ea08ac22a808100ba253c2c5405f97e2017c04640c5878202ae074821681032fa40f98be7054628e460680951b45014e5f38b0d06aa012c32f403f97d206840e04025843a2f9a00bc01717da0c140778bf10192009459785430bfa0a9410b80f0804b03745f580c9167a1d2444d83a50d56020200bc0a51ca603bc5f880e90782104c5338d9507e63f0c5f389cb01162fb46c280cb12520fac7c384cd01aa3dc429981950bde3fb47d78ffd01523a4c1c48e43002e03a41ea83d70172185c2f78be701e23aac055806b004a0a2c2b28052802f386408c873f0e920adc13685b3004e20c400b80a501de14cc2f78be71fda346c0b18e67022d005e06280e11bd63e3c357828f002e2cdc0de8f9b0cba37ec07a803f047d03862998fed1f5e02947298d9507e63f0c5f389cb1b0a032c749838901de3dc44948e43023209b42d9802710622fc42f780c51bd63e3c1478017037a3e6c22c80f5067d03166ca8be713963a4c6c280a50232065479a8935027625540628f1f040a0d8c1d640dd9fca110a064c1ef03d207c418b40c59c32036a01cc28b093e098c5e18039089a3302061cfed0a66044a05ac0191f5d029600583de813f20c472480c901fe3fb416e4035917200d2046c08d01272fa4054408d97e2016c5f3800b00e3262410b406d87760034198405d8ece1d540e64043865e0824021405b97da002648280090dee1be42bd404397660022010c5ef166e02a402e8020806b3a4c252402186aa2bca009cb0b018500265f3804317d2153c01a84ed17d602d40218be917ce243c04f80e1056604ac009821700420cb412980a5054605a400186230cbe18e4004828a8087082c1968238806b243c52f82bb07922f9c5208a4f011a2fc40998be907be1d5406e8035013a085c2768beb0bfe0bb42978a13030a11942308043080229dc78a8ec4808704bc0914035921e297c1e48a411b0a0f4415d8be7027a272c6ca80cb1ece0fdc069808d1ee62fc40ca8a4f07be1d5406e8b0b1ca604c4099809d1252085c2768fed1c0a2fac73485ff1eaa038c04984090bc601b424f831507623a4c15582a9053e040418f84dd00920f8c33180c5074209f431d804304b6016c6268071006a3c7c09d8283098a12dc36c838d029204b42b685890b6904f64878a5f079229040468a4f17ce04cc0f2832d17d20e7c7778eff05ea2cb2099cbe701d62fc40464131921e0aec2e98be900323f42036ca4f00d904be5a0898e825b2fc416584071732080a08bcf7117e23c7c79a8e53081a0b244aa828f126a005c7c7801c80532f9c324802881ff045c07f8172812b02545f3408981122f9a036c06d17cd00f60cb803c806f00dc5f3405f80be2f9a093c27505650006309800105f1049631f8be6804300845f340d18bde0f3c0688216824723f45858af2823b256414341199c320fa4202411787a61efc0008ea8814b02945f940178002005a089c00104010446000826e821b0004207410b80020eba07fc00107b103ee00083b881ef000413940f580021052078c001085503be000900281d735fc5f940e980023e5a073c3b717e503861468bf281bf000425440d180023942067c1fd17e503360008dec8193045c5f940b98002200204fc39317e5026e00084de812b2fa431581c5029a054c0cf8288810b2fa4151853106be07cc315814d007a067c1a8406b8c2e18b202ecbe9031a374202acf8f037a10dc178404f97860f1a025cbe90082057a01ec00d0166098a000cbed00020ba2014c1971d72003405c4025832e05d4074845080032fb400084f2803b06f438e80548017002c5f34001842a18640008921079e2fb402e82150c32000479b8bf1134a243c01484130726291c37b86f9003a0b140dd8dc304ce2fa4462874905e625444a7894b12ee012c3b98b57009d00760008be7042a01ac79b8bf1134a243c58f83930df21bdc06a812b1a5602d471c801d0aee000410a8f3717e2243c1c986f90dee00f200ec01d004a161c18e812d007a000410a8f3706da2fc4523800b042a18641be809b076a0c1a00ec03d00021d840d3856b166e115c00e403d81c22fa2014ce3b166e00a45f3800b0af2000410a8f3717e2056c0dd8be9205e17bc2ba816102f2142413b827d194214ac29b804317820f944fe4029822e2f9c69584b30002085405a86190bde15d44de8e99178600a401e815880d7085400083eb1e6e2fc202ec00100ba0f5421a405d8002085479b8bf100d602145f68be7134a243c7558b1f0a763b245e1812b00b902166958be680d7051c5f684188043))) (q (q (ReplayFast.packedGroup 6 0x2a440bd822d014e079a008c0d1042a005a002ce6717d600f47c38d8507a203440058e531f860fdc78f80091d261404019802d17e23dc45f38fed1f5e004470c80a10e7e24a472182d7026a039401380051c0a004c0168bf117d600c2009cd9501b6272c85280671f1e0a3c0098cdb0052401c08889a3082231ca009c0d10016394c7d78199037a10dc1f6400597d600ec004800b00a200b45f880111b0a399c5f58e930066291c78f8f7117ce394c6ca89cb0306004c85284dd04fe217c14a88fb000a0c02009c02d17e2034400480110016394c7f68faf07a23f0c1fb8f1f1d26140405089291c860b5c7b88033026a03940138beb113600f47c380671f1e0a3c00981bd1f363e745118e030571004e004802d17e20a443a48a471fda336c482900702220084009867c807b034401683dc805300b45f88fed01a2336c2218028806700cc0168bf101a217bc01e828509cd00f65f58033005a2fc45f68031854e00c201dcbed005a2fc452380090dea0a44018818f0ea61e24032403380022f9c4e58d950006002c2f78e930066361408c81d500a213642bb81692096046a019ce9317ce002c72982151cce00cc25288b91b0a0302019c8fb005a2fc452385ef1cfa09fc42f822102e201e408f403181a204a2016c0ef042d000e0018216805730341f3400380062f9c06882a3002e2fa2014d0070221000e0778be717da0a8c5f485ef17e21d2401482851346000c5f5402997e22f9c06882a317d22fb400480110e92104c0e38beb0052007a001c2c3000500a60688be717da0a8c5f485ef07c22cbc2a18c0d01160b0c06f8bea80432c2c606837880370dec4d18c7280130004004400f9bae13b41298bea800f0a8c5548aab13fe0a72000c00101a1000e4028bb28003000458580568003002c2f78be717d20a8c0b4805716062c341aa852f0036002c2f7805706aa14bc5818b0d1a522fa40b48be7054638ec007808d148e241430b800106222fb42648007093e000c018803b005a00ac0e18f090b6e01fc5f5865f00ee08341c88b410041000e02b8b0300162c345f38e3b17d237440368b371ee206b410b80031e3e002c729800f1c323e147498501073a381c5f680a11252390c16b85ef0c2e24140468a47000e36542be805716062c346948be706aa14bc24f800109922fa40b482a31f5e02e40748bfb0782197c5a4856300b2010420680d5007a30340d28135024200cc7fe86d92022076410380c28037097402d400f800217bc5f38bed001e1d54014400f97da0004031808d0002291c48285ef17ce003c1e08a3f00522594079400f811a000c00083110992169400783eb17ce17bc30b8905148e001c20d8d2d00520234523890517ce2c2c0798305061e04744b2862d02ca012451d849f01aa01f40e982ac801f003c1ba8000801f0234001800109920c4430b85a50836291c4828be71b9e0fac4bf84390312006c1798b0b060a0bd4187893f1e8a18b41d1804904c62f0c24f8ed303ba0ab2003c08d1366085c04d4003842e00045f380a9000e17bc0148be902d2003c2c1804517da3c943b3808d121e373c59b84c900062fac44d802186b21f04397896705ed001e00585ef001e02e407480070c2e0004188865f004239fc0b38251018e14841a98109160500862f7800f017203a4003828b0cbe0bac7188be9161606da003c00b000d003e5f382a3012500065f68fd117da2f9c0008761011a243c73f80a917d2011c1d6820506c215c401e89390ac603ec0e889a318e9000600080a91c0d00060498bed121e02340008b03084208c417b894f1c7a02c41994001811a0fac00780a90001003e5f3800b054602345f68d2b07d6185c48785ef0ec22cdc04780210b1e34a4007809d07760fec04482e5009d003e5f680a9032a3cd478f800b1ca602346e78d9507e63f0c761831912520ff440d8be713960fac7c38faf1ee200fc10a83831d26399c1c28d85001e0154086403f801617bc59b8bed0ec2023c4878021011a373c6ca8e190afa05a45f382a3032a3cd472983f31f863b0c18c892907fa206c4e583eb01d22fec0458b49107e36147d0906d1ffa02dc085403d81aa27f2017ca4f0e1100a65f480b30036065c0068b03005e068403a89db187a1d04014835d17e100be5f6801b17d2065c00685a501660a8c01f805300c20cd4634803d06160d6c17e84f709e2012c2a5802e80a7006c04688d117d205a458185a50546241411880bd039e13a43828a7b0a9a0ca455f85ba807f006c0468b03019a241409385630dee1be462b402f832e05a431581570b863a8a014c9050179006e01f85ef005e014c00d8be90052015e5f689050ae100be5f4819717ce0a8c0b4803f0bde025c12480830176000400d80b3005e2fb430b83cf01ee015c06b8481061a111202bcbe702d61072000c197007e17bc00d8be917ce0a8c0b48617079e03dc0008097010e092405d8083069610f4240846b061a041401d803c80032f9c0cb8be90036015c01f8617001a0f3c2f7808500d6000407b812505460a241458095033e012c020813f01a6036423889fc80af065c01f8be90bde2f9c151816900ae016e5fd821680af2fa400d803f0bde2fb402988fd00521d8441b403f805e2fa45f6819717ce0a8c0b4821709da2fac129805b0b2e06842bb8025007e0b641a3806f04be) (ReplayFast.packedGroup 4 0x6e00084fe802f0004201401580021b02009c00115b9004600084ec801b0004159400b8002331a003c1e5000100167298beb1cd2178c01a400386ee2f9a000cbed01a200042f7800301be022c37c8006800703440008beb000600540028a470036001e37b8072800b2fc4016400380162f9c5f4800301a21be404580aa800700145f380091a5623ec00088d1148e000c0688001058e0c5c0f78072800b2fc4038400397d200040058c3d114e0b1410c8075045e001c22a4001842e00040058be7000a2fa40068003046a30f471f814f01d1001600080d100060014008843301aa004c01085670aca26f400b81b115a23702008c02d17e203440088beb148e082c00d40118022004e002832b00422fb400987490aea000c00585ef17ce159c0128dc102c603b40688bed005a4162012c0370009008605c8216802701ec002cbed005a2fc406885ef0012001414280110886007a002c0d1005a2fc46e7803d1f0e00b47b88005032a00cc78f8f3512aa24d47c78d8507a203440058e531f860fdc0048e930a02206c7338bf1148e2f9c7f68faf018224a47218385017e0954013828f0026034447d8e931b0a2fc45238f7100062f9c0058faf037a007426a82b71c0a38640b4802505220a5c4be8cea8027336c8038111165e032401585430bfa)) (q (ReplayFast.packedGroup 3 0x1be44e582170022009400080131b462fac73480051ee20b1c74980270bc606ec00f82b10712390c26e8f3504da04ec07282c91f1e0a3c19c802b037a007422c803917ce00b40238033001a002400c82a3055e0244017870906f61be40188e130022002c00a8beb0036004c014810f015e01344858017082e1872018cbe7012205a415185770dce013400dcbe701220a8c00d4007806600c40168033001a002400c8007090500b65f4802c806700cc016c02d02dd00ce5f38bf117d20092007c14700210006000800e80630004067402d8002010a015c001013d00a600080a2804f000431c4025800203aa010c00101cd) (ReplayFast.packedGroup 1 0x197da2f9c0078e19001200cc00680a51ca60e7401680b500320a8c6c283ff1252001c7fe8533148e0fac01088fb032a0dec7c38d950006))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 17, ReplayFast.get4 done.1 0] = [0x4000800080090000008800010000000000000a4008000000420000080000000, 0x40008000800a0000008800010000000000000a4008000000420000080000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4000800080090000008800010000000000000a4008000000420000080000000, 0x40008000800a0000008800010000000000000a4008000000420000080000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 17
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080090000008800010000000000000a4008000000420000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000800080090000008800010000000000000a4008000000420000080000000 (by simp)
  refine peel_all [31, 53, 58, 87, 98, 101, 103, 156, 175, 179, 204, 207, 219, 235, 250] 0x4000800080090000008800010000000000000a4008000000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j9.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800a0000008800010000000000000a4008000000420000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008000800a0000008800010000000000000a4008000000420000080000000 (by simp)
  refine peel_all [31, 53, 58, 87, 98, 101, 103, 156, 175, 179, 205, 207, 219, 235, 250] 0x40008000800a0000008800010000000000000a4008000000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j9.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
