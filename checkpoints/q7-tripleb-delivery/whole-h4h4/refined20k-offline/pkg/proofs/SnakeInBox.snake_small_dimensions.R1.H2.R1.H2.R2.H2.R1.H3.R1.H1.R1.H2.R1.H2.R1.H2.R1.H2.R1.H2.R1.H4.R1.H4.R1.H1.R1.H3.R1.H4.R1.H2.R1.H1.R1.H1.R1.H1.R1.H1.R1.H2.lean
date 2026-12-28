import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1548f8)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21642b855) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43584d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842f821) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c72869)) (.fork (leaf 0x13225c4a889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x87)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xc21742d855) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61d439863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x10f1c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2844e88d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc3583b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1101b1) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x18ff1862e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61742d84b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1be36c6789f)) (.fork (leaf 0x11218d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de344678c7)) (.fork (leaf 0xde19c2782f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e899) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a631c61883)) (.fork (leaf 0x10c163) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021e43a859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2d857) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1111a7) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1101c7)) (.fork (leaf 0x1d61b435863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1101ef)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec59893) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15687c)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf21642b819) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x10e1dd)) (.fork (leaf 0x19a2b44688b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c6584b)) (.fork (leaf 0xe21bc2782f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f899) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045f8b1)) (.fork (leaf 0xe619c31823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea35469855)) (.fork (leaf 0xee19c2b837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x79072)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21742a81d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a2644a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1111f7)) (.fork (leaf 0x1ca2b452825) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021f43d86d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x63e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2023846f8dd)) (.fork (leaf 0x11018f) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c437831) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14e29451883) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ca31461845)) (.fork (leaf 0xce18c23827) (leaf 0xc658523e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822f45689d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f470881)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(finish h)⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1558fa)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b21642b855) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c23746689d)) (.fork (leaf 0x13a2444688b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b633c6588b)) (.fork (leaf 0x10716d) (leaf 0x12589a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c4e891) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe61ac33863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x5b036)) (.fork (leaf 0x17a2c4568ab) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1762cc5583b)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625449883) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee1cc31853) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1f23646a899)) (.fork (leaf 0x102a03) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2b9)) (leaf 0x1722dc54839)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e23c4580f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be33c6584f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c22844e891) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219c31827) (leaf 0xc4581300))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1322240c809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee39c63867)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22a453889) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0x123816))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2844f88f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14624c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x20230440841)) (.fork (leaf 0x1ea2e45a835) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15787e)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf21642a849) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15a2744680d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844f891) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x2c43883906a0cc19031842) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ba35462895)) (.fork (leaf 0x106a0b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e234467851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21a433829) (leaf 0x122814))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021fc3d83f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 33, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1a224447889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1662ac51883) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2744d895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622b448831) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc33837) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x20238460881)) (.fork (leaf 0x1762b45588b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61ac2582b) (leaf 0x124818))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1922a444809) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2dc59837) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x181efc2a8)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xf21642b855) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15626c45883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d633c658c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10218428821) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c54869)) (.fork (leaf 0x1722644b889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e636c69853)) (.fork (leaf 0xee1cc33837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5602c)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61d439863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1422744681d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1621c418811) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x130830))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [8, 56, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2b5)) (leaf 0x1822e45b899)) (.fork (leaf 0x1b61742d81b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19e27c4888f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744c821) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1a433863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1be35c698c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x18620c21803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de39c63867)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1622a453889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e2844f897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x14622c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1887092ac)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21642a849) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2744888d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3346584d)) (.fork (leaf 0xde1ac3384f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023045e8a1)) (.fork (leaf 0xe61ac31823) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1101e9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1b235462895)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x19e31c61847)) (.fork (leaf 0x1d21e434867) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2744681d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc598a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14224447889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de33c6384f)) (.fork (leaf 0x1021c434831) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15629c51883) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822c456831) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xbe15c2781f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023e470881)) (.fork (leaf 0x1762b4558a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4781f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1857032aa)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642b819) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744688b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844f89d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x37c3f8600bf1742d85703e)) (.fork (leaf 0xd619c31823) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f23a472869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1aa34c62855)) (.fork (leaf 0xfe1dc33837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x6704e)) (.fork (leaf 0x1da2c4568ab) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xba16c2681d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16626c49883) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61dc39853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433829) (leaf 0x121892))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3945686d)) (.fork (leaf 0x13a2544681d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1be3746d8d3)) (.fork (leaf 0x10817b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2bd)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c43786d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x19222424809)) (.fork (leaf 0x1822c4568a9) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635469893)) (.fork (leaf 0xf21d42a835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a452889) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d232462889)) (.fork (leaf 0xf61bc3582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x18628c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xbe15c27847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18bf102ae)) (leaf 0x1722dc5a899)) (.fork (leaf 0xf21642a819) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10e18d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3746684d)) (.fork (leaf 0xde1ac2782f) (leaf 0x12681c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844f821) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a631461883)) (.fork (leaf 0x103163) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3746a895)) (.fork (leaf 0x1021e43b859) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2f45688d) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1aa25449815) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x129822))) (.fork (.fork (leaf 0xc214427849) (leaf 0x110a1f)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xee19c1b827)) (.fork (leaf 0x1e62dc59893) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea394628a5)) (.fork (leaf 0x16224446889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1d439863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x120810))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17a2744d81d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13a2540e815)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822fc5d89f)) (.fork (leaf 0x10aa13) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x85)) (.fork (leaf 0x1762b45582b) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e634c59873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13623445883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2cc53837) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1816fb2a8)) (leaf 0x17e2dc53837)) (.fork (leaf 0xb215c2a849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19623c45883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842c821) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x1422644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e636c69893)) (.fork (leaf 0xee1cc33857) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4e01c)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc21742d84d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a228448889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1111c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23646a899)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2b3)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a632c61883)) (.fork (leaf 0xde1a433863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62744d81b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021e42c839) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc217c2d81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de39c638a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d439835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15229c52889) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1111c7)) (.fork (leaf 0xf61b43582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1121ef)) (.fork (leaf 0x14227c4d897) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b632c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ea2d459835) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1568fc)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b21642b819) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744888d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19a32c6284d)) (.fork (leaf 0xfe1bc35867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f899) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x17627c4e89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2b45588d) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc21742681d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3a473867)) (.fork (leaf 0x16a2644a893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x112a23)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2744681d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1021f43a86d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf616c1d81b)) (.fork (leaf 0x1e62d459893) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722d454839)) (.fork (leaf 0xf616c2981b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x104139) (leaf 0x2023846e8a1)) (.fork (leaf 0x12223c46889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de33c6388f)) (.fork (leaf 0x1021c436869) (leaf 0x12781e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16629451883) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce19c31847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c456891) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2d45689d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc39857) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023f460881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61ec35863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xa213c2684b)) (.fork (leaf 0x1722dc53897) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x184f022aa)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc21642b849) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2444688b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844f89d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c31843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1dc33857) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5d03a)) (.fork (leaf 0x1622b45588d) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1742d84d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16625c49883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0x121812))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b23544c859)) (.fork (leaf 0x104a07) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2bb)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4780f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de33c6588f)) (.fork (leaf 0x108a0f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227448821) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xfe17c2d857) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622a452889) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0xf61bc3584b) (leaf 0x123896))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x18624c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xba15426845)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1578fe)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b21642a849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c48821) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19631461883)) (.fork (leaf 0x101163) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b62744d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ba35462855)) (.fork (leaf 0x1021e43b875) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2b45288d) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c63867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce33c63847)) (.fork (leaf 0xf61bc3686b) (leaf 0x122894))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xde19c17827)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b616c2581b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14224446889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce19c23827) (leaf 0xc8589310))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c456831) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2781f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e27c4b817) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b635c69853)) (.fork (leaf 0xf21dc2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x124898))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11e23445883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16e2cc53897) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15587a)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xb215c2a819) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c23746a89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1d636c678cb)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e899) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b2354698c5)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c828))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5702e)) (.fork (leaf 0x1622b4558a5) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba16c2a84d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x340580a012223846010) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec3b873) (leaf 0x128820))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae324638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1b235464859)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xee15c1b817)) (.fork (leaf 0x16e2d459893) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2b7)) (leaf 0x1822e45b839)) (.fork (leaf 0xbe16c2981b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822844e891) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19a324628c3)) (.fork (leaf 0xd219c31847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc217c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de39c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d439835) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722a453889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43582b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e2844f88f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x18622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2e45a895) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x188f0a2ac)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21642a819) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da374688cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844f891) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x202304588a1)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13e2744d81b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b45288d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16a2744a893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433849) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x131832))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x14227c1081f)) (.fork (leaf 0x1762dc59893) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d44c839)) (.fork (leaf 0x1b616c2981b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16224447889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c428831) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16629c51883) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc33847) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c456891) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1be17c2b84f) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc33857) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023c470881)) (.fork (leaf 0x1d62b4558a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be27c4781f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c23746d89d)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2dc598a7) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x185703604)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b21642b849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19a2744688b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21bc3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14227c4e821) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1101bf)) (.fork (leaf 0xe619c31843) (leaf 0x11d80a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x73066)) (.fork (leaf 0x17a2b4558a5) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc21742a84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61ec39863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1101f7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21c434867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1021f43d875) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2bf)) (leaf 0x1f22e45b839)) (.fork (leaf 0xb614c2581b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be33c4f85f)) (.fork (leaf 0x10d18f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c437851) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10e1a1) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11f88e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17627c4d81b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822f45a8ad)) (.fork (leaf 0xbe16c2781f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635469853)) (.fork (leaf 0xfa1d42a835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22c454889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xde19c27847)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x18c7112ae)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba16c2981b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x10f18d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f821) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19631c61883)) (.fork (leaf 0x107163) (leaf 0x11e88c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021e43b839) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1742681d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16a2744c895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1a233448851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1101a7) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xf61b435863) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021fc3783f) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224446889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x10e1c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x120890))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2844e895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3585b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1541a815)) (.fork (leaf 0x10e1b1) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842f859) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x10d197) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc39857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7)) (.fork (leaf 0x1d62b45588b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b63346588b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19623445883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2dc53897) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x336c06c86b7170501966708cf500ca34246a486e319d501966818cf11a02345c69580651a7d037606e8d1101ea029c69340e981ea029c0748d2b1a82002c6ad41bd815a36820d9cda31b6503f60568d9e815f03f40d980e71a8202bc0748d2c8367355c0738d3b1a6635546a48bd71a8d039e0578d291a4e032c061c0031a1902be00180dd1a25000e07381b3037a030c00181b1015d06f60608cde8367068c67741b1971a2e1c657804d1959001e72e80071cbd06be74c80051d3506b675389111d5106ae7b081551ec506a65c28fc5159a3f1a0d3cff103263fba0d2d0110146404a078d0190012406a074c0dd1a2e03c40d180b719e5037607481a5018203720d2c1a319e102b66ca80ad17161e146cb41a399d20254675419f85960c1c159419d972225ac0c8419b948a311452341998ab62e420cbcb91166e2bfa02bc3f300ae0fe20cac2d30979064e58b856b172106465898b08831f14042818b9a83171254249807083132e340aa834e830f04941984183842a02120bfcfa515023e9a0bec1eb177207ba0bdc5870abd04fe4c1813e82f32e2c3ba87df109d05de47c807482e726040b941759fee165c7fc417391f2279a0b8c867109d05be5ec81ac82db0d245c6416b9b96376a0b4ce0f0432384204fcfd9013e3f6a0b3cf2d08123cba0b2c37d0ab5058e7818f14813b3db404e8f6e82b73fec0ad416197161a84429415f971a14741a440a1814240120adc0a12005056653d8a791739055623b8b8c82a726040a3414f966222145b64067970a1e8c03387a0829b1dec555414b8e9602220a4c5690ab502867ff80a12001051e3f087df00e905163bd8aaa82872e0c4338132828322dc5898a40827f260403a4139869a2e3209bc0a10b4904d62ac8b9082672e0c50186a10db104c658c8b00825f101c2018084825b1b745c1412b93f627cc5ce41138dc22e0a088c11102260212093c399072e01c2092c35306b2021208ed021206103360668e768237033473a4117819a39ca08ac0cd1ce1043e0668e6e815302a46c9410d81523642085c0a91b1d04260548d8c820f02a46c540b181623612082c0b11b05040e0588d80820302c46bf40ff816235f205dc0bb1ad103f605d8d6681f702ec6b240f98176358a07bc0bb1ac103d60058d5881e3031c68140e9818e3402073c0c719fd038e0638cfc81bb018c67040c38186334206dc0c3199d000e0018cc28193000c66040af996603240578ca481af032465040d585a60d12069c8b314fa2912068ce8b1d1a033e16a8b8c819b39ac0008e6c818b0cbc0138336818333640408cda812b02545c440bb9aba025c6af40b19af235ec5c3815f171102b66ca8d9703162e1a054cd8701363622053cd491a8e34745ea8d1e80cb03ec699400b8016350c69980a5001602dc0638d4300ca33cc6818d150016031c0318d4300ca35146958d2d1a3a347c6888d01019a33c2052cd0717a23422032cd3319d22f14675400b819e01940638d05016e33dc0628ce70186335c05480a7015a02c405d80a5001640bc8168c668017002c63a40a5814a320a05dc0bb191902c60588c9a815b02b465540a7814e32ea054c0c11991019606380b700c6030c0018d191a3634246818cf319ea33ac6718cd11986034405780a91946329464f8c9300ca3242068ccb30dda32ba067c0c7016e018c6978d311a3a347c0658d151a0633d4066cce119b22ef466d40cb9a3e34746838bcd1a1103260648c8f011a3242064c0a91925031e67c809919f502de03180c519c9018e06380c9016e02bc0548cb5196e32bc6518ca5193e324c0318c908193000c66240c78186334a062c0c50006030466340c581863352001ccbd000632fa061cccb011e3332060c0a7016e32e2053c0ad014e32a2056c0b1015a3262058c0bb0162322a05dc0bb018240b48158c648183002c63940bb814a320205bc0a7015e329a053c0ad014e325a056c0b1015a3222058c0b1016e40ac8148c62816f002c63840b1814a31fa057c0a701523252053c0ad014e321a056c0ad015e40a48138c60815f002c63740ad814a31f2054c0a7190a02a4056902520463172056c00b18d502a60528c78814f029c0549027204a317a054c00b18d9029e63d80a596fe31da005cb7b18d100260048c130015028e0048c11001502860048c0f0015027e0048c0d001502760048c070015001e0048be9001500160028bad000d026e0028bab000d02660028ba9000d000e0028ba7000d00060008ba50005025e0008ba30005023e0008ba1000502360008b9f000502265c08b7d173102165bf8b7b172d01d65be8b81172901c65bd8b7f172501ae476800680d3226c00140678ed6001a032c5fd0005018e2fd800280c3000c2f6800080bf000c2f3800080bb000c2f1800080b70ba4002405985ca001202bc2df00090156153800080a70a44004405182f20012027c1770009011e0998000808b04bc00040418152001201fc0a5000900f605180048077027c0024039813a0012018c09b000900b604b800480570184002402980be0012013c05b0009009602c80048047015c002402180aa001200fc04f000900760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080170005003e00080150005003600080110005) (ReplayFast.packedGroup 6 0x6ac0ad826684e32a0426c8b8e84cb05540ef425790ce01fc5c141c9962622bc520400b833e368c132800a833f35ac0588d6c823b07245c78257170d03065c280c1033e0472137cf5708b23d52133d00f01e1099605780a484072e3c1698515040509865488a8f011104666a481191a8d097e224843e81071a9c355807480df020c037425d971609d20e0cdc50382371a064cdb501a1029e7908f368007000c05380c881e73af476940ef9b8a1ec46e3402381e6008c07741299e5a104c7974087810e02aa091cd491a8e048c094808483e73c9479d406f80de07ca12dce79057a39ea12cc0e91549095e7e785251fa109566f68e02817302e405e807084a707945ec42519626064c0cc424f81ce30d40fd4093812a024c37d424d8ef21dd403a424b8c2202da039c393017201ca124cb89042a022c0f241bb8d5a2e0c4fe86610e0e219c096406b948e01ac52041b5836a06ec0974247827601c2122ca7d14fe0222121c0dd04ea07ea0b7cb8702dd09063bd8abb155d00be17e80bd005d08fe1398285173508f643e885d040d05260a48b908477055c0fa4073812201cc036423997222c4c0ea402f806606340174237921e2792107cf851f2d04567bd8f59022908367998f4484173c2479142099e123c720decee51df506c60038ece835b3ae4767410f821e06b20d4ce151c55069e70a8e3081ff03fc6ff41a59bd237fa080cde91c0903f607e8dda81b736a46df40d19b5236e2003c0d101b604040038e8081a3034475d40db834a036c1078e42834b041c1068e2c820f041c1058e16820f03fc1048e0081ff03fc0de8dea81ff03f40d88ddc81fb02b40838dcc815b02b407f8dba815b03dc0568daa8007000c07e40c9800634dc06481a91a9d03de00180f7034a34e204fc09f034d08d67d08fb484673e8c7d942319f023e42111cf811f1d08867a8811a843f3cac79f421d9e523cfa10dcedb1de108660858ec4819b38dc06641cf9c7203320e2ce0b1c4104367068e22820b378c6fa400b8016375207ecd3701ed000e07e80031a1d03f66858d2481e3402407840d7a0124032052c0a51b81002e052800b1b8502be06b8dac814b071407e810d020a02940578d74838b035c6d841af81ae36ba078d00b01e102867fe80a0834f3fac0d341ab9fce073a04fcfc3013d068e7df81a282373d7c08d41179eba045a04ecf5b013a06ac7b3409d813a3dca085ce8702150426742810882073a0c08141ad9cfe0402068c007035a06bc73e80d11d1d06be0d78e9c835b06b475540cd9c96033207cce4701f1038e72280e2821f390406d4007841e043c0038e3f038a394a003c0071cc1083e714820d9c26082e6fe82099bce06f66ec81b19b92041e6db80ff815a369a07bcd4d019102b60d480ad020e03fc6b78d4b01ed02b60568d98835334d40d2cd0b1a41030664f80c0823b327406040f1823a03c40d2901681e303c480f411d823a06a40d29014835303c480e409f813e3f5c0d48fcc813f027c7f041a383463f540d48fca8347027c7ef411b823606ac7b5411b813a3dda08bc11703563da208bc09d1ee9045608a81ab1ec9045604e8f708217042c08a80d11d2d04560d78ea4821706b475941098212042c0688e94821706bc7514109835a3ac2081c103021203447494109835e3a82081c1ad1d5d0406080810301a23a42081c1af1d3d04060d68eac819b033408081c51cb504060038e6881f3046c07c81c51cb103e60038e6681c7045c07181c51cad038e0038e6481b7045406d81c51ca9036e0038e6281af035c08580a51ae6040a06bc0ad1b3903260648109020203e46b840c9815a366a060c0e30346030406d80c901ae06c20cfc619006e2e0a09dc097030a055c09d40a381462d8a0c8c001033d023e0de8b8a80db023c036414f83222e42004c009029d044e5c186db183a044a103c851171502ae04c80aa840b15745c84203897a2e3a100c001114907fe05185d481e703cc5c141fd8db22e0a0fdc853171507e64278b8a83ef000415941f5812e04ea0f9c08f00d903b60768b8281df03bc5c1402f811a00ba0f7c4bf171d079e2618b8e8303026c0c041e5840e2e220f1c7a1170907861a78b8c83bf0d145c641dd960e2e420edcaff1721076642a8b8a83af2c245c841d596022e420e6c557172103ee4288b8a81cf21345c540c39596064c52040a581f602946a88d531a92351c05380c3014a35446a3870f1a91030e5c181191a6634dc69180c3016b341c3588d08814b07340738d33014a039c69981d5039a02d40618d251a16038c0d180c101b603240d880d7193a2ec464f41d581ce34cc0e68b831a3e348c05a80c2814b347469180a5018502d668380b51a1102ee5c78591171e057405d41d193ca31344f541b1836232c2073c0e71a75069e0d38ff4839f069c7f941cd81ce34f2060c0c119b9068e0d18cec83933f3c56c8fd0838f3b7c1ad8ee0838b394406e41bd8d5a21320d9c15d0989065619b8baf066503d609589ea81d31ddc3bf807481bb221c5c5827b17110366058817c81970d2c5c640c78f021e0c03a40bb8a42065205bc08d0c0d02c63a88b84815325b44b4807480cb10142008b9a80c727a462a89e4801706cc0de80a9016202bc6bb80bb01d203740058063016e031c6ac8d471ab6341c06580651a12341c6a48d4719b2)) (q (ReplayFast.packedGroup 6 0x2d407b80ca854737bc70182a282cb161c0b2423d847a3b5a156c8fb120201d20a4c58706fa15a409a8c0b02910a3e55c8a48844f0494113827c81ef0a3c07b42ab81c6386471740e3850e038a060c287018103e614380f8839f0a1c0e740cd850e03320d8c28703610aa6042812f05760efa098cb9112d604c2153cb9112ee076a138c193162a07a202fc05f04e20212152cdc50f72371a151c1691c3107fe2b381fe854302c40a0429d90ba21a45ce429b800a0222043c079010d084610b821117350a1e71e82211c7502960528db51b790a0e77b83811de908de11b8b8c84ff1c5438d808884f7290c6218a4684db1a9435480748403051c585403b810a020403e8031807600fc01880aa815322ac054820084b701fc0f441bf9626091414581430e960a1a0dbc1b7037e04ba12cc977143a2792129cabb04b104360868e071bf508c64878aa4817f02fc35781f88447063c13f411b823608c2081c11b0445038e0718102814b02946e94231853608c2085c29b1f19027604e8f331e950426084825b02163b1a127c1091d8508f60848ec0813b027414e41179e9e045a11bc529170d08865c2826d10f22e0a106c23d171501de5c88b13160101b61bf806d01222e22036c07700d906ce5c78585036508161278b8a81b7043c06d41fd921e243403a41fb966e075a0fac48b091a01c20f1c04903bd07367a681168387098c0f6419f88de10fa0c1c19f044501360268b86806300b401881ec82ef3cdc0b9c29d1e9202720b6cdc50386371a020c253171100fe01e804103d900ee01d803f03d9021e00d801900260204043416180360064091828f170504561068114823304cc088c8ff02ed03b65c881cd18060812065cb831a3e046204bc90d0401021e08880868103084c0c14069971601d40a386b301cd01764fc896b04f605cc03a405392ee28740e84029971a032c5f6816c8043020403f8020804f009c01480ec803f15442a3854f0a8617042df801f00ba014c0b08069008a080c5c6406980d225ac22b807f077901a653d8a79170e2e145c6851d05ea2e2c3568b8d012e04f409281e300b62c2c1278b3110fa01a20f1cb8d02aa06240b682c5008602120c3c29b1f1505862a78b8702762e22034c9eb01ea01a209fc17313ce23fc0a34097962607d2034c45900fe0ef2029c01f0b7e17042a18551012e2bdc0b080b1170a2aec5c28b8b1706014c3508a41027e01a20b0c54f171204ec5c3413f8ef218340f1412d97d60ef204bcb8b17061a8402981fb01b9017e26b8a81171d01762e08b8b0d5a007c2df85c10a86154402e805f00d217045c28b8b006a2bdc12780dc80d32e2c5c18053012e04fc15e8069057a02040c383ba80d301a45c18b8b13fa22bc4f58161025901a61e0845913ce27ac096806902c3051c0b041878cb222bc03a41618dd605820b8c3f917da0fda02fc05f02e20af401a8b8482e32e1402f805d003e17045c585430aa2088401a88af028e093c06e405f803e150c2a88b1303e9017600f85c10a8615440c38af700ba2c4c0c3405d83ea2e0c02f805d02e22e120fac45700fe0ef20b8cb8b049a05c20c3c05f00ba007c2e08b8b0aa2150c0fe801f0b7e17042a1855115fa07d403f8187170907d65c28b8300be01745c5824d10ce183407d81f513fa044c37589ea83eb07d41e082bd006907f65c2824d03fa07e2110c457078107f64338b8304ae061a0fac45917d607f404083ba830f115c1e183bd117600d20a1cb130069014e4338b84806b290c6178a48805700d417a8186803f014c00f85bf0b82169c2d985430a9e00ac17a8b8c82671a8450189e680b7279411b8142805700ac0c28b86805704cc1418b8503ea2e2c150886710c221ac5c1804f016204bc55d82a315ee2bf40158a4100ca016c47e81411172279c22c82208547093c06e42a197161dec07d80dc850701145c4813b170d050e486814682671ab45c540c584da07a202dc37308ae00d41984053803e17045c585b30a862e14029802b01ba1ab41274053880210140c7402b8f9e2e24108805303d900961418b88803f13942e08b8b003e009412b8b84804b2e2c040807f170604cc30b8b8480432e0c30b8142803f153c02d84f909d60eac1d7854f018a0084012801f02de2e22010c32d005600840b78b88818b0a84097405b87560ebc19b80c500b60214150cb89027a04ec5c3429f86f202fc234825e809f07a402781ec809b01345c64119800603dc08c8d3284df0edc5ff83b884430df40d7c5690771067e1378220822b3de41378114813b09bc04e410f833e06ba060c25b021d001e0cf825b0182001c76a410384b6040a083c19f0182041c718410984b6042210cc25b043102be0cf80ae814b067c05241b18182067c12d81b081ff067c06080fe823b03040cf81071c5503f60cf80c101f902b60cf80c1015903de0cf80c101ed000e0cf80c1000504160058104813f047404f41a3823a068a118cf790461088e7bc8222822f09bc08b411b84de3d4c08d429d9ef23df214dcf791efd0a665c1844d00450a5e0b48e1c852b016404242939c1e08bc708429186b200d419a428f9a921c3c6a3428d81621d3c0f8428b848a291a144cb8b04e90a1e45a8088850303040cf8db501f909fe198827d86aa0d5c5cd427b91fe27e44f342798c46182c05b42678142) (ReplayFast.packedGroup 6 0xa4403c8299048e055c09e896b029e0924042805080f30e3c0cf404b9596012c0a0838f0455012e56581f6800b012c5c188670d4200142e0877b01f60372028c35305dd00165c48587009606ec5c1805109122e3c24a86a110ce044c28e8abb0146063c0a5808901ea0014093808100920abc020406382c60872028c04b17061a844338113157603b402881bb0295014605d8b888097037428e80a30096302c2e085b30b7e2e243568587001208140318a1d00a2012417c818502ae08ec124813d024a0254042405182aa14745c48587019200a4132828306ae0d5416c8041047e022c15783d30ac6049409a81370f9e01440be40638a3a028c5c486ad0b0e032403180b9009a024c020807901020b140f08465042223f417840b98a3a2e242c380c900520d5c1aa835305b2010411f8563055e04d43f087df03f9025616281888097037428e80a317120bec13a86ad019208140258155143a0bdc046804905fa0a0c5898545028e02043e788af01b20562025cb8905f6124c24a82750d5a081405c800900c614740518b890d5a161c06484e111fa243c48682f1032a051c1aa8353010208fc0208165012a0f941ef804a85ef055424a8b890b0e0bdc0c542fd8a3a028c5c4858700520d5c1aa8353010208fc0208165055f0f941ef82ae85f70b5c5c442f982aa2e242c3819105ef049c048805685e314041ab8194817311a41c880b88193169c06442a18e8a290203cc35306b201e20fbc1f70542091a16cc08106c60842030cb91116e067403b814314aa01840a3418f8e9629fc0cd40a9831e18441ad82d880f301e4054404b80960aba177c2c503c10b8605782e31b6a36f2115c0b1048d052e1228a470456052a004c2f5001104c65c887cf0261002628e8009172225ac15e8b13006a07540eb87df0fc206640518241149a0682120cb89171e0b4c0ae82e103dd06860fe8240830306840c042cd829e01020dbc6ad0102010404a80dd04ea081c0db804a806302040188084853301cc0178070837306e4042427981ba09d411442618102072c14c42399722016c11c425181ba0b32116cabb148108a64338693040d06fe042812500860d4205cc0b9089a10fa0c6ca1d0d5a074209dc18d027506ce43080c480f308b41148084801300240a48b88806301e401841b184f201d20c7c24b009a00a209ac5870269056655d8a408097013402586fa825711940c740f58b0e0942064c5030361015606d80c904fd00263bd805501ea12245c78b890d5a09d4106800881eb03d45c4827481eb1dec5c480bb00aa1ab41068009857a00240a140a380860d64014400994f229ec55d8b130012285c5118159053a04ac05140098d5a25ac03180f5153a002202ac05503660af42448b8f02862e0c35088670376044c12241b380aa2e0c3508867057a14740dd811317122c4c55d8a49037e09840d9413b830a01c202ac44d061216fc09d80550aa6125405c8469087d04ee1c882bd16262aec5208b890162113418485bf02760bbc15c80b885df11a421f402f809200ba16ec469087d07660fc8c2b03b10b6e70c80f885b322dc48f419f860a07da078cb8d1d96071c16e40a1814203c2071cdfb01c502ce059819e849f093c76b42d78ad20df40bd40ed83262c4c076422780060342112ceed05ad073e2b4807f03d902a6113822504f9018647c8061015104260e78108819b03340844219839e086206bc0cd0431028605080d685af0b5c78840a5814a0b6a07cce3501f109fe6e882d88333165c5c4416583322e42089c113170505260a48b90820f05945c840ff820e2e22060c0ff0181048e6a48d4704fe048a08ec11d01810a8e03e80aa83531f840fe41a79c32069a083cdfb0545038e08380e282d72ae445b8a40822f05ac08040ff81fe05a40d440a7814e045a176c6b303f9026e6a48d470136048a175c2eb018109fe002827e8217042c7ce42eb85be06a20d6ceb5171a3b2c0e381ac85bb3b4c16e42e9971209ca173ce3301f10b967d2805f1f4d0b8e6e782d885c3092402f42dd9dd20b7204dc09b04fd07c611081f080af010402b808085bf05ac0d242879dd20b747864283971a0b141a9813882ef3c840bb41ff9c5e038a0fbc2cb03ed06662b98563033106460c88070836309ac22f81fe82eb05d40e381b0835b06b40d840e191fa2aba06fc0e101be0cba089c6130e12044a140cb8b0ef607e2133c1a304cd08ae45a82c2829f165c2c3814e837b383c1158e10835702640444191824e06420adc1ab02b502d66eb80b5050106c614181bc800f375c05a8287000d041e05a8dd7020d058e141816282eb02d46eb81b081ff02d46eb80fe823b02d46eb811c81fb02d46eb80fc815b02d40564003816a000a0b5cdd702d504166eb81048017375c0058de31bed02860ba80a082b705d40ad42dd85063bfa16dcdd71bc10b666eb8dde85af0a0c78042d58d422162133c175013e099a168c19300fe09ba167c07f04e108be55d877b154906de50b829c834f069c071417582ea2e220dac1b5036e0192115c22f0456021214bcb891bf6381c14b42cd844203ea164c1871f390b0e53e8a48858306a406041158412045215fca7d00690ade1fd8bc707f90ad6097837d07850ace13a8b8a856335246a3871f0e3a2e72157cb8d0a3a0bd40ef40f7971a147418481de8197))) (q (q (ReplayFast.packedGroup 6 0x79a047c1c71719023611382de80e31ab412c4069819609fc6da80d0808b22cc15f4001820a035c2e284f309fa13bc2d685b901ba2e245c5817d1706112403f8b8706f22e343bd807300d201340218049011e1f7c3f08045000222b41238071016204f4061818080d32e2c0be8b8300e6112403f8b8706f22e34234877b1582053407b816f019e06d41df83bd057a064c06182a10162091c046809700d1060609783bc82fb2e2c3bd80ba820b035c2e28b8b171a00145c340d781ae1dec5c58b87171209d2036c1690209000e6d18002802f11a400b82c500d905ce50b89f513e105966d1810e80a32e341798050820b37e416f4003800609fc6da8226819b041406640f99c3603e20abce1b03fd02960528df0820302946f9400b814a002a05ac0b50201043e05a81a481b702d46f740cb8196036a071c0cb021d000e00180da806b00d413d407980f2038a0a5c30902ad051600c814481b325dc06c407780ee2e42066c10d0296033206bcac111fa2a92063c457057609ba02ac0551c4a035c063817282832e246fd8169028101566d18055171209da02acd330006015405780a51be6059410c829682e737ec5c4800b02d207120b2c00b1be604320afc1fd155d037e06e8275040901d610a840701bd00d63a28035115a01d20accb8f03ea080a0abc5c5053d055611b804d01a905465678ab3155d053e7658b8d038e086a06acb8d08d203520a6cb8d05960c1c0ef4093802e024a0a5c29705cd0516009801b0075050e17a80a281a3032c06841419c0e387209fcb1305a103fe15280fe8273062c16b406d86f201b2028c46900a1036604580d8826f2aec0a2413595760532070cab901c104c60588a4481a722cc06982c3016209c2096c2370a3a0532044c245011222cc147412b8332161c0ee412790ce1dec16a411d82ba2e1a017cb910fbe00ba023cb910fc2011a08cc12f0101044e06e8275011d02de48780b6822308dc014407792d601da083c77b154903fe07781ab009503f63bd8b87056503d61be81d481db3e4c5298f94807300e4044402d86f200b2073c17302ce3cda072c7790495037e04582a2812b0b4c04a40d98032004c1c0812f02e1031e0528da3015d015e02b8b8a817b074c130407981fa01e2028c051171902ee1148b8a8147028c5c6403380662e2a04bc981012d02e60fd8b908153007400c804a812b16441fa406d825e0ada01ec90d121e1ac401e80951716051c036409597122e1c13a403d887a2e442b4803c80fb08dc555400980122e42037c0bd031501b610280dc80cf2e3409c8bb703c101967d58fe304cd015e5c2806703b218440a34045818e01d4156826d049500e63a5828a806703ec61d80e6805b01f420383bc80572aec5c2402782aa11a40e84021971a05540c48bb70271007e3bd8b848023098c2b4825a801f15a4027400d801a02c45c285c11716150c3a7800f170a17045c586ad01ba1dec07d400f8442095c0f4400d8b822e2c5c2800d04ae2e2c35680dd0ef603ea006c00f17062e340068b870a3a2e142e08b8b000a2e242a8854305ea020400f87cf03d6028c008401f97162e1c43386ad1712090a008c213025d003e5c285c117161dec2e08b8b0a862e1400681b30d5a081c06e400d970a17045c586ad001e00340088b8700562e3428e80950b822e2c2df818d170a1ab45c485470aa207440aa85430fc21f7c09f811908b200841de802d003e13ec013809107a6078c0384027971a2e2402080570396009a015c20501b900460088b870b822e2c0154027804e010c0af402b970a2e243bd827880232e342e08b8517161ab45c1802b001e154403f854308ae0ee40408059057a0bd42e08b8b171200342d385b315ee1f3c52085050022072c1348065171215442a3803301ca01b4037803900e201140f2406d803e01b4038406586620d5c032402b840a0372008c04f007e00ac018400f970a17045c58b87000a2e32006cc0b05720044006800f03222e3204ac5c117162e1457e89811306093404780dc805b101c01683bc81270aec15a403d820e2e22016c03d005a0fe2040c12d077501e6065810f1b7a0b8c07f406195762a9202ecdfb0239012e6e28dc7170e07040dc4047972225dc0cb402f97222cdc153400585ea00145c4877b04f100260a381d4800b00145c1802f008e2e44589896b03aa075c0cc87e10d5a1f7c02e80091712037413a8078801314740518b89000a2e445898009171e09040ae848d091600d412482e9115e051c04680710122010410b821301020a14092805102560652023c02f170600145c88b13001214742268b8904ea024c5c786ad12d604c40ea87df0fc2012c16282cb0532011c04a8b9112d61ab456589f900c204443bc80a8812b0a4404082cd01ba0f942798b83001211a421f877b09c2081c06f81f0809700145c8802f12d62e0c2268b8901262e3c0048095052200145c88b8f033a2cc45938199162625ac0ea87df0fc22e24234851d0ef6068402580f6812b00145c88b8908d2147445b8acb0282050c05180f700a202c45408081059a022c0df81510301024e246848b053100be002802f171202ec06e827500f32e444b580770fc21f7c0ce8b2716621ab43bd82390342081c50b8acf0539012e5678051036d00be0028b831722002428e8469089a00bc5c480730096) (ReplayFast.packedGroup 6 0x4405c8193170600145c2877b001e01fc0178b8706f2004c08c401582e608345ce4011970a2e1c5c4805c800f005c5c44005970e00145c28b890ef60184487890d011a037a002c0bb019e3d0c5c280070022014c5c680051b461dec00c80e1002a064c03f82f50035005678c8033171a001455d8f8303262e240b48de5015e02940a08dfb02ce01fc782877b1d96005400e80a9042603e41728e2505c20204173825500c60aac0c180a102c6073406e802504f2081c6998d1f04420a34523806b01da026c6da82c9018205d403280f102f900465c28033171a001400c8abb1f06064c5c481691bca368c05780a5028237ec003816700fe3c143bd8f431d963ad402a81c705ea033c172801b0152084c07c8e2505c2037408982e704aa081c008803f047a0aac11081fd02be0894079828d00e204f40b18287148e060c0e6809f01da01e408b401b971a048c0928085070203d4162802100b500665c2800700662e34002807f0ef6033c0638085002703e40278250800f2e14003800b80662e3422b82f500360064009851d0ef62e24045821500ea01ec08f810d015615ec2c7827d044600a401b80eb009a02dc018400797122e345c28005080e23f4019829302c204a404c807f1e0a368c0578de5014a002c7a18ecb0116085403a808700e201ec08f8d331e320a5c0038b8d170a026403f806f0b222e3c013805900922e14560877b0442098c00f807d00ae01040418088804f2e340378059009200cc01c81930289001e09980271a3e025405a80ad00da3e4c084814f00c6042c6fd8db50326043c0d380a102c6073408d810d015602442bd858f173638940b6800702ea023c02340398b222e3c56080990256004403980830071008e01183b88127007404940978066032a048c03303850206066814e801f003c5c8403180622e4203ec0ef172100360068148800300045c8407180e22e4203bc13f172101ce0698b9080df03645c8405780ae2e4202fc2cf1721016e02d8b9080a7014c5c8405993022e42024c983172101065798b90807f1f845c8403b96222e42008c7df1721003e00787df0fc200440748b8c802307f4117400f80ee003605d800f170a00cc00680bb00fe15a4058874500222e2c117890f121a0bb406281470501003e22b800d170a2aec01f8b1312d600cc2b480bb02d608b40e4819b057a00ec01f800d16262e1411680bb02d60af4019807f0ad2098c007805912222e3414882b480772e2c117877b026a2e245c68911121e01f41488201149a2e3c0208049028a00ec02f82c7023a025a02cc06101fa2e22024c033017601fc2b4804e808300345c2822f121e24340a380bb0d5a007a01fcb8d007e2e1c13a8b88807f2e2c006803f045e2e1201fcb8b0d5a01241be8033017601fc2b48911121e24340a38b8708ae020400f8041007e02140738b85171604b40514049971600cc00680bb00fe15a40278b850442007c11781790351010602c83bc801b2e2402080bb001a11242b48b8d061202ec1c8807305ba01bc0bd4023809e008a020cb8d017600340a1810705ae124c5c3828502a601fc28e804906fa161c048804102e2084c09780a2809304ec09c804902de115c08a80c90369041e5c28107171625dc50e877b17161ab45c3805b0225054e00684f505ad050e5c38107171600145c2408d828e2e42018cb8900660214018808d021a064c095815303ad036e06d8b8e82330464067cb8d0a3a050a02cc059019d05365868b90824325dc5c841158ad20df41de410b83ae02360cc810c800700cc6f28d3300060954046815680470ef4011803f0529023e143808e820f2e1c5c48274820b2e444c187e103b503a60028b86803f007c0c040e795762e1202aceb5038e015410d40d780e60562055c07f04d615bc0f640a181ae3b2a019c033170d011e073804680f701ec20b81210155027e78c816702ed02366998da3044e023469982df020a0592023c1150216061411a809f008e028206dcf9300f3042c7c1817f01d1011e06d81871f060532017cabb020e011c017890d02b501763bd8278800f01e402e8ebf000d027e7d8809e830f3ec40d141859f123e620c0c22104c607e20bac175171903be0778b8a82fb3e640738f8681772e145c1817d03021dec05d80dc83032e1c5c4827482fb2e245c38b8b04e9058e78c816703e5045678c8114822f3e540858f8301d1029e78c8167014d039e10580e6821b2e241248bd881f32e2413a40cb9bca2e246fd816901960b02077c7df0f0207e2036c0e31bca02946d18069052e37b45c2806d05b603bc0b080b481ab2e34290804906160352036cde5022e0b6c03680f881e303c478640659f5e0192074cfaf1f0e3e64032c10d00c900ce0198b8904b9020e0fe80e90105032e16f80cb02c9020e04181b082b707f4129409d9e6e02720a6c20f1f5904360c382328017002c086409f9fc6027a06dcfe302b5005e00e8016816b036c05a40d781ae2e3206dc06901b504f60b1821e80672e2413a8b850d5a00cc06e412388ae0aa2077c0ef054a048a07ac38101e903c675f80f082470a6c02541159e0a059c08a41058152048a013c6ad004d02365c28da301de0232019c77b0065035e12780d681ef2e246fd816905d5035e0e38224819f01fc0d740cb82c2012a061c521170d025e5c781ef1812)) (q (ReplayFast.packedGroup 4 0xc05d80050066001c5c2877b045e2aec01e8231121a277c004808d032601fc02f81ed017a049c06e4001971a00045c7800501860142003c00301760884131801f00fa00fc5c281fd045d000e5c38b89000a00045c7815d01762e342c880d501ad00060028b8d002e11a478c80111a3e038c5c18ecb1f0600641848b851b4600cc3bd800f157601a46f28f0502020a5c224807f02ce0de4003814b1c4a02041738063001623f400080e102a236d4059825f15aa03446998097171237ec0b48003014203c40f980a71e42040c0098193029a00ec03b802d0562005415e804b02ea010410480bf013a031406d8a530261004e022809b01fe05d4104809d01b605545308a5301ca041401a400b802e3c640028019170a003c7828167006637940088d1f1b4601a40718101171a2e0c0a58e250102018c14b82e7000e0c247c184691d963ad40e3823d044a07cc0818b871b6a033c06881bd002615b42b78b891bf60a1412a800b0556012c07980f7050e06b413980a71e42082413e809d00ce0b4c06d4013800a2e140078379006600445c1807f0ef604640094019800a00640c9801b121e24344ef8008803708bc5c24019806600640078b84803300140088b8300fe11341bc8019121e2434046801f004600f45c24019845e2e1200bc0330242) (q (ReplayFast.packedGroup 2 0x65c68b8700021dec5c24001800e00043568003008604940048111026e2e12000c6ad01762e2400580010066084c06e80f901f608840e7400b8ef62e12004c91100562a92001c0070176000c0424007800e00063568000800f2e1c5c485870219001635680008007000422b807f0ad2024a000c0011712) (ReplayFast.packedGroup 0 0x8b8717120a22000c005000600040068b8880072e2c5c38b8904e9)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240800400000404000800000000000001000a020008024100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240800400000404000800000000000001000a020008024100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240800400000404000800000000000001000a020008024100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 50, 53, 63, 77, 85, 87, 100, 159, 174, 182, 206, 219, 226, 229, 235, 250] 0x40008240800400000404000800000000000001000a020008024100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 31 ≠ false
    have hv : Q7.OrbitH7.ext p d 31 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 30) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
