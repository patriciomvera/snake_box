import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17aeee2a4)) (leaf 0x1ea2d452835)) (.fork (leaf 0xee17c2c857) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14224447889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ba3446684d)) (.fork (leaf 0xf61bc3582b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x107145) (leaf 0x1e634c59873)) (.fork (leaf 0x15629c51883) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045e8b1)) (.fork (leaf 0xc21742d855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x6704e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xb215c2a819) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x10d1c7)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2444688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc56831) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 57 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x188f0a2ac)) (leaf 0x1722d454839)) (.fork (leaf 0xee17c2b817) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x13a2644a893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x108159) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b62744d88b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e234467851)) (.fork (leaf 0xee1cc33857) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023f47c881)) (.fork (leaf 0x1da2b45588d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0xee19c31827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23bc738af)) (.fork (leaf 0x1c22844f899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2444788b) (leaf 0x131832))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x720dc1a833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x181efc2a8)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xbe15c29817) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23746689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1da1b43584d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13a2544681d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba354698c5)) (.fork (leaf 0x20220438841) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5582f) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b21e42c857) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2744d893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x110a1f)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b234464889)) (.fork (leaf 0xd619c31843) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3946686d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c457831) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2b7)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be33c6584f)) (.fork (leaf 0xde19c2782f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d22a453889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xc217c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15623445883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xde13c1780f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf617c2d81b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43a869) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x85)) (.fork (leaf 0x1da2c45688d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da374668cb)) (.fork (leaf 0xe21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4778ed)) (.fork (leaf 0x1822844e891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762dc598a3) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e6f52a6)) (leaf 0x17e2dc59837)) (.fork (leaf 0xb215c23817) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a631c61883)) (.fork (leaf 0xba16c2a81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x17a2844e88d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e636c698c3)) (.fork (leaf 0x2022043f841) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b21842c857) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023846f8d1)) (.fork (leaf 0x1b22644a889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1762b45582b) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d232463889)) (.fork (leaf 0x1021842e859) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1422741081d)) (.fork (leaf 0x1822c457891) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x18c7112ae)) (leaf 0x10e1b9)) (.fork (leaf 0x1ae15c23817) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2744c895) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x10e1c5)) (.fork (leaf 0xc217c2d857) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19226444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b627c4d893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e234466851)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023e460881)) (.fork (leaf 0x1622b45288d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3943a86d0ce19832c4504a)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c48821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15e27c4788b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba15426845)) (.fork (leaf 0x1762d459893) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 62 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 101 [102, 103, 109, 117, 69, 37] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x185703604)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ae15c29847) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a625c49883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc35867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x10f1a5) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca31461845)) (.fork (leaf 0xfa1742a84d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2744681d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1aa34c4a855)) (.fork (leaf 0x18622c41803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45782f) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xf21642a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a233c66851)) (.fork (leaf 0x108175) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b45582d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c23646a899)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622b448831) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x2bf)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be36c6789f)) (.fork (leaf 0x16e27c4b893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c428831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c54869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be35c69857)) (.fork (leaf 0x19626c45883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b616c2981b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d239c718c7)) (.fork (leaf 0x17a2744d895) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b635469853)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5602c)) (.fork (leaf 0x1da2b45282d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61bc3686b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1c22844e821) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62dc59893) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(start h 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1538f6)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ae17c2c857) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14224446889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da3446684d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19631461883)) (.fork (leaf 0xba16c2a84d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ba2844e895) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x7506a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722644b889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61ec39833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1762b4558a3) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a232463889)) (.fork (leaf 0x1021842f85d) (leaf 0xce595242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2744688b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1578fe)) (leaf 0x1722d44c839)) (.fork (leaf 0x1ae17c2b817) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca35462845)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2fc5788f) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b61742d853) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1762744d81b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc2b837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023e478881)) (.fork (leaf 0x1da2b45582d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b633c658c3)) (.fork (leaf 0xce18c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b23544c859)) (.fork (leaf 0x19e27c4888f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x184f022aa)) (leaf 0x1722dc5a839)) (.fork (leaf 0xee15c29847) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a625449883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca334628c3)) (.fork (leaf 0xc21742a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1aa34c62895)) (.fork (leaf 0x12622c41803) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5382f) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e2344678cd)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1622b4558a5) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d236464889)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744680d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b454831) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2bb)) (leaf 0x1762cc5589b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c436851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722a452889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe17c2d857) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee3646b897)) (.fork (leaf 0x15623c45883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13a2540e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf616c2981b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744d895) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e42c839) (leaf 0x12b826))) (.fork (.fork (leaf 0xde14427847) (leaf 0x87)) (.fork (leaf 0x17a2b45288d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3346588d)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4748b1)) (.fork (leaf 0x14227448821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e27c4780f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(start h 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1548f8)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a228448889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43582d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ba1742d84d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x17a2844e81d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235469895)) (.fork (leaf 0x2022043c841) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc558a7) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22844c889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d439835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b232462889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x122894))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2744888d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7a0d416825)) (.fork (leaf 0x1e22c457891) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2b3)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15229c52889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae324638c3)) (.fork (leaf 0xc217c2d81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f897) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b235c69857)) (.fork (leaf 0x11e23445883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf617c2d853) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x20238460881)) (.fork (leaf 0x17a2c45688d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a23346584d)) (.fork (leaf 0x1ce19c23827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844e899) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be36c6985b)) (.fork (leaf 0x13e23c4580f) (leaf 0x106605408))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xde19c27847)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(start h 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1568fc)) (leaf 0x1822e45a899)) (.fork (leaf 0x1ae15c29817) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21bc3582f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18624c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12222408809)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21642a819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b62744d893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c234467891)) (.fork (leaf 0xf21dc33837) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1dc34867) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1121ed)) (.fork (leaf 0x14227c4e821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13e2444788b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1622b41882d)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xb215c2a849) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x128820))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce33c63847)) (.fork (leaf 0xbe15c2781f) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23a472869)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc56891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045f8b9)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e635469893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x5d03a)) (.fork (leaf 0x1da2f45682d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a23346284d)) (.fork (leaf 0xf61b43582b) (leaf 0x12581a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15629451883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11018f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec59893) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x153876)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xbe1642b817) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3446688d)) (.fork (leaf 0xf61ac3182b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x109145) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc21742d81d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17a2844e895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635c69893)) (.fork (leaf 0x1021f43d875) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b21642b855) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x112a23)) (.fork (leaf 0x15e2b45588b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19231c62889)) (.fork (leaf 0x10aa13) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239454869)) (.fork (leaf 0x1be27c4781f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae15429843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 58 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15787e)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x10e1dd)) (.fork (leaf 0x16a2744a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de37c688cf)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ca33462845)) (.fork (leaf 0xfa1742681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15224444809) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214427849) (leaf 0x19222424809)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf617c2e85b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023f470881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4c821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23646a859)) (.fork (leaf 0x15e27c4888f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1722d41c835)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ae17c2b853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16625449883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1da1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21742a84d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2744a81d) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba35469855)) (.fork (leaf 0x20220430841) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b21642b819) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce39471863)) (.fork (leaf 0x13e2744d88b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ea1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x10f1ab) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d234464889)) (.fork (leaf 0xd619c31823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2b9)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de33c6588f)) (.fork (leaf 0x108a0f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17e2844f81f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be3646b857)) (.fork (leaf 0x19623445883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e43a859) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7)) (.fork (leaf 0x1da2c45682d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844e891) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15e27c4780f) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762dc59893) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(start h 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x154878)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1ae1642b847) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16228448889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1b43584d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a632c61883)) (.fork (leaf 0xba16c2681d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1422744681d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e636c69893)) (.fork (leaf 0x2022043e841) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xf21642b849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722844c889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1cc2a835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a232462889)) (.fork (leaf 0x1021842c851) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2744888d) (leaf 0x130830))) (.fork (.fork (leaf 0xb615429843) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c457831) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x18ff1862e)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19e324638c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d897) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c69897)) (.fork (leaf 0x1922a444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xda1341680d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b61742d81b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea394628a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233448851)) (.fork (leaf 0x106a0b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023c470881)) (.fork (leaf 0x1622b45282d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x10d1cb)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844e899) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbe15c27847)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15687c)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a626c49883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc3584f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1111a5) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1aa334648c5)) (.fork (leaf 0xba1542681d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1aa3144a855)) (.fork (leaf 0x14624c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x18620c21803)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45689d)) (.fork (leaf 0x1b21642a849) (leaf 0x11a804))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c64851)) (.fork (leaf 0xf21dc33857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce1bc34867) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x10e1ed)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23646a859)) (.fork (leaf 0x10e18d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c456831) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x63e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21642b855) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ae34c63857)) (.fork (leaf 0x1962ac45883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ba2744d895) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x5702e)) (.fork (leaf 0x1da2f45688d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da344668c5)) (.fork (leaf 0xf61b435863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14e29451883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746d89d)) (.fork (leaf 0x10d18f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1b235c2c857)) (.fork (leaf 0x1e62ec598a3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(finish h)⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17def42a6)) (leaf 0x1722dc53837)) (.fork (leaf 0xee1642b847) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a23344684d)) (.fork (leaf 0xe21b43584d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0xfa1742d855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422744a81d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e635c69893)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21642b819) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846f8d9)) (.fork (leaf 0x1422644a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1762b45588b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b232463889)) (.fork (leaf 0x1021842f821) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2744688b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae15429813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc54831) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x18bf102ae)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x10815d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15226444809) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf61742d81b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d2394628a5)) (.fork (leaf 0x17627c4d893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c234466851)) (.fork (leaf 0xee19c2b837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e470881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce19c31847) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844f891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x20230440841)) (.fork (leaf 0x1762d4598a3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 62 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1857032aa)) (leaf 0x1722dc54839)) (.fork (leaf 0xae14c23817) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba3546685d)) (.fork (leaf 0x16625c49883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x10616d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca354628c3)) (.fork (leaf 0xc21742681d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2744681d) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1aa34c62855)) (.fork (leaf 0x14622c41803) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12620c09803)) (.fork (leaf 0x1de2fc588af) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21642a819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233c66891)) (.fork (leaf 0x103175) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023f4768bd)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10a163) (leaf 0xd259d338))) (.fork (.fork (leaf 0x10413f) (leaf 0x1da3345686d)) (.fork (leaf 0x14227c4e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c456831) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2bd)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c434851) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22a452889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d239c64869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ee3646b857)) (.fork (leaf 0x19623c45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1541a815)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b635469893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x4f01e)) (.fork (leaf 0x17a2b45282d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3346584d)) (.fork (leaf 0x107169) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844e821) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(start h 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1816fb2a8)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1ae1642b817) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a22c448889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744a88d) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235469855)) (.fork (leaf 0x20220438861) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21642b819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21d42a835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x10ea1b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d232462889)) (.fork (leaf 0xe61ac33863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2b5)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2744a815) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e32c6384f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ce324638c3)) (.fork (leaf 0xc217c2b84f) (leaf 0x120810))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e2844f88f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x13623445883) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1b617c2d853) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43b839) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1422744c821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be36c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xee19c2b847)) (.fork (leaf 0x1e62d459893) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 2 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1887092ac)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xbe15c23817) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be344678c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1762744d88b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c234467851)) (.fork (leaf 0xf21dc2b837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e3346584b)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844f899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b235464859)) (.fork (leaf 0x15e2444788b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1101b1) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf21642b855) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1be17c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be35c63857)) (.fork (leaf 0x13a2444688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee15c1b817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045f8a1)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3a473867)) (.fork (leaf 0x17a2744d81d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61cc3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6604c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da374688cd)) (.fork (leaf 0xf61bc35863) (leaf 0x12589a))) (.fork (.fork (leaf 0x105145) (leaf 0x1e638c698b3)) (.fork (leaf 0x16629451883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12223c46889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf61cc35863)) (.fork (leaf 0x1ea2f45a835) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x287c5c1835b878211fa1accc2116fe1c2c0ac88d9112a244212ac30704a90d464c48158868f0e445c043418fea2e1a19cc9870cb61ff430f433384aa2e1a197c549170d0cb650386630d3d0cae5bd817b0a4a079a17fc34505fd0ca60b78286864f110421e815a864b2bac191c1ed16f50c860048ae5166a2d7a18fcb87162a2cb418c431d90360c1218dc947187a252a18ccb0b170d0c1e52c8a5b02b10c164ab895102bd0c0e59c8b86860328945198b9285ff0cf40ab42fd97c6200a17dc94917010be61e683cb02ad0bbe1cb839d02b50bae815903a83eb07d474042e983ea39fa173c1f51cf90b960fa8e7a85c707d473c418f831e364216fc18f1b1d0b760c78d8c85b7063c6c542d9831e36220d6c1ad1b050b5e0d68d7e85ab06b46be42d3835a35ea168c1ad1af107460e88d5e859b07446ae42cb83a2356a164c1d11ab10b0e0e88d56857b002c6a742b383ba33e2154c1dd19ed0a860ee8cf485370774679429583b633aa144c1b719a909a60db8cd283ab0754661426383aa33020ebc1d71969078e0eb8cb2832b32940f18195192d09760f18c9284af2dd445f4255967222ec54b423187ae055a115cb810a4608a618b8388843b1b943738b92842b227455488d684273a6474d8211917a0c645c041f59cea000473b41e783d22dea0f0cb7f06d2015c1b841d99996333404dc09b1705074e66d80af19b907466a9817f1aa906b66ba8d7702fb05f45bd4193831e36cc6da8da11b4636746c78d811ad606466b08bcf1ac5063e6c281831b0d06363328b7c81f334fc69e8bc91a25002e0058d391a4d002e0f380f903ba33ec0ed8ced03b233640ea8cc90322063c0c981ad03a206340059039206e3162005c00b18cd06360c68c7483a3074463f41ad835a32320c9c1931939063e0c78cac8323074c65d40f983ba076c0db81d503ae343c6888cff19f233a46758cdd19aa330c65a81e1032a064464a8c971922321407c8c8283c3329465081e083cf07740ed81b71a46349468981e51a1633e46758cd319962ed466641e59a2633f45e28cfe83c7078c64081691905078e0c88c8483c31ad45bb41dd99de060467841db836e076466b41b783b607740db81950322329c6548ca1192a325c6488c8501ee320a0eec1d7196d076e0ea8cc483b307640eb81d3197107660ea8cc683af32bc0018cb083ab32f40b58cbe83a7063c0db8caa831f064c0c78c9a832706b40c98c8a835b07440d68c7c83a307440e99037206a315a0e9c00b18c907460c68c72836f063c0ca8c98831f064c0c78c88832706b40c98c7a835b06b40db9035206631520dbc00b18c506b60c68c70832b063c0c88c86831f064c0c78c788327064c0ca90332062314a0cac00b18c1064e0c68c6e8323063c63b8191032640bc8168c4e8327002c62e4191831a31aa0c7c18f032240c48178c508323002c62f418f98da06365b98c6880172dbc62d40098012301c005418b8012301400541898012300c005418780123004005418580122ff4005400780122f9c0054005800a2e8c0034183800a2e840034181800a2e7c0034003800a2e74003400180022e6c001417f80022e64001416b80022e5c001416980022e54001415f96ea2dc45c7415b96e62dbc5c6415996e22dd45c5415796de2dcc5c4415580162db4004415380162dac004415180162da4004414f80162d9c004414d80162d94004414180162d8c004413d80162d84004413b96ba002a09ccb53001504de5a5800a826b2d240054133968e002a098caf1001504be4698006825b233c003412b910e000a094c87f0015049e43e800a824b1cec00341238e72001a090c737000d047e39a8006823b1cc4003411b8e5e001a08cc72d000d045e3808002822b1bf400141138c9e001a088c64b000d043e3238006821b1914003410b8c86001a084c641000d041e30a8002820b182400341038c06001a080c5ff000d03fe2dd800281fb16d400140fb8b62000a07cc5af000503de2d6800281e7001c2d5800481e3001c2d4800481df001c2d3800481db001c2d1800481d3000c2cf800081cf000c2ce800081cb000c2cd800081c7000c2cc800081bf000c2cb800081bb000c2ca800081b700242c9800a81af00242c8800a81ab00242c7800a81a7161c00440cd8b0a0022065c575001103262b78008818f15b400440c38a6e0022060c535001102fe2658008817b0cbc00240bb865a001205cc32b000902de1948004816b0c9c00240b386460012058c321000902b618f800481530b9400040a785c60002051c2df0011028616d8008813b0654002409983220012046c18f000902260c680048107062c0024081830e001203fc185000901f60c1800480f7056c000407982b2000203bc157000101d60aa800080e7054c000407181860012037c0bf000901b605e800480d702ec002406981720012032c0b70009018e05a800480c302cc002405d8162001202dc0810009015e03d800480ab01e4002405380ee0012027c075000900be0398004805b01c4002402b80de0012014c02b0001009e0148000804b009c0004023804a0002010c0230001007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d00560028017000d004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0xb947518f131d1e3ac47948ea11d7e3cf47578ed11ea63af47738ecd1dfa3b8c7888ef91e4a3c3c79c8f211e9e3cd47b38f4b1ee63d8c7bf8f711f163df47cb8f891f2a3ea47da83cd15922b543ae875707b610ac2278b9284832de45bf8b7d084e1b6c36c810f0caa214c5bd883d0ffa0f8c46c83d10afa09045218c11067209c40f783d50a4a14742978307116e0bec182844d15aa112c204433991b22dec5bc81f306460e1c195817d0a5e0c1c45b8a9d05f62a5c182842b15aa048a120cb7916fe2df44298655107a0f8c46c83d10ffa109c36d86d9021e02bc5bd86c7048209c40f783d50a4a14742978307116e2534182844915aa112c1ed424196f62de45bf81f306460e1c120832b02fa14bc56a83388487064c01a8b79006e2dfc01c8033004e008c121444f94f22c2409bc1370e790f367f8901316fe2de41e681231f763f0c7e78fdb1fca3fbc7fb90012012095480b902120520bac813901f202a10448038fff1fe63fb47f18fd91f963efc7d88f9b1f451136091811b1539112e215811d823a2a82224c11b06710f6e21386db0db210541ed433985120ce41f883ef0246057a20fcb7d0cc620f220ccb810a560e320c9c03716fe00d45bc8acf0325095612a90108823095480743db88121062120cb7d16f607cc191832b02fa14bc1ed419388922ddc0c9803700ae00e401380210482100c20f8411088e2e12224cb870afe2e12223cb7b16fe0fa45be886710ea111c5088a1f143a2e0c1fd83f9149a2c84451841714ed111e1448b8308c6228c1fd4417954e2a945c943e790ee2df2120cb7b16ee111412080af006e015c01c8027004205a41f68417083e2e141f48b7d0caa20f41f383e2888b291425f8b80885f195c350442b966a2cb45c9412f96fe04b4097890e885326241f1442790a619543504421926624a4489441990a6195420a86a1021e1b6436d815f172622c45968ab31541105e33c86830d99105659a887516bd10262048b9307be2ad454f440987de2a5c55a8b3517250ffe7fd85531ff90ce619c8b7e8247048c5bc43f1916204b41f7ca99189a2a721f6c67b0d0a1b3208dc11b16f10fae328861e848309045c24123824604843bf424196f62ddc0c9803516f200dc5bf803300ae015401c8025004e008400181690806107c20883e9148a15fc5be8b8710a619541c882410d4e287c50e81f306460e1c36c86d517060fe40be8bd30a5e0fec1ed86af07ca0de452688a3164222c4537870f02bd0fa65c0852b071d0f9e144889516fd0f760af830511b2223c48a438796f614ac1914339924224b4489428996fe2444620890e84ab402c0c4900c84870dd41ae83908327064c04d8b7702d2008401280330072015401a803716fe2df4120cb7910a619541c886a7143a1b6436a824110ee2de441e83e3170a2dec5e883d503de2e04292852f148a23641ed88b7129a23fc08d830484832e1c2bf8b848237046408d877e83272df41f383e920262ddc5228f77006600d45bc8853013600e432a86a70db239a401b8b7f06ea11b47828391143e3da478c8b8314223e0c36a8a1d1eae392c72c80d300aa372c0128d9300a634f415e81d1004633f40108c9f032a075c0ea8289052a0acc6858d131a3e07646688ce70552341c68d8d371a960b346b981ad031e367c648825d1946078c1318ccf19c60a846818d171a66351c1658d710326368416b82df1b3a36bc6e48ddd1a4e34b46a182c91ada0b5416e8d9b1b56371c6ec8df503a6337c14d8d011a2a34ac6a082c31ad20b4c16d8d991b4e370c6ea8df11c1202bc76180571dde00647538003004e3ad40b48b7b1b7207cc1918dbd02fa2f4c1c38dd11f563b646f68213064a381470e82551e5a108420184a91e8238d41ed886b10ea1abc705837904ce096c70b88b11bc2387c7198e2d02be379c7228e411c02395c72a8e131cca398c7148e731ce238f40fa82e91ca63a5c7308ea51cde3acc1738ec11d263b547518eeb1d623c0475f8f131da23ca47738f3d1dfa3d4c7888f651e4a3dcc79c8f7f1e9e3e2c7b08f711efa3e247cc8b851f8e14742bd84ff1f1a3e547d48fb507ca15fc7f88e4b1b422de47f38e1f1e82400c7ef82131cd240747c18e5920460f346e58bb71ff609040c4857707022e4c55c83dc8483402c5c882e10482090c6b08df71aca37ec1688e0f05b238946cb8e391b4a393c6dd8e5f1b9e39b46f282e51bf23a3c7068ea11c463abc71b8ebd1c9a3b3472e8ee31cd63be41718f0f1d163c8474f8f351d5a3d2c75d8f5d1d923dbc76f8f7b1dea3e1c7858f931e3a3e947988fb11e8e3f147ac8fcf1eda3f6c7bc8fe51f0a3fbc7c88ff71f4240047d690091f820ce21f4cb870afe2e121f3c4b317010f9647888ff128d0f8e3fe87fb02b10f860b4800d0c3e0c1c58143df965a2a041c08b9315920f763e98af687b720ec41e87450ffa056418388d9116e2a5c4a68b35165a0e0212ac169001a09521c1c98707050f565bd81ef0a562e121e8cb7f12aa2b2448943cd9fa62b5c7ea439190a6195434f438b940e0d721c1c98502b107ce0f98b7a823f044408f815e8703254c4aa8b9286ff1a7c60d869c867340447e590171fb240847f190291fda0bac7f990271ffe407c803900f20290a6670f82991c41095619c825486f32e044a28c4112850dd6429832c86bb) (ReplayFast.packedGroup 6 0xbcc1fe41ed96fe238c50385c7122107a65bd81e900fe07b2240c15f0302056a236cb7f140e2dfc2e888e1122111ae314880288c7194c2e285bc877b0ef422fc95916fd1146227881d0701087e10f8b90889f207c4118304889b0efc1da815a88932dfc02283bf06d505ce2b3817303a7074c1e9c0a502b505ce0b9827084630f4c11844478f062de2215c74916f91026590854d170d10065bb86cb02160fc636b815e87df0884111815687cf215c15f8b7887cb141c2858b9087c32edc12843df96f206741eecb7902ca07dc0e343db851a0594129437f8a9e0a44127435d844602121a8c28d0442058412943398a1214345c8432597020e4c2228b76854725944b5815e82172ddc365810b0d8d0a56177836a84e30a3414241d384fa0a0c0408137851e056a091c6f10de62e4a08ecaab154e2a94554815f0dd61bb45c941099f722ab47dd4107849a2ecc12840cd944e28dc5c940579c3e0a8c71040538fae1f6c5c9403996f62e0420c852b070e0e240f480b1006f01fc0ad403593160d42019cb7d0e8a1fec41c402380462e1c2bf8b84804f23840ac4025a00615a48024023970a074c5bd8b7700a600d45bc803716fe00cc02b80550072000c00b8025004e0084011816908322df4429865504e20a54192812315922b540668b7f15aa2b2446c8a59116e041c503835c820f109c228811d08bd03361f1883d10720f9c43388750eae1d743a281f3064604240ac817d019a14741c884270c42041c36d86b10d5e11445c9848707b60de42bf844f02bd048e5bf8b7916f610645be885304e20c9414a865502462de44298b7f14b222dc22683dd0daa109c503835c82470f8c41e883907ce1d140f9815902fa04241c884270512188435886af07e2057c5c1837902460f0410888bb085a15a45268a9e8213281c1ae40d38a461122029c021004a0154019803516f22ddc5be8853006e2dfc32a82951702014c5c28271064a034c2228415007205a45bd857f15aa000c00b810907ce219c0f9832302fa14741f783e310721d5c3ae874502b204dc083837f0d4e1abc1f2413782d22b54222886707de0f8c5648339026e2e0456a8ac9142223fc47883df081229e44a64137884e1b6c2288b9316122ad409b433982d22b54222886707de0f8c5c0865515920ce4508842b170228441f284870d6e057c31083e08673214c222837f084e1884357833882132e045be865510a611140b4800f107a0f8c08488d914b222dc4a688fb060a223457d811c87df2e0446c8a59116e11aa08ec11d152d064e5be886b0fea20f208dc8531071014e24b803516f2014c4298b7c80a72ddc2408033006e015401a802500a6008401c819300ae009c0b4812302362dfc222846d08c62dec0698b7904e22df45c28655091e15ec192841507de084445b83e3095220f41f38867064614741ef828906fe026c2238b83080210fc5c8828b05060b8411788a307e9125e2598b8087bf0fbc5088a1d07be293454f432596f60c94297849197a207ba240c033006e00d45bc80550072000c012802102d212044298b7c890312045bc448f8caa21ac3fa883c891b195441e4481888a2dfc1388b7d0caa0a5424084270daa057c1ee88b107c620f41f386af064a0de2240cb7d0caa2dfc5088a1d09020f8c41e883907ce219c43a874503e60c940ac817d090e057c36a86210d4d121e45883ef155e2acc5c944818caa2dfc22288d914b222dc1ee810907ce219c43a81f3064a05f4235c94d07de2a5c099838082131b5422286a702110f761ee8b7e88cf0e0c5814465860a244a1c6c38d170111866e88de68527387c1498e2088bf2dfc36a845102be0c144588917025a2a82228c6d90db610aa225ca3913e9112618b839488433044368441196f607cc5e9832287ff2a6c61e8a9e87ab1d141e8c70b0e090f3659c830715350426084810f0d990e2e7f381871fd10ce60af88b109660de214acb7b052a2f440f7852b17090a561c38b8484ef3d042218f4284e32dec0bd81ef0a4a2e12097cb7f0aa62934387815f025e227453b42679e263ca212dcf81030a3e0a121d007082109062108b7e83a72dec0c98057004e00840e984191709074e5c280551b9600d46d080251b26014c69e82bd03a200cc689802319fa076413482950566342c68f8021193e06540eb81d519a2339c1548d071a3634dc6a582cd1ae606b40c78d9f1b6600e4648825d1946078c1318ccf19c60a846818d171a66351c1658d7105ae0b7c6ce8daf1b9237746dc8dc51bb237d40b48003004e015c01b819316f62ddc0e98cdf0536340468a8d2f1a860b246b682d505ba366c6d58dc11baa37c47048f7516f23b0c5bf8eef1d6a0064753801716fa38d442986551c96090c1c58f6b084e043c36c86db1cd23e0c12086b10d5e0f9c43588751a4e39640f98323070e382c8128d2b0af615fc2be817d02f6096c13b84ff0a3a14bc76c837904ce386c6a0901b1f56387c8018f8d1f8e3f9c7ef88bb117a22c46f082c3042622dc7188f2d02be37ac6b483e31c8a381416988391cae385c16d87451cca38b46cc81591ce639046d38623020e2e0c78c81f51caa36f46fb8f0707820ffc7318dd11bfe10dc7388de71c26110c1748dfb1c523d0c74b8e0f1c7a3a947128e531d6638e47308ec11c9e39bc76a8e5f05ce3bac7368e931e02))) (q (ReplayFast.packedGroup 6 0x3bb4781458f85ba3b520face4503e9163672381f48b17387471845899c3638c22c3ce1d1c6516166f98e068017002c6ef42df8016377216bcd2d0585065616b81951a090b5e6808d188567404c15942cda026405a0eac1d51b8d09760ea8dc4801707540058dc883af09746d541d58b0a0b3416f82d703ae07546b8458584ba36c22c1c25d1b590ace80a82b284ab402412a44a79fee129a26bcff309ad0e2e7e8838a8b033f3c1c544979f9a125a257cfcb092d0ba67b982e885cf3dc4173425b9ede096c2578f7a84b7096c7c345779e8a15d679785739e3615c6784856f9de6131676e84b784263b1a16ece9505b90b6e74882da85ab3a3416a44b19d120b4a109c2e3096212dc74382131d3912de25b8eaa896312c475c41f59cae07d2164ce5505910a6e729829a8973393c13142e38ada0b8c25c8e4d098a397225cc4b91cd515b671b856b9c461596706855d9bf2156e6f284bd9b9e0b666dd82d1834a3692161cd4303c5069625681a505b20b446b28d41058506960d28d96895b34ac252cd011a29076664881d885d7323c0ec42b385d60acc252902085670acc81442eb85d612b4252901e895b0acc813438b87163f942568fda87170e2c7f74497892e3f8c2568fd8892f0e2c7f642e985d212bc7bf42e984b63e2a173c2e7095e3df2173c25b1f110b9617284af1ef10b9612d8f8485bb0b7417282131d490b9625b8eb285bb12c476042db85b60b741098ea285bb12dc75842db89623afa16ac2d505b6084c75042db896e3aba16ac4b11d790b4e16982d504263a7a16ac4b71d590b4e2588eba83eb07d416984c51cc90b4e25c8e7285930ba416484c51cc50b2625c8e7085370b9c14d84c51cc10a6e25c8e6e84c70b9413184c51cbd098e25c8e6c84bb097416e81d71ad60b5212ec1a51b35078e0f182db05a60b246b341e3834a36620ecc29b092e076413181e304ba12f2246cfdd071e3f7a222c44516ed118e0f2848c82bb05fc0d3817502b9105600088e5116e22321f0c28d02ca0f841ed43d182d2118a1aec17f07a109c60b5835c824705bc138411d954a2a9c091811c87db05ac1f5421587da2dda004c00908290716002821483872de40e18bcd0389156641d8b7c818b06040624007800e220a2abc78916f10fd61fa8b828aab0004446418983122d322a9c9431701153641e8b7c8a9320e45be4321946e0c82176c00105d906160c28a4a8a8724645bf4541922e2dfa18dc31b170114ee4a68b808a7325145c0453782fe05721f9c3f317050fde1fb8b8287f30fe45c143fd87fa2e0a266c18509990fee1fd8b82810b05ac042436986d22dfa018c169006107be0f78b7a86cf0d9c5bf4331800a0cc20cbc183032d061e0c3853a83d707ac5bd41c983922de229ac1c316f106fe0df8b788a6707145bc41c7838e2de2282c50517090b8600382e086e30dc45bf436f86de2dfa1b5c36b16fd14be3c08b788a5b24445bf418b83162d62293c91516fd0e4e1c98b8087130e245c0452196162e1a28fcb03170d146e41f8b7c8a332c345c3451796122e1a28acb05170d14363668b768a0705ac30f45018da22dda27fc6c716ed13de3678b7689eb1b245bb44ed8d962dda165c83b16f90a8641b8b7c80972b3c2048a6e8093012c0248b7f0bae2de20ebc2cb0542351c07c8d3d1a7e352436e8d291a5a345c0eb8cfd031a33fa150c2a11a4d13ae5be8853006513a62198327087e10ec103820b172107060e08b7889cb2dec0d3817503cd109e2e8842689c32dec0b781f703e5137e5c28bf50a0912f625e8ca285430a8469844a7894e400226bc4a71ffd07660ec8cce892f125c66f44d596fe011402d836a899f244c5bf439f9dde0e7c77844cb9c3e205471044c9946a2dda263cb7f06d202d41b544c59cb6079472c44c39c5a38bc70f8e211c262f9470544c19dde2564778436d86da2dfa25fc84b10710e3e2968aeb17010af62fa8b7683e307c45bd42a98ace09f2134c28b050907965be887716ed077631f86c683b7059c08341d188b62e0a0dbc38f170106b60b485bc82cf059c38a8b78832310fc21d8b90831f3bbc1d78ef08017064425f818f035a07546b981d1055209a400581b703b607746a78d5103ca0af467f8d3f0cea333215eccd319d60af467f8d3f19ba1aac5bb42bd99f2339467b8d0d1a3e349c69a426984d2341c15e80f91a350aa615e80f90552347c69b800b1aa112fe0d28d9e832336d46d984bf1b4206446d144bf83aa35bc16b82df059b06946ce41d5859a12fc1508d3703aa0aa469044bf9a9a0a846988d268543075468e8d1b03ca075e0ca8d0283ab06541348d08832b0a8425f84c103aa075c25e81948983076466844bf892e338225ec4bd16ee327c2fa8ca0897b2e045bd8ca100ce327a25cce67000e39a225bcea7000a3aa2258ceb509623ad41a18eb689632dfc2588eb5069e3ada258cb8111be3ada257cb771eea11147bb44ad895a3f545688fd2895b2dfc2568fd315a63f52256cb791fa6144c7ea44a79ffa10247fd44a5a036062c80e42b3a046002481242a984d23434159849703b633a2134c2a9094a076413444a5892e33920d2cd93034a364c5be87491b2906965bc8d95034a2e12251c095170512860b881f703e1125e66d80af19b9123e7748efd1dfe3bbc7788ee317ee3b62243cb830786) (q (ReplayFast.packedGroup 6 0x123432481d904263b9216ac64905a912f624681d9097a38fa16dc64905b5163e324858e84bb123412e46ed891a075a0d2c1d9091a06920eac48d03a9098e246864903b2098a2bbc1d9091a19242bb456f891a07642b744ad891a076425642e383b2192424682e285a70764246864905a63c2a2aec1d9091a157225fc48d03b212fa2c2c1d9091a12f471c42d9891a076416c42d1891a076416842c3891a076416140f9891a076407c44a7891a07642538e148b03002c2c242eb85d616021c5c2eb0715125e1758496895f0bac25745a58c9a16922d1c64d0b450b9e34882e685d31a447b382e88dd719347c946e78c9a3e5232dc65b0cbe0562372ca1d03151b860bc85368dbf070402a81c68db70a4c71646d9904a20840af455782be17f44588a9c888f2de42ab8c21088d1b460f58bdb03e50ed677783b51de11b3e5c387f5167a147a366cd3f0dba34f20f1cb831e3209dc0f143ff8bfa29341ff46cb82ce1c4c12946c996fa1fd45be819310d630ac41b46c7949a17f453a46c582123efa24fcfb9093e3eea361c1d9091a0b646dc46c187320e6c5c846bf91ce1af651889f48bbb0bbc18683928b8317742e081ac8d772e14287819d0a091ad6048828f04a51ace0bd81f08d632df4165851b0cd60f8a355cedb17023bf477f869d873e3b8c7618ecc86b712241ad469b84aa135c121868e8d33236446e81588d1b12cc1e0842c85bf055c0b182528017123416f86991b6e1a4c346800a8d330974005469383fe3682326cf8d14a63e3a246cd6102ce358a175c48d1709076632681d90ba60baa326cb790c9a07642ea82ea8c9b2dfc175804d03b11926324864d16fd1a467b5849d1ed11a3e80c82b28d1b075c0ea449f95862b040af4495892a127c5c8468b80be2ddc51c8b808d1322545374687862e12cc21b46698cd219b40ac46438dae17343218c130d411a1636c86db17251a0e5bb815f0bca1002340cb770daa18d4286402380460144018431386260bb224ecb83143e12745bf467f807e00c233ec6e10dbe2e4a33dcb7f060a057c44e8542829305242a14679874a056a043c09f010d19de7d68fbc841b372c1068dcc8ceb36e42ad41e39e42065679a8f4a81f3065407c81e28ce3051417046659df219867668ee28cbb372c3ea8dcc8cb317ac1e841ff9b9607fc6e644539e82114c7a1465182d2055a327cdf71bfd193674188a31d0905266068540828734fc69e81430292056a325cf391e9d021e04380848c933a0c17b8e848c8f017c0cd41d183a2056a322cdff1c250486537812114ed14b62808c1909d9041629681050a85190e2e686d70d4919065bb86d50c6e143231ecb7f0ba22b3c296411f8dae047a31dc8fd120a29da31cc96112be2e4a319c6d50c521a8a303c5fd0c0d18c62878b790e262b4c53a426b84ca09ac0f3462f819e03440ab42f785ee2e0a2a9c38f0a56154a316c899082918ae5bf850f008e0da2313c28117a20a0a312c5ef03e118865bc84c70bae14d230fc7fd0c1e18341f1461d854230ac2a6461b8c6a1b5436946198b8e06b203ac08b07de055c03a824a87cf0f9c2a64617851a05bc2f946158342055a309c0af09fd184644888ab0aa9183e3a3874502b118362e481ac87af055c1f7819882ef05dc29b408b87ae033c045419982c6066429b460b851e0294140460983060c9a086c10d022214321aec74506b9181e53b8a75113a1c440af412d94ea04b45374605949e29440ac4603912a1552300c5630ad2147a100c201040e0c9a2ffc15707de05722fecaa91556057a2fdc19d16f210ac08d45f983ca15322fbcb7903f601140e145f5976e0fea2f9c285177e0a1a248cb7b09220c8a2f8c54b081214522e5c33f01a2172a2f7c2c7059e2e422f4c867108e15622f3c2f305d9066e01d80d1033600c22f1c31505d9177e43388450a99176e0fb81fb064d17660cf82a0858b0b142a641bf837e2f5c0e045d783ee07ec0ad42719212242c537408b8156022c13845cf857e064a2e5c03d035200c22e1c6670a0516f61a9835502ad16ee52a8a5702b116e652a88b50aa916de2db849d170516de5048b7e8b6b3d3c7a882771e6a3c5c79042e59f223db417245b39e8e3d622d8cf1d1e6d16be78e8f308b5b3bd4785457784263b7a2bacec91dbd12e67648ee4896312e425845739c4a38e22b8ce251c7d15be2538e0e8adb37ec707456b9bf6385216cc2d91bcd06960d28dc28acb369c6e1455d834a36f22adcda71b79131625b85771eb512de17185751e910b8e17185731e650b8e17185711e3d0b8e169856f1e190b4e13184c51ded098e10984b71dc1084e109826305a60b8c745421384263b2a131c4bf04c615b472844bf897a15ac71d44bd895a159471344ad894e157470844a7894e156c6fe44a785b212f46f442d985a20b646e942d1834a0b446df41a5858606946d4448196fa06740d584bf16f10ed61df895b12c60ed424043eb930e188c0b587ef0c760faa1eac17f14ae1fec1ea44a5969e22a216bcb4f15b506560ca82d683c7065469681e3095a3512161c19505861294697438b8716129a2c0c581094d16ae7db8fc48b533edc7e145a79f6a3f0a2d2cf971f51168e7cb8fa68b433d94174459f9e7e3d522cecf3d1ea9166e79f8f528b333cf47a945979e263caa2caceeb1e01164e7768f008b23) (ReplayFast.packedGroup 6 0xa5602282948f971ce47d8474991ca239c0ac461589361d22021c49b0085068e0d186148f930f843e345d38ae612c2026c5d3009a2de2021c04306e51f1e09b815b012a094a3e2caa90e491f0e21a8bbf086d0a7670f829d1c411f066fb82931bfe1aaa3dfc2bb0d691ef65fa847e8f7705940e5455582b21d2c2aa47b9970214ac1a583888f6f1ed45bb8d270d9a0b42143c137050d0b0e16187b599fa063467f479d9c02384c3ce47b38dd63b9a216c157015610b23d8c7e70fd20562153c2ef054e1b02161c2c301f21b3469445c796fe171c4718a070a811ebe31f89c089772e0418584bb07251bc60b38a6e8093012402385408c933bbc2268ef0896f0a6c7148e3c891b3bbc3788ef087fb02640ad425b83c61d5a036c3f500da0ff20ecc78f04b6123432481d9096e3d7a14dc78f05350b763c782dc89631e3c25842c98f1e0b222c6c78f0b1907d63c781f484c71e3c13145778f1e15da169c78f05a51eb658886848f572e0c0ad832705ea0fea3d4c657140e27d23d3c56707930294218427989362e0a096c3c9170504963c2812d024a057a139c27904e6079a3d2c17b09dd123e774848e8f472e1c4c0851e8c9f38b426184cb0c9d1e866e587d91b991e7e77789631de11e761498e288f3729b4288c51115a22dfa3ccca9718922a623cbceef1de2063c33c479583ca13fa3c9c00502bd0fa65c082ef07d10a46148828b17210a8e77782a31de11e461ec851e8f1f392c15f8e4883ab07546dc8dc08f1b3c1c1ec8f048f1729b43c4cc4914dd1ba620483f88dc71b8c374815e8f0f19545bb453d881214f429046e18442134c3704309812e0aec125c24b17c2092205ec0ad01660fea05cc0bd01720fea176c30905d91e165388c3914e919ae333866b02b11d760fe81f917211b160ad8137012a01a603486c50eba03123c1c86b0caa14323c0c655108517b62f685eb07111dfe2f685eb07191d9e7de84968dcf09445db82528407080c10583268b172e0c1fd8bb707f9161e2c585871c3e388470b8be51c15043e58f8a6e80271a84087869e801f003c0098231062212cc21646259dde3bc41cf896916fd16965c181911722153c1fb45a396f610fc21d85db0c490ba617485a485ab0ba42d1429b85360b5212ec25d1bb107560ea8dda8b4b1b9c2d244c58dce3e92172c25b1e8e3d7a16ec2e50c92076424684c485b70b6c32482dd1dad1cae16d8ed28dd70b6c768425b84b61baa173cf6305cd0afe15f886116f100e639580388e5b03b43b3469181ce1a4203bc4090e5901ce03b80728efb12cc19a847e8c5b293c31645df8bbe2df22dcc9850b7117a62f48b7c8ed70d243b542bd867a134415e46f192b611344b186f08e37262438d417789a605da368c6d116f5187630e8b7c8ef30bdc5b888a68acb160c2b2477787821a1a3b9cb390a311dc659e85168edf134426981568edb1fac28a476b89a20c4a3b4cf6105cd1d9e2fe871114e116862d085a28ec30ea41d68b9080cf019c5bd475d80ba018c127475b9e961d5e3758f5d04b50ee642983b88eab2af47dd40539b96014c6e6420f9b96083c6e647538dba2dda20ec41d1e591b160368071049d01a6034806f049d1a963518c090d491a3e3668b768b573e6c7cf8fb30b560bac12a868f0486135c36284ae87730b2c6198548875b3bbc1d68ef087533bc477783a907721d465c084c116fd0ef67778bf71de10eb61de83ad170116ce2d982e48827104c796402791c6009a3a7c6bb16f51d365bc81c91756071a1a7cb7d0542307428d4343869e0d0c5c088df16fd1aae7098e28891f123c35544a189422dea14cc04103f6072a02bc05705322e4209bc28d026d1d2e4bf898302b11d2601e83688e8729342fe8a9e8e832e040db8beb07191cfe5c881910a9e0fe22f1c4d10bc51cf617983728e7717140d646d9940e174435043678b6e281c1b3436d9c3e1b64710421b96fe0db45f4836a842f085c10d8b9089ab131c26a815a8e731b9c7d1473796f206840e0418b909e2b2c0c54735812e2e0a399cbe907f105de0d381768e632df433987268e5f059c53646df88662fac21842f785ee228c5bf4037838e1b7c01b47238fd61c8a396cb830936025c1fc411b96fa183c08d472781c603743938b7c8e572e045bd80590a560e3402d83868e53214c0b18b7883832de428781c08e4f212c30785488e4b29c46108a768383011c0e0429596fe0cdc14a472382c20a34083471f9172155238ecb1f161d1c6e52a86888e33058c15d824a8e2f2dfc24d862a8d13238430140c1817e03045c8415d82b216ec344407380e6057238ac66f16ed0dd62e883748e13059c29947059096214429a470387f20ff404782f302ad1c0604a83f88dff3b645c08ef91df6130476285748beb2cec28f448787860bcc2fa848687e31b541f846fd8382020c29a453796ee13b460b84f68113092c044824e862b2dfc17a837082db05840b68536857b0f0c18a85e680cf019c15e8b808df719ac3a386f98bd6183237bc89500950d9e5bf836717e20dba37acb8307e62fe41fa46f397060f142a583f482e32dec0b881f703dd1bc60c1815e8ddf2fd41ad46918b76180a326ca11143a2e4a0ebc48d1b722dec5bc8da303fe075c6e08dd48b431a442d042e58c9a1a44172425b8d22096a2c1c48d0b0512c632484b08427)))) (q (q (ReplayFast.packedGroup 6 0x159c3d244f589ee307c27a47a5862e1e92465c85311951e0642987808ee32e1c3fa87709197196c2a44205840a056a464c1e50f11231e02c838c8f9b07943e645c18b82057a3cdc08d04911e2642986550ab10abe3c4879a834f06a40d3414982922dfa155c2af0556056a064c0c70192065a462c70b0a5d19d633a88c38d2610b245fcfc7095d1d563aa8fb8836f1c3c5558a72816b2dfc013863c812302b405a81b680d3024403448bd816e04da2b9cf231f36078c79a87571ea21da416a857290572a94553882a915f019c27f47b190961ec42a448ab9bfe1aae35588148ceb159433a87dc83bb21ac0ee48a9815a02d41ca48a783a6229602c839d0e81069e0d381569147017c2e548a18fd6212c28d489f8a2e313428a451b8a92307c28d489b909a22663318548912f38a416448938ada0b0c37f488f81f21f8469448738dd621ca446c5cd0dae1a82445c6dd01e9120e24184a90f790e3e1c78b8491133bf42cb44cb8ba6132c2d5488789823b12442c1f70e9907065bc82bb0381220e5c08ed909821fda440c79703020a8a3bec48b0ef90ace5c08edb073e20fa12ac25505652146204824c9093143c428429b8ae2212414d4851808e2142225c66f089521fe7a582e690fb078c173487b8e563b9a427c04103851a2642782a28d03181434481588343068434048799db62e0476786531dc63b0c1cf882e90ef0564302870d14dd1bf637e815a85a72dfc19f82d288a32ce422846d381f2156a31bc6370da521ce77388719dfa1f7a3cfc5d309710db641787e30f3e15d41b685d290df3b0c329486d968222ec3cc483d9bee37fc2b5883c90d32de415d824703811f6e79d8f4e8433372c10c8dcc8ca712e441787e309823b6c2ba45ab9bee12b414985d287630a441db83b0854f0a9c15286c08a0314045bb458d91ba194c2d542db8b1a0b6a0fac1f505b5163e2c6858e859b07d42c7425584aa0b322cbc7db0b2d21963ed8f268fbf1f6c792425d84ba1f7a0eac1d50fbd0b2672182c88fbb375c3ee46158c2a2dfa3e9c7d3170d1e0e3c18b768e5b03bc39648638882159c1e084b3014a0c5c21c4487890e2e0a348c0e30d211c8e11387228fc31f845be46fb80ce0794276407991ba1bea039c07900e5095e10882568ae71ce401244b18ae612c22c2c5850961218641884fe90af0254062479d9c5215c225ec8570f390ec61d88136853712f414d485f81fa056242ec4610ad515ce2b782930ae506560ca82e68a67071c5d2853283af075c3ee47e39df61f8a3f0c65510d61f8242bc8491c51214624583728dc72dec6dc81ff04c511fe1e0848508fd050e69f8d3d0dc6050a427c1830f2d21262658e0a9087210c2584847955222c455040578962015c2b94845898a3ec234fc04d0d3d210e40f857290833b145bf8b811db60e7c3fb44d79dde3bc43cf84d690532dec6dc81ff09591bfe6d18b7916f636e40ff8828877b1f8c1de86fe907f3b8c41742a1831a0a8241ec2931c5120ee0c1815a84d30b1c13448399c820b2241bcfb9155a3eea3f0c7e1109a1532216cdd50fb908c6118842c906b0e5c18a483388ee3d5a417cef90fc51b8e0c186e2905708742fe43b187620a42414c55b08c1209e16382e086630e5c198482597c209fa126c24d179a093a410c4611c01207e230856c8c4b0f041e9c32707a50d967778ef10c4a259c5c9436386ca0d8c29a45018c6a140240dcecf1dc5206677c87e31e410e9677783a51de1205e79a875a87a710dc219830b07a5205671e829a901b344c5bb8d270d9a15ba1b7c36f16fd199633287e286df0dc45d5836e897f12fc25848098b9a133a400c66b02b2113e2f581ac863b113c18e47ff807a00c23f3c7f70b5d16b63f382630b5a1fe61cf8ec28fef15d42d6429f853e03123f9c61703a518e677786391de11fc6458895b0a711fbe5998b928ccb3b6c5c08b7f1d8a0e7c33247ed948628bc20b47e9826e0a023e7c06703e51ed60c085d68ecf3efc7d687670d351b8607680ef0e221b1a340c1630dc1094615f885304a1140607880ef07e214046088680855b387c1568e208f1f06040af478d8fce16b217dcb8105f6304429d45ab8bd6186226bc95b02bd090e26b82428aef1f3c3da8d1316ee349c366857683b31e343e787b503b10b763c687b50f9e0b72012c0250b551b0e3e787b50d8516b63c685ac84271f3c3da878f042512f63da87cf0979165e3c6859684cf1e3413341a58f6a06923f3c7b50f9e15da2b7c7b50f9e15ba256c7b50f9e12b2171c78d0f9e1ed43c782e28abb1ed42ae44bf8f6a1f3c25f45858f6a1f3c2c242d98f6a1f3c16c42d18f6a0b4207cc7b501f111863e78460894f1f3c3da84a68b031f3c2c0400b8f9e002c6f98e0884ab009412a4243804a090a3f1c78d1e1d1f7e3e78dee8fbb1f3c6f547db8f1a3c42210c4210a19114645d8aa0863b114418e83808d072ddc32a8a3f0c821a0a169cb7f091618aa131c7cf0f1a1ed413185ad09860b4a34dc02507161a6a128cb7902ca1d3404c82508fb310243ea86f48faf0c9c5c147d5812e2e0a2b8c57105351db65c38b1f0ed91f4e28b8c4b0f211f460bd85f289873b641de8eda8407386426142018402080c0c842b18d46302c35342ad85620ab40ad47cf9bc2089c6f146db9c16385c36d4045808a0daa3e6c2bf0595) (q (ReplayFast.packedGroup 6 0x43a267c4cf0a7f30e42a044a38a3a14a45c843bb881214fc290436b87822e0a140c0af0c7e0a02190c5dd02b506b62f081ac809b260451888e712e201344fa415f928a0ed209cc93102bd01365268b7b12e21afc5bf88e702722e1419f80df01ba2ce44c080e316fa0eec5bb804d100104e65be86bf16fe239c5c2874716f2143c5bd819d130203f445d8a310aa625c419f857f09be294c4b985f71672147c4188321129604e4204882d0a8e11dc07d85b702d21d9c18a8137049a026c25186a70bae056c08e816502de065c26c8b7715422b7c3d6404d96fe01342db85c50d2a2de42a4850f033a089c263836b038615fc2bd857d0762175c4a584a310a120965c183c1123d09f6412827c8a8f089c2a349739672119c618851e86db20bc1b6895b1ddd25c63398b7c92df1d5c4b6c2771e951afe35f8b7c8a8f151c28f46bf930219cc50386be8ecf0aec5c184090e320be43b348578e8e18323a9c0a510ad03163a980c48ac315a42b0879892d72de4307852e92d31fac42685f892cf159c118400995ca00224b2c57f170d258e31182b08013290c00446b396f61494359452796fe149c2a149618caa2dda4afc6a7056225760268b7e92b319545bb4955806a2e1a493c1c300421242115c92704551f5e00d801507b21f5c36f461991ba1862488c5d110a61aa212ec25d1b9607543768da31b422f746e6451396f22dfc2898ad8874b0e945be48a7914e2e02468c84d1221233619b88cc919f23445bd44a78022233a14dc29b08c10c5618a8b7e85b30b642534251909a09420c7c18f1701232e4658b7c923f247c5c1495396fa219c33346758cea2e12409c81316f5243e4878b7a841b293c106471f949e1c7a3d2c5310f4921e643c8b80914322845be489991322df20eec1dd16ed1e263c48b7c9137226c5be48a5914a2e02424c33f10911fc63f88b80929b2e1c2908c470a29252e5868b868d771aec5c244f589ea2dda323c34d0c8d146e28d8b7c83a307447a04773812a0fda233c773170d03a607180e9170e2ce423349498afe2e124a3c019002a08124a2c01f003608124a1c1e510d609f249fcb8305ea10f42c547158e2a17e238cc409163e1f5438c48f9806a23e221acb83087a162c0568434927b0c9c3e1404f8726013c1c441bf837e2de2383c7070f09181e5268b1f0c0d21be4378b7e925324a45c148df949a1dca3d6cb170f59227e177834690bf237c5c343fd83e200bc1fe434797020d1c5d883928fcb227c5c347b196fa183c3d847679706025c1fa83f9011202dc03446c587c21b120c3c29106721d740c3440f87e21f92206c40d081e09fa08bcf9b0ecd01ae08b885e80bb01ac02e827e80cb01c4032827e927728fc5bb493983ca1ac45bb4937851a07dc0cb493385ee1bc20e8cf4308a60742498c70f0d8d1d9e7cf87669223214c1288910925f1fac58f8520862b2e0c17a8315125b02ec2c547679f5604243b3492985e60fd2493c34b17011c0602c832285db0bc417645279816149a22ecb830a9e117438040918122175a491c50f0435234624881f100b22342351c2f707f500be0f8802f03cd07ae5eb81ea8b9b213435086a30b9a18a42fe491f812a247622083f88d9f1b3c5c3491b844e1fac1ed49198d96012a398cb7d0fd61cc43d84771970e2604367c77118961b3a48bc713163e29d2115cb81096608aa153c2ef054e245604a824c8b3f3cec2cf85a10b4e0bac12a8243095e3efc7d887390ed209dc7a743c397060f0c17983fa91d310242a58520864b2e04222832517620d1a3f2c6a70d42026c24e83f48e3f225438f471d970e1f9459d831886eb026c04b837486e70bd41b943bb8fd61c721d9c2f705e623a453743b1851a0a3c1d883b30776056a14acb7f0a1e005400b829487430e8414849138a9a079401c484f909e056a087c713021d10561838159006a1052488c5f702b5243e0fb890e83db07b4087870d00691aee29583370d75243e0b781f08d3f2dfc1fa836901361a7a486c1670e26071a485cad10a091cce5bd819d0a56204a33ac5250d75041e15d813700d2059408343f797061ccc1fb464f8b062dec6dc8dc10ce9134e6ff86db1c32193a25ec2bf044e1522253c2c30b0637042168e01094e12f423044d189a6134431749059f7e1a6e257869a920305bc146828104fe089c2fc4119811606842de40ed81da2aac08c83fe90572ddc2fe882b0bca13b2467c3ef026e233a08cc11914e10a6e256829a8b0b382c2c245338a662de2333c6670c39220e76188828c070eac0c3420d916e180a042c08f010908166e58dcd16f60834102417982ae0fbc0bc82848beb2e1c3fa85f491ff2e1c59c87a2902707ec02c84908c6b2cec31a881288c30b0c2c18dc1085a156c230883d1bee12b4149857091f7183c45048f987c61802453c61710f2229a478c0270f5119e603c8158875f0ebc33c40b1871a02c41c4489990a62262475c6630bf523a65678b7e8f0321ac3fa878091cb089c08d48df87c6145246bc0af115d21e61cb887891ab099c2cc43a58bf60e9430e48d38e16294453742a7872e0e7415348d182de056a467c09f0c4d231609b83a705210aae30788c4854f0aac153487986160e4a1d2c1e503cd063e4178879074a063c15685d2919b1b041f28370821713b4085882a80d304dc034815a8f4b) (ReplayFast.packedGroup 6 0x2de417a850f0df920ee78c8b830b6225b2408cb8710132df432a86c88fc7174400943bd83fe2dea159c2b3077a20ba3a9c28f08821d4a106c8db131208322bac82f0fc6130c2ba427984f224a23ebcb87130e1b3a3d7cb410f5d01563858725112a0562015c05500561b42383caab0e0d16fe2bf8b84835b16fc0d643b996fa198c1dc47d385760f6a2e4c09706fd03765bc80e301ba2b3c2e4896a83d7294c53841e783d6079a398cedb170216442ca87f90dd5127639c849c822f3eac2d381168b8717cc09b83a387460e82114cb81096608a2263c7fd0b850e265bf80470a1e122c19f84c6825b04b439887c286932e04188834907111f0626988388f1f2e0425988a6865f2ffc197478187e2109a3b9c64307491db6193877302b51cc621e8b8280df01bc5bd4593866e2292223cb790b8a111a2c8c5910b26130c773455b8586156a33dc67b16fd1cbe5c2850f0a0919ee18288090cf502b605680b7086d1c5e6e0842c8c2b293447f434596fe0d1430a4625963e2934303448f9702007400f848e888b007c00c8624886310dc21884450c2510be1f8842e8897236c2254555915a22442aa44339c2e38b2038cb811db2130441f406380c601c421945578e22155a387c3d9078a1f4a380c60f0f011bfe3d0878e8d7f0f0449e46b9896621e2247c4b3091d0f265c1832707921eaa356c8590dc911866dc8b7b16f2368c23046a58fea148234fc4090faa0fd233fc0a50fad042e0858b768c4b0c9c17a83308c43059c3978c4b14e5181e2b485630a4101be0b781f700dd180614785f2874b181c36a83a48bc312a43e143a5909a0e921f0cb7f07c2143c14a883502b509fe13f8b788b972934423452f82ce058c297419982ea06622bbc159004e17822b8c60f0e1e14ba190cb8105de14c446383208adf2e1c3fd88fe8a7b29dc6118a728a5b15bc14985708a1714b45bb450385ea0dba194c28d065111860ff846089f312cc312448f97020cd444f44798ad214f21f6c3fd0be50f765c1832707ed0e9631482b086db0804467436796f607ec380427f8ba214ba12fc8eb16f908b65c180931239071e4c4898b16fa183c398407f85ee17f45268a7080db3b8c032c82f06da3bc2028c88f0dfd00e647d8b7c80432dec5bf822104460bfc1128b7d0cde293401081571706121417982f90072008411082f916fe088c0ab82f3090a2df433786c9044e18740008a4d16f6089447f8487127e11040288b7d0cde088c110802102ae00044c588e480a317c4300892901361f54429811b0a0602bc35b86b90d5a240400786a512be056c4f58367077e0c6a01ccb790a1e067438b85f7062a00e4204892900da08b41ee815a80732de45bf8b83090a162c113851513d221442ed81c7057e08bc34f402196f62df43378b7f00420f644c5898911ca2412010cb7b035229345bf822104460bfc1128b7d0cde089c28f85150ad210245c18485007229341128b7d044e14545bf8b7b0cde2e0c204851f0ad206a4110822305fe2f84292817b00422dec337886b04d62044033868b09fd008603f806700a2017c345802104be187442981e500661acc13f80af09ea0e941e080af170205ec5bf8b83090a05a403283ed16fe142c2be820087db162c1f682f510750e960578b8116fe2e0c2428169098e15ec2be847700ca056c0c1820107d9097e5bd802116fe2e0c24281a916f2143c49384c7104a175a03fcb7b02f614945bf8b83090a06a4110822305fe089c19581ef059e17e442982bf16f215ec287803f0cfe06fc31084791262117441e403991fe0f04412807f088a28e434584191702244c01c839d0a560afc12f8261074a1afc219407f96fe2df428a8b83090a23fc1e0893f081220942fa851f0ad21db45bd81a905fe19bc03f80510042056c45a8853091e2df44298032891f24040578b8307822dec0d481690cde019c028805f004213fc27a815b170207940c1816f07da15ec2be820103e20e3c27c821b0fe20fc203fcb7f1706121441283c1127e3c6471a8db904ba002c5bd88570c9e38142c38b7d0cde239c41c81f51d8a1bac3e088151d9a3ba42c88267091e1f7c13b859b1e5a3ce40d482ff1fe21b3403f8b7f0b96344c5c18485104a0f0449f820504ee3d3c7058f2d02123eac78c8df7052638d4762852b1db23b8c4b8803f1b423f1c693857704c61f8c2d781e305ca0b9c26282e9093925c65bf81a905fe11f4018407f8922175c5bc83a500fe056c23e8022920b2e0c0d48b790a1e00fc2fb8971064e22d65bc850f03ee070a24ecfb10b5224121f6c409093a026c1f683f102b21d2430840659706025403286e8907b115c3ae47c18c9e1f0441e88b51c1525c649881bf045e08b41fb4931846608d41fb48e79b7209743278e0504061b6c70088b58d921bfa42bc0f91a4d045e7d8811690a308cc11a86f4905b111451c87bc8f9f2ddc51f81dc80932de402485430a2206fa087c10f05ee0b4a3d4cb87149a1db2157cad3055d052e06e802710ad028e0a580a30f9e13d2037cb7b03e22ec40f9406180c201bc13f478f8cba1e3c102476782b222d42aa41c196f206740e0474b9472236c3d4449d87f20fdc24e8b7f11b6112a35fcb7916f6176c19381ef02ca00840e445b78b6e2e1a34ac5bb0ed917863a5871e8bbb0f1428a45b78b762c7c4a64547959e))) (q (ReplayFast.packedGroup 6 0x4540664125970e293441a40cd8386200c288831d024a29d455280cc822b18a431185fd0c0a155c3c241038afe2e12048c19f113501fe5c2807f170e02442a58b82812302445c1810305ea07ec0fb82d882072e0c04885db0b1501fe5c180910bb600dc08080f7163e15fc3f280350e1a162c17a87b500fd02465c2819d0a1e00dc2ea889b0ec6070a01bcb830cc6213403381ed170e08fc5bf8a07046e226c07e80370bb60fe41fd840905ee062c1788b850ad204ec3f28a4d006a04543c2811d0d5218a42fe81030a820d0c46d8b810a5619fc0484037970a226c07e823f16fe281c0f68b87006e049c0f2806702922e0446d8b1f03160bc409d81350702133a11fc89b01fa08fc0f68b87006e198c0f28b1f05e21ea440281c7170a24fc11c85f7024508fe0f68b8717062c7c11f81fb03ee176c44d80fd05e21eac052856901fa0fec17b8b87163e2ce436f87e5149a2e0401a811514e20a0a11fc1ed170e2c7c5c1866303ca019c44d819f01fa1f944c581c7006a0c1c08a8b8502922e04270823f07f60bdc53885f705050bc65c388350a2e262c2dd42838f5606042fe85e516ed08fe2fb832683db15fc5c241d394a20d720a4c19d070d00de5c28037170e21340e98b7f046e281c44d80fd1706198c0f2814903f6176c2c583f905ee1024122823b047e091c3d48a4d03da293459d87f511d107b60e3803503da11e439687f3050605fc568800505e202ac5bb81bf02ae00ec2174149806e2e1c42681d316fe281c44d80fd033e079403383871702236c58f87a9006a0454383846b029100de01b8b84846f281c331809b0d521abc5bb403783a62dfc5c1884d006e176c2a5832d07f100de0e98b7f1136067c5c1866303ca213403386d1070e10441918b81071e14a428e832d1706152c48f857916fe236c0be8a070de60fe417b80b703220a2431e8541056a2b444908925006e1e642b089f5046e2bf4197432d8136025c19641d3970a226c33181e500ce16fc0cf8b870f52293458f81c7106a1c74270893f0bee048c11d82d8829305245bf41238ad2048c0e948d9940e00d422545b991b216e239ec50f090a1cf2491c92316fd1af64c086bc82bf15b42e98ec516fe1fdc0af82629087227c6e08db88fbf382c14988428d3b21c434e87de91570a4c45549799c2625de14984b6893b3ce42cd8f4f0b421da424e49319bee24c241dc83b0ead25d6159886e88730c9c1e084388d2b1a545c34963909a258a4b9cecd11f525c60ce829892db293c538454385ee150a232cb7f0fc6119235eca070d791e6e76784b88f2f382c14984b7108e384c102882087ff05f41ff409d813a1e6a2dcc8950b7106ae0d58b7a8bef2de40ce850f0bed1d467dc8abf1f75135e79681e285470a8c26b8b7f073e2e02324c7970c921d424b0c889078e165a4aec6550bf62dea48ac28f1229232e037815a903f1bfc40f47dd90e21f7c1e3c4c31dc5021605583c7010909fe045815681cf2de4567827e81cb039407387fd119517562ea895c85870b0c3ee8db90ab5079e0f38b7a929329344a48b86886f2dec29584b306220db421b489d913a1f121b6c36d16f5257e19383f89263217414984b6925f2ddc693892e88cf0e0c233492f8d9a157248ec42d0d2603e200cc4b300320c2c35f436d888210f41b6491389660cd423f46c7903e1a4c2b6412f881204bc36346b997020cd435c48eb83f607dc27c48c58c3a2de2264c8eb16f90eae26488ae87430e841d5813687430e8446249058eda1b6a475c60f0771208e5be866f0325207670582930f83384c44b46ab8fd615fc2db429d9d8a2dfc43887df076a3b8c4a2829d1d9a208435540f981f21f746dc86d2877b368436941858aca20841de8da0822716043e041118d861db42c386db11d5033640e81110226208c5c980cd0309069644f81a48fbf3bfc3ef48659dfe21922cbceff0b2d1cae77e88648b231cac2c849018e563ba2375c6eb0b2123ee3758ee8859338ac16448159c56205212ec25d1c05233612e8e048017097400541d583aa380a3b6c1d51c091b0e0ea800a8ad71b0c2b5456d8d8615b22b2c6c31c010b0e16185648b070b0c2c140f981f215922aac8cd16fd14b62aa815885b31db45c140a385b214b2050c0a1014503b607780ec80ab01543c247678e921d9a253c015094d0a6e16c829a8e4f1c9c5be470794a21c1a096c9810259237e46f8b868c2b18545c348e78afe2e1233fc9810cfd20d64978b868ccb20d45bf418b9652062a0a5c0df0295063e0c78664884310845bb48c780ce0794276432f865e2e1a222c30b0889066611081989107220c5c3857f17091af646d86bc8e4f197c393488396fa2584327cb771a4e03e46dc825d0c9e220c71a88e711d522461e5827883eb00d43a540519b7209740eb88831c6a07d441c88c700a222423e0c5870f8123ae41c81f48f831f040fa48c79c0a1b6a456ce0b05261622453cd2701f2193a44fc0f90b0522467028e01040510ce70582930865223e0ea8883801638142c3467b949a181a265c75d0a6912b625684ca8b0b220c5bf40659db23b8c5c0806505663b0a29fcadf15621142265c4cb0b090526182853f0cf501260a4804890b718ac5bc485997020e04066853a90af2a0c53a485183ca1872423cb83078224fa003c85b000d20fe25986ee8dfb) (q (ReplayFast.packedGroup 6 0x156c08a8fc7093a15fc7f841179212190a048c5831b820d0c2ae824703e501265bb865500a229340488ec316fe1fac0098f57109a38d42ef854d10ea012456789170386067c3b940499706344c2c18db91b820d0c088890510721bac58f87eb0cf6195442685f9170a01240848f9b1e5a2de46d181ff0ab60454766890112c2135c2d080fb00e213840f187690eae1ce408b857f1fe103ee1e084b30e6601bc1e9409186ba15fc5c24051970a15fc5c340378afe3fc2009c66309ca2e1c00981c70f51004e689858309ca2e1c6dc8dc106861db43f58b8304ee3c64426841f006e079444d8b851fe20d9c76c8b810cc638d47968b791b4601440ff855b1042080c41c84e91c1604542c884b904ce3ce42cc8f4f1f36042409287a905aa2cd47e382e7163e29345c08663109a281c46d80910f0a1c44386803501f6004c182852685cf2dfc7628ecd16ee349c40686cd004201b425881e305ce1ce401285a905ca1a6c2d78fbf13d21fdc7d88633091a3eac0bd86008a4f0c6c51c8b7689d30d74272c57f17090d9e331836709ca2e1c0e387a889cb15fc5c24367970a14ac4268b79033a13945c387eb083e07945c1836700de189427c44e58afe2e1219dc65d0f420cea270cf2d09c1018e05280630c4d13862da83c71e71135e796859d0b323ce413b8f17024d0f1e39583c710c912762c884b904ce1272267c907063512e676c8b8110f60e1a24fc0a508821b7a247c78712d1105e185848e845b12241e088eb03f607dc23c822d082d0d6e259835a88d70f3c2ee42b39d9e3b8c159442f910e1e3220bc01902b5104600f801d0c9103ce07880f305450f3600a80170c910e965c184891706025c3518546870f21c4443812686bb2e1c59d81248687230c161433b8f260812197cec310de12e4432432d89ae1d5a191ca0503150c767dc8fbb0eaa127c55f867c810f18bc043427b90a22de213ac27504f6079a141c57f0506153214bc29705c10c1e56783a4809306ac0ce804885e315d479042b19b82247214eca6114ce149a141c7eb170d04567058114848f15943498820821f1b4c6d186d30aba36846898765021d091603583cc847f128c24842379042207201bcb85006e1fac2bf8b86827704ec3f741f39c2625da048c0910b9907b641788648387213458d86e48253198c35e4091825202420cfca11082d052619d85e6826b21ec34e41279d9a04d208ac82112f1040e410885c814737fc3e04091954a2a9c08e864d031500de7cd8db900162ddc693889f1b822474466858710d6241470586af0d9a307c43388751f8e2e1401b8f5703ca019c4ae832b1f56042404881ff024e368c36988211c26040c689880d01460b2416d859117063c64133857f170e3fc40928e35163e19ec59c84b11d9e04d42cf8f2100ca23ac0a4410396ee21ac705809103fe349c6dc889f1b82247401b887510ce307c35781e5170a019c4ae832b024e368c36988211c2604247d58f9b120a3f1c7ab857f0af615f45c38ff1024a38d408a8051163e19ec59c88390b223cb45c18f1904ee099c2cc85a10b4e1a6c7df8fb10e721da47a78f39026a3b347628ec302062e0476c84c110f621c209ac9010fb9049e5c2884d0e2604d43898b85109a15fc4a48b870f52049428d8b1f165a1d8c3b2878b14ea0bdc0958aa505a600e43268126826b15fc5c387a90a362c7c3b187650f161a9c09586230071049e31186a8812307945bb886b170a019c4ae832b02123eac7cd8db90016349c44f8dc1123a23342c389050d5e1b3460f8fc7006e3d5c5bc8da10da62e0c78c8277026a344c2b2881d05b6067c5bf8ec50dd615fc2bd857d04ce2e1c7f887a9024a38d43938b1f09d619ec1c18b2d1e5a16642d085a70d363efc7d887390ed23d3c79c809117062dfc2428ec507823c640f28b7710d62e140338d271b72227c6e0891d1c16219c43a81271db2130c259852b070e21c40f484e911f602943cb8ecc833f2de43898c1f10ce21d44268acf01ba109c4b18a1d14221ec43028417112a29ca09ac03716ee21d44338c1f0d5e21ac0f28b8500ce25745bc8f19170636e46938da10da61c4c44f8dc1123a24147058fc70afe15ec2be8949170e3fc43d481251c6a1c9c58f84eb0cf60e0c3278b2d107204d4567878502ba2a94311864d122104d67968277065604247d58f9b1eae2dfc76286eb04ce16642d085a70d363efc7d887390ed23d3c79c810317023b640934103878214ac3be84370205049e7628b1f0f6621c414e8639159a1b8208ace3512ed040e272862e82032e143b78674806f040c01b810116f1040e2bf8b8482032e1c58f8663038e1f9207bc12b12d901260248b78819b203c405879881232e0476d807f873e21ca024c71301cd00de5c183c108d22e145c18067006e03dc2ea810100fe2dfc2e88103024e02442ed8409170e281c33187e5006a26244c58a5b0a4204ec0c5870d0b161e1417b811d0b9a21dc48188f5048a091c024409188122e1c0488b7f140e07944268323082207cc1c7817d0fca00d452d8b850a42052409d8b8103161c3408a80cc824f01fc5bf8b830cc6213409385db07f2026c5bb86af012e0ac2093cb8503ca019c04881f302fa1044191838f02062e1c01b807f16fe174450381010baa03dc42681491702062c58f8a4d0f520bc401a813b0e1a) (ReplayFast.packedGroup 6 0x2df20bcc3a30741006600f801881cb03945be400d801a129a009c65f002505ae20b8b8082930f2c0a44085844602120afc15d0ad5052e339814a826b04d425c415d858615920a1c3bf08bd04fe0fc82b9058e04fc14b410b82162e12092c1a50859043e133859a80af2dfc76180568217002c2bf8b870fd62c7c4a4894c81f721d42a640f7872e0dca038cecd00e23c8204fc66f10d61872048cb870fd616da03dcad30a0901b604f828680cb19740af40398afe049201bcb7f090a140a012c49b0f55004e3a3873a80172e0c012806d16ee00dc5bf8713149a2c7c5c2800b0a4a004c450842b0afe1ea40928a8501ee29c4318803905ee137c0b583450edd00de0128acf00da002c4738a4d024a2a1448b402580262e0c24483c1170a2de40ce806d163e002c292857f17ea049454280371c6a01b43f58b7703ae368c376876d170a024436d8839001615fc0928a8f15262a147f88fc7170609dc78c8b7903fe293458f80131e5a1e140b380250af62e0c5bc819d02f6159c292822d0eee14cc28485a2804b2e04012863b05f623bc47b853c804b3b0c08b8f391e9e009433785df038500965c182771e3238d437681111db22e04260859504ce16647cd8f570b42349c3b48739004a1d5c0f180711d9a04543698db8806f2dfc169850f008e1cbc17b84e703d61c240fb85db0f4e1352005c06d149a1fac5c18b1f021203ec38980651db2004c00582771e322ddc45087470e8a3f1c4418fab1c6a2e14796857f01223fc43d48125006a3d5c693889f108624743b686db10723e6c24e810b006e254c03d410b9f36227c3b686db107236e476287b30dd6099c2cc85a10b4e1a6c7df8fb10e721da47a78f3910e203cc20881430dfe043c08a407b949a1c4c58f8b810a8e09c43c288fd11de062c3f68a8114f614ea032c06d163e1fac33d8b83149a11ac24f80fb0026025c3898b77170a05e4364884b0bf2002c19b852b09362284215857f03e61ea40e3883f0afa228c2bd80cf00ca10dc0ab84fb02ea01ec33283ec81f703ec03687eb163e29345c1846b0026002c5bc8b8507122de4023819d10d217dc0ae40fb97062e140858d271eae03ec6d186ed03ae1db413b8f1902122de40ff88831f5638d4796857f01223fc436d8f9b10723f1c24e81150da636e2085c0fb16ee01b43f5866f0bbe2e045bb806d033e070a07dc06d163e1fac33d8b83149a002c0098b79008e2e14287819d16ee05e411687050bf203ea005c10b00da2e0c0848b7716fe08745c0807909823b6413b8f191f8e3b0c7d58e35170a3cb42bf809111423fc43d48745006a36e47ab800b059a165469382671086166448e88cd0db620e408b8f391e9e1da417485a70d363efc7d88f9b0e7108e64588951038908765c18b7702162dfc0098b8502f207ce0368a4d163e2e142958b830fd6004c428848108d615f42bd836d074905e633781788017002c456410b9b723eac0848f9b02163d5c5c182771e5a3c6471a8ec31b461bb436181d70eda161c1668b850122241441c86eb04ce16642d085a70afe3fc46938b7903fe1b4c08a81271e723d3c3b487391f623efc7e3869a82f3063441f410b96fe2ddc03687eb0cde177c0bc81f316fe042c5bc41f3833e070e46d8a3900120c8c5268b1f0fd61ea4092831f07020c6c2f580350e1a1e145528a7b150221620cfc57f170905e65bf8b791702042e5c2852b00da2c7c3f58a4d00262ddc3378b8308d619ec191819d045a05e43d4812513da2cd407d849103ca0b1c1678067058a184c08586df0f0a10ec21f8339121905e62bf8b8482bb22d416c412b8eaa1d4410e831c822f3b0c5bf8b811db2130443940918afe0d72036cb850afe2e1a032cb830a560cdc1b6850507f60bdc157406180be09aa02ec81f0ba5015e766807080a3019c195404987520eb402b401380262e0a01bcacf0e8a1d1c0ae401396ee014401b80130782195402487eb109a2e1430e85fb03260794195856702f601740b5862300c200dc0288b770caa01744b186d7060d01865bf833f057a2c7c389827d05fa05e43e88029047208ec23f840307ed01765c2804900a200dc5bb803914b22c7c048812b0e4a239c5428834806f344c6d182c3170a2de40ce81ff002609dc5bb86cd009214940288f570b0638d479681171c162414088856702f620e401b8ec50afe1bac7f8848f1b721284017857d03e203ec2ad832703f22e0476c8fc7022a349c40687b30af63b34258896100da16641e38f390ae61fdc3248761014a018402e829e806f2de408b8b771c6a344c2c18da30586241441c80490ace04447058b85033a07fc00982770d9a01447ab8f2d091e36e407d855b17023b6408a8d27101a13042ca887b0962222476780650b3213843b482e9170a3cb40f18757098a3f1c01b8024822f1f845bb40918fd61c9c2bf86948093004c5c28fab00a23d5c68985830d86213471a8f2d00923b145c18f1904ee25646dc8dc106861db42c382cd16ee1b340c98e0b120a20e437582670b323e6c08485a10b4e3f1c6938091024e3ce47a787690e723ec47df869b0afe3fc2024c0491f5601443f58013109a38d45c28b770caa064c4ae854d03ca2e0c78c8a4d163e19ec0cf8547022e0c1a0cfc1091f3609dc68985831b7237041a18905107204445c28f571e5a2de46d181ff01f6))))) (q (q (q (ReplayFast.packedGroup 6 0x56c1dd824f035e06c4187808f0a0a10e43b7847100610a1e5be8503170e0a1c3f58b1f12922532143cb7f1b72382c689811d16f22dec0ff8e351b462ddc3668d2709623b0c161855b022a3b343298583120a20e4480876d03c60b343758961065e140c6fb82930dc63c8c7ab8837170609dc26a8f9b0ed23c642d88fc7063906ce1e084b303662dea08ec503170e2ddc4048b770d9a36e41a18d27023a3cb4689858316f60abc3b681e31d8638d41668b7d001637dc26988390dd63c641338b8304ee16646ff8f570a06382c1498e130d8e12dc2e98ecd024e21bc325825b0ed20ba41868da1050e2dec2bd819d078214ac259873302123f1c29e81b31f550a1e2c285af0b663e8411d8109050d0c365c18277023a3cb478c8ec31c6a344c2c18b7b1b720abc3b68b7d001637dc2698839052637fc7058e13096e049c32581e3059a1bac13385991eae1da41748ecd1a4e2ddc36683430d8e174c437825b0a060c345c18277023a3cb478c8ec31c6a344c2c18b7b1b720abc3b68b7d001637dc2698839052637fc7058e13096e049c32581e3059a1bac13385991eae1da41748ecd1a4e2ddc36683430d8e174c437825b1e42140c25981091f8e14f47d583170a760c8c195430d8b0a16bc2d98fa1047604247e38270850f3f1c13841b3862e05ec3e186bf0b4613c4257411d823a140c5c38b7d16ee19545bf8b8100f216e41f18a4d1672033208ecb7d16ee19544298503170e04743fa886b0a9904765bd811d03fe344c2c18db9055e1db40f18ec31c6a0b345bb86cd1a4e0d0c0c2820310721bac5be8f1904ce2dfc2818b87022a3b3409381b316fa2ddc32a8b7f0a062e1c2dc807907c6293459c80cc83672ce41438acf167200e4115806706962dec29584b3062e0e4c1a68567170629342be83c116ee19540d9857b0342079446481790a161d7c31386d50dae02ac2fe876f02ae29cc17b8312850f3eac01c81091db63b8c5c182771e3238d47ab83bf1e423f1c7cd8286823b2ddc2818b871012344c2c18b7b1b720abc3b681e31d8638d41668b770d9a349c1a18185040620e43758b7d1e32099c5c18b7f0a06158421b81271d9a37dc6d08f571c160e8414984811e42174c26a8769023a140c5c38b7d16ee19545bf85b900f20f8c5268b390199047676d848f0b622e0c13b8f57106e3f1c7cd831c819b2e1c22f811a800f22ec52685d108a221b40668aa5154e047440385590d421d64003864c853b2dfc2dc8a4d159e214c2e8896b0e16196c2938699128224ac14e845083fb2b3c2e88b870d9e26140dac7d710a612745c387f50fae046a0d9cb810e662dec2be857b033a0d2c29286b3094206d40fe81b30f8e1b9c1868179052212ac1a3456190a62e1c38983eb01ba1aaa2abc2470a7911b65bf8acf112a11b228bcc4b0a2d151e1e5876a87173b0c5bf833b071515063b482e90a790e2e344838a8a7b2114138453b928e251435f45299e460caa293c60f0c320562281c57f170906567968277032913a60058b7a89cb16c44b744d584ee1f6a262c2770b3512be0b28936894f09341fc88bd07e90dce6fb8d1306e5127e5bd81fb00b207ba155cb770d9a349c6898dff024a2dea09dc13b1166273c4e040b596f2214c5bf8a07159e174415580b486b32dfc5bc8acf05120d6444a896a893b0aac32d44959f56042433b448f9b422de47618b7f0b5a1fdc4a2865d1101123600a801d0c162f443f944819a26349c1a186c687430a4c7058df71a26349c3db856d0f3e0efa168c2931c1637dc16883a088ff23ec3ee43a18ada1e7c1d044678c1e1d2432c43bf9bee20bc4ba841101e60efa22fc7fd130e147a173cdf71c160a4c17344379a2610da22cc25904ca1b9a21bc3ad0d1d0b9e17385d2885f19544358500885b01e432a84eb11b1107e4c5874a882f159c305406d80da056a105c20b0c050fee21386dd0ea50d365c0853100be0d3411443ed96fa1b242e787f510d617643a643d39a26160c1578db8877f1bfc3ef43ad9bee36840af83a9852612da1d2cb390f4615bc3fe83a3946a260447843a19bee20bc4ba8411073b08143ef418f9db62054330818e867b37dc42e833c825b0c2c096438b8b561fda1c0c1d503c50a96152819086e73b0c7668372818b056c19380c486e721bc34784ac86cf21c434e8411079a0ab425b43239a262ddc6938322863b166c3ad85a106390d0e689892e867b0a4c44b42b385663c8218ecf9f06390cc652685f48657192c3b482e90b5e16cc79a875b063d0c8e3668262863f3e8411d810904e10c7611d8271848609c2183ced9170210bc1314305821208b2049cb83012611041fd4043873a010a159c2b300ad0b166e58dcd041e081410482c485fb10141fc42fb8fce091a175cb83032212541fd42af855e0b0a173c68f0d8d0b9633686f8858f0cc4162c45508b22e4215cc277050f166c3ed82d5050d09c60e38270855f1a4c38b412581f21a4c092421d9f3e087214fc42b0a350a5e76c8b810b2a221c375407196fe3b0c03842878b4e1da40e387cb04e309547df84af034907661718f4d03b1091e7a582e4848713142d4423b898a3eca116c7390b51087639c8fb283e73ce42ce41eb8b0216220f1c6c30b0d075e2c08586838f3fc417541c39fe20e2a0d2cff10485067e19e873c8317119c5c340fb81f6) (q (ReplayFast.packedGroup 6 0x89c5bb895d0d9a349c2bd857d000e25942a28d130b0637dc1c08ec31c6a0b347ab8f2d03aa214c453880908c637fc2698b831e323f1c5bd8db91c162074359827706860a4c2b38e130d8e1bac10083a90ba6099c3bb805709ae12e42c28528800f00c45c28227000e15fc30a40b584ee21fa003cb850afe2e145be81af16f606cc0ce81ff16fe2e042608ed91a26160c6fb83811d8638d4166859503aa36e415784d310721ecc4448dff170e16e405a811d0062089c5bb8d2706861b3432a886b0c7e28fc49887cf1d9a015c2f583c717063c6479081b10b0a12b46d185d110a62b3c3c480fb0e8a183c1c184c7042a09041328051000d06ce5bf81af17022df45c385b9016a2de42e88acf036906be68985831bee0e047618e35059a07545bd8db9055e134c41c86eb035e3c641338b83016a2e1c7e381091f5637fc7ab8b771a4e0d0c0d981ff1262049c4048da306e63c847cd82b883672df405a8b7710d61954018822716f2214c2a641af9a26160c6fb83811d8638d416681d516f636e415784d310721bac5c380b516fa3c641338b831f8e07bc0ff853103663b6c6ff8f570062089c5bb8d2706861b3432a886b101224c40bd85d91b46049c24f8373095a13147908f9b09aa16843b481af09ca1fdc777826f04ca09b4135837b06ee01bc21c41ef816a2df45bf81fd16f106ce5bd80b516fa00c40d98b850a5607bc5c38b790fae0a720d9c03116fa02d45bd81b30a6207be5bd8b77170a1954435863f147e0674457826a83672e1c5bf85b916f2174456781b4836313542628f570ed20ba478c84e503cd02d65c18f191a26160c6fb83811d8638d416681d5086620e437582931c162dec6dc82af1bfe384c25b8ecd120225846938b770d9a0d0c36385d3065e13145bf865316fa19545c38f570062089c79084d50ed20ba45268b3901d202d2066c34d0edd02d60668b791b4602d40f3412d970e145c28f40df84ee21fa05ac6e309c900c60188b8481230cc45c3404f9e463cb4093864b036100c65bd8b7d0062140c5c38b7f009e2e04094800b149a024459d87f5063208342fa898b016a07fc7968ed909823b0c68985831b720abc3b681e31bee134c2c785951e32099c5c182770b3237fc5bb8d2706861b34380833d1b46118408b80570c963c8479a819505d2079c12385af03661612048cb7b009e2e042818b8716fa00c45bf8129001602442608ed91d86344c2c18db9055e1db40f18df709a6163c2ca8dff103a1ecc4448e0b1c260a4c7968b771a4e0d0c36686c717063c643ce8277022e015c26b864b1e423cd40ca82e904ee2dec0ff800b1bee3cb40f382470b5e161471a87de812300c406f8b76809f2dec5be80310a062dfc027809116ed013e5bd8b7d0062140c5c38a4d009e2cec3fa83190bea26244c580b5170612cc204825f0a56198c5bb85cf025904be7cd87ca825b04b440986c4816b2dfc5bc80b50ba2214c5678a6b12d5013e5c18d130b062dec6dc82af0eda37dc2698dff103a0a4c7058e1316ee1b341a18d270d8e1e747618ecd1202140c5c38b7f16fa00c452683a503de013c71a818f09c208ec7d58edb03c6163c375896109ae3cb40ce852b102607fc0848019026e04bc6d185ad1e4621f479a82e90b4e3c6413b8fab0b5e091c4228fbf038609540d28497092a3e6c7cf412f96fa198c5bf8a070a062e1c2e88853159e1f8c1ba888d025e093211dc0fd170507be2818b8716fe2df40188a4d16ee0e94689858316f636e4157876d1bee134c6ff881d0526382c70986cd0686349c363879d1d86078c2c786eb1d9a24044b084d71e5a013c0ff810917063c647e380fd04ee049c7d5864b1c6a10b41738da30ca6098c79081b190fa16bc2d882e90aad013e7618d130b062dec6dc82af0eda078c6fb84d30b1e37fc40e86eb16fa00c478c826717063f1c5bc885316fe281c33187e30db211b46d08e0b1c260a4c2818b87149a04245bb8d270d9a0e9436e856d1e5a1d4c3ce801904ee0cec3448ecd09ae049c25f864b0ca63c8479a819505d2037c76d87f70b5e091c0d884b3069614ac18b822b009e019c0b9814b07c6214206fcb7908da2dfc5678b7d10a617443318503170e281c46d8465083e15c2048cb8700160fac1d180df012106ce5bb86cd1a4e36e46898e350b5500c65c18b7716fa06cc018865510d62134141411d962e2b2c356403184ee00c47968ec31a26160c08e8da305861db46fb84d31a4e2ddc366815f16f220a41648f1908c23b3423f864b03c6163c37582670b323d5c3b482e916f607fc6dc850316fe38d42d5865304b6079e7e38f9b035d07760848fc70a8106ce0188b7d0366002c5bd41b39d86344c2c1811d1b460b0c3b681e3120a163c6fb8dff103a1bac7058e13052600c47ab850316fe2ddc69386cd0ada1e74766890112c2135c71a85d30ca613843b482e9065a3f1c7cd81ae83633eac29e41af9f3e08ec084827082e305bc25740fd8af62dec292819d0e6606ca018cb7d0a060a1c1ae8503170e2df414386cf137226ec4de89850fae00c43fa8b770f06195443586d50dae07741a785fd01fa0912018c11d16f2140c5be8287170e1b3c3eb8b7b0a4a2e0c0ce89b9137a2cf43fa8bf516ee1e0c32a886b0b9e1b740ee817b069e019c07e81e703de05c413a82730b76096422c81fb0ea6) (ReplayFast.packedGroup 6 0xf7c0fb88b5056a00fc16e82270c2e07946dc8141035a1fec3fe874916ee28e433180af0c2610842f583f107c600d430841ad8c4e159c2af8fab0ec2169c40c81950f96070c12a8275034903165c2800716f617dc5c18485108e04dc1e0815116ee28e415c8b87149a2df433181fd064e056c2048bb70b16060405280c505ee06b45c2800716f2143c010822f046a0d840df41ad891a15a42b3860712961fec3fe89f1082a17ac27681e5106217cc0d683fe85bb0afc0b78b8316fa2e14003871503e2185c28e8221045e0644381415182a22df415c8b870fea2ddc32a886b05ba214c2a642dd82a22df45bb886b05722e1c32a8b7b0fea0dac59d8a4d05672e140038b790a1e17dc5c1848511d20f9c1ef81fc82a3001c5c28b8316fa09dc689858316f6002c6fb81d508660e0471a883905b60a4c70581091eae0ae47968b771a4e1b341e98645096e1644159839f09663c646dc81af11aa174c1338387009e1da41748f9b045a071c12a81a504ea1f2c10e8fab0eb60c5c07e8f350a7636840a842b3800e344c2c18b7d16f6002c6fb81d508660e0471a883905b60a4c70582b907a6191425b859117063b6443d827104ee04247ab8f2d035e174c101804f0ed20ba478c82131e6a1d6c121c243038e09540d28f9b05650a8e7d582ac81e7206402ec41101e60a8c02e40499032012410942d18f96071c12a82c984ea0692163c5d3052d0ae62bf8b848567087413a42b18b5e081413242af8ed20ab63e582748557040c4bb42a388220f3415642719e5a09dc138839f04e5037e2d884d501bd0a760b7832904fa089c33d429b88220f34151818305b109c676c8b8104e209cc443866084073b645c0881b04050a5e3cd82f084273b64159420383da221c13741ef9032221c178415584ee080a022c137076201120a8c81902830a6c2568ecf042504f60a0815503dd04ee0a8813d02750a1e2c182af16f50a0e5bd889f0561070e7df81c284eb3efc45f42679d9e24020e3cfc7038d07ce13381f284e722242cc42718b2e1662101c5970b3505760ae820284df15d4432426d905e3c8a135c2bf0a9109962d6830684b7117c5c3425991c60b9204fc09f16f906162178b76801b0074006415f824a36e42ae818502be2dea122c2db052d087e41c8113052d057e42e869302bd068e0d1872e8433372c6e68219043d09065c38b11165e146211dc2e304ee091a0decd131b42156c17340659db201945c041b9837a06e43e442158b7219e20fec84705b107be18089fb13e907765c3898514aa252a032c065060d076617a82c6836737dc5bd8d130b0636e41578dff1a4e0d0c0d941b585e6151a0d8c05907d1063e76c87f6824b04945bd412b862e12cc4b340fb8ede1cba030c4010c1210c2018cb8307820f72003c007170e0894018400780c22ce45be800700722e12030c00716fa002c5bd405796fa13a2027cf2d04ee192a003cb85000e15fc5c34007800e2e0c13b8f2d1e322dfc0278b8109823b647618d130b0637dc1c081d516f636e415784d30b1e165413385991bfe063c5be8663140e2ddc69383430d9a112c20f8989036207fc19e885d022e192c7e380610e02368c23080571e42065479a82e91c6a12b42c285af048e00c42a281e680c3001c796864b16f607fc5bf8b8109823b647618d130b0637dc1c081d51b720abc269858f0b2a099c2cc80311c16089414988e51c6a12dc6d186e300ae0b74791887d1e6a0ba40ec831e809f2e14018800700c23f1c5bd818f0062089c12f852b1d8637dc68985831b720abc6ff834316fa38d407d81ff12623b340038b8304ee3cb478c838103aa134c2c788390dd6099c2cc854516ee195c3668d2716fe281c70587df0526006440980fd0ca63eac084804f04c6368c1fd8851119503ee0038b8304ee3cb478c8ec31a26160c6fb838103aa2dec6dc82af09a6163c0188b7d1c6a20e437582670b322dfc08e8545031e2ddc32b86cd1a4e281c1138b791b422e1421b885308da10b4213811b07f62264404842b1f8e14ac76684630fc603ec76d812b13160b441c5812d078215f402785690af60db43438faa83632dfc5bc85d110a601e41ac418f970a001c0d88b81006201840c741af9b722dec5bb86cd090101865bd852b044609bc136800f034e01841f7418f800e2e0c13b8f2d1e323b0c68985831bee0e040ea8b7b1b720abc269858f03622e0471a88390dd6099c2cc8edb0f6637fc0d781091f563d5c0188e0b044a384c1b3864b1f8e150412d818f0d1e12020d8cb850afe36e41a18007170609dc7968f1916fe13040d88ed91d86344c2c18df7070207545bb86cd1a4e2dec09284d30b1e165413385991bfe06bc7d58f571c6a20e408b864b03ba096c02b81b3926207fc1d641b1970a15fc0038b83170a00c40d88007170609dc7968f191a26160c6fb83811d8606bc5bf8e35059a07545bb8b7b07a6134c41c86eb04ce16646ff8db90d9a04247d58f571c160a4c2408e13096e174c76681270ca6192c12d8fc70a8106c65bd852b044609bc136868d001e0e140d3826a835f2e140038e351a26160c6fb81d5035e0aac10188391a4e2ddc36684611d860e0416686eb1d9a24044b084d712ca00c42a28f571e5a2e0c78c8277024e192c3b482e90362001c5c181af16f203f20d8c05704b6079a0d7cb7d0062))) (q (ReplayFast.packedGroup 6 0x3b6c3988b771a4e1b3451a88f107a63b1414a866507c219143d9813702b6175c15a8bcd096e0d9c0b7866102aa206426a8db9035e07c424885d303ca0b3c42083ab012216c414082e901921b0449181e7037209b2137c57f170e29340058b3913022df44a58409170600e430a8227122a001c098856f0cc62dec0ce850f067e2e0402681290e920f8c296862d04de0f045c1426f96ee001c5c1848506d217540f0831502b623440c1840e84db368c11d426396fe011c1c480c70576143c0ce81cb0bae1ad4112825780422e1a0c7c18f16f1091e385804a831f1d740c74025804a2e0a121cb810a56164a11bc6e9016e1a7a065cb830a9e093c06583f884572c445c3421f8912257a0fec981170d06ce0d98b87170604ac38783f883872e1c3fa81150e1e1ba20dfc98111bd06ce5c1854b078a0fe20d8ca4d0f8906b65c18485128a251c1e081fc83532e1c28c8515044e064e2b48b3b091901766fb805c831f0ce4299405d90320174062415d8362056a08ac115170d05465c3871911bd04c65c3898b0ffa147a051c2931c1637dc44f81d50866028a097cb87149a00d424488f90a3218b43ec412589a6087a08acb3b0d49026604c8b7a810316ec4c5812c80fb020403e824881332ddc04c8655000e1b245bc816503ee0fb204cc7f501e2025c08a886b0cde026459d8125025729344744125851a09240b2809f16f104565c2848901e2025c43587f5167620fc1e0818d0afa15ec04c861d16f20f7c0b28a4d0a1223a408a83f881330afc2a6408381060262051c0f901450456152824882272e0c24d82f5127e1f6423541119706122437a410b82b219a4227409981320922011c3550352008a066c195019903c60858b7c80732df40788b8700162ce401c8b8481e315fc5c240ef81e203bc00583f10c6d03ee40d80fa81fb04d4261887081f707b43fc826e81bf013c5c140cd8b4e071c3e582c904a9031e5be810b16f5031640d82970ff22062055c2f7009502465c18f191032037a00bc0171709021605582a880c3042413a40578da60aaa014cf2d04ee205a00fc4430f5d005e19b852301f5002e5c180171db62df45c0801f16f63c645bb86cd1a4e344c2c181250eda00a46d0815d1c6a20e400583ad026a013c00382b9170e214c32a819302221cc443d8271073e36e414981bd103620640ca82e91e5a3cd47058df702123e6c0b58056805304245bd8b7d002e2e0400f8b8517060ae45c3800716ee214c32a81931e320e7c76d800b0d9a38d40d98df703fe36e41a187df1036206468985831a4e04943b684d3107204d402781950226165443d827105d23e6c11680fd1f561f2c0e1825504ea069200fcb85002e2e045bd852b000e0cdc4528b8316f2143c00f8b770052195c15c8b870b9e0f7c1938b3b149a06745be87f510d6024447485210e1e26241fb8b1705b224fc04a8005072e0c2c2228aad0976126424983e9064a019c30d84ed00c2100436b84dd018e1c843a1875d15360d8c3a6825711820b5c25287790c4204c4289402985722e1c00f8b3b1706001c00b8b8116f629345bb891307822df40c687f510d60aca00fcb83000e005c5c0839f1db62ddc3668d271a26160c092876d1b4605743db8b7916f607fc11b8b851c6a045443d8b7d00160b9c40d81ed009e223c16d873104e2007c00b8edb1a26368c3db8d2716ee1b340928b7916f607fc5c08e35022a001c5be800b05ce206c6fb82931c160e7c13682651b71007e0ca82e90572042400f8f9b045a1aec0e3847d04aa02140d280cd0545007e5c18007002e2e041cf8edb16ee1b346938d130b0604943b68da302ba1edc5bc8b7b03fe08dc71a811510f62df400582e7103607b4027888f05b61cc41388f570ed20ba4489801f1f5600a202bc277045a071c12a81a504ea1f2c10e8fab048e218c15840298212169c15c8f9b05a1007e00b8b81170a001c15e822b034200a4095401796fa0ae45c38151002e02444c5898909921fd45bd8a4d16761e443318b7710d60aca00bcb7b05722e1c5be81510cc6031427580571a26160c6fb81d508660e0471a883905b60a4c70581091e5a2e140038b770d9a10b45c18f19036606bc762802104ee16442e9812711aa0a5c325819505d2005c24685671f56169c0e38255025e069200bc1ad1b42143c0c78017003e185c0dc88c910a21d1c1f180350c5a0cfc2428368831f2e140a882b9170e2ddc5be80c5085a008402b8b8316f6198c2758a4d031e245424684090ad211e44a587fd1312119c01a418f8c920ae45be8b8702a2015c5bb8b8304ee3cb478c8e350d9a03140d98d130b0637dc0ea8433107210b476281270c960e0416d859111aa0a4c70581af0ba60a5c0ca82e91e6a2e14003848503ce211c123815b0b5e1ccc0c741ad85722df45c3815100ae2ddc5c182771e5a3c6471a86cd018a06cc68985831bee07542198839085a3b14093864b07020b6c2c888d50526382c0d785d3052e06541748f351b72349c0848007090a211c10282630b5e091c121412f825e09d2062cb8304ee3cb471a8d130b060ae45c3815100ae37dc0ea843310720a4c7058da30586191425b8f1916f22dec0ff87b70fbe099c1c3864b16ee1b34693838105b6164446a8b85033a001c2fb850f149a04245be857d078212142bd8847026e3e6c16a80c50306) (q (ReplayFast.packedGroup 6 0x2e1a085c985170d03d652a8b8681db29645c340db93162e1a06bc987170d03563fe8b86819b29345c340cb962e2e1a064c7fb170d02ee0e9870b10ad02de0f287f316f502ce2bf8b84810f021c0ab409d915212241f980bb01660e52049c09d09dd01ce050802d118901160bf870b076618ba01ac04516fd009611382250c2900865bb8b83078212240648b7d016e00843fd87fd0e92089c050802d16f200940c08825012612340c9840905ee159c5268415036203b43a385c0804b2e0c1e0809709122df405b80210ff61ff43a4802d16f203545c18b7d016e00843fd87fd0e9215fc0168b79004a15a409785eb0025009605b80c916fa00b45bc8b830aa2032c1e08097091200843fd87fd0e92089c2be808b08f60094039802d16f202dc5be80210ff61ff43a480350bd6004a039c0cd17060004106862d02ae2dfc2c581e100e610ec28382690b4903361f185eb002500965c18489147203245be80b700421fec11380a1005a2de4012803500f217ac5bf8847026e03343f94025816e293420480cb1706122451c8021044e15fc0648b7d014200b45bc894b01ae02dc0648b830aa2153c1e0809709120084113857d011611ec000820d0c5a055c5bf858b00e6211c012843b040209a409b81610b4a065c1f280c306e1035e1f180790bd62dfc4238137019a048a06ac3f505ee10542f58012819b189c0f2861281972e0c1e0848901922df405b80210ff61ff4113857f02d2008c2dd83e3006a032c204854f0aa2252c106862d16fe162c1a288470876141c2f7812281972e0c04b862d07e9008605b8a4d019202dc0168b79014221440658617005a2de45be8b77085a0082065c57b021203c40648b7d005a2de47cd857f11fe3cb45c18277012e122478c80b7014221446d086ed1bee075421981e31c6a20e416d857d1c162ddc69380cb01f236e42208201058a191436986490fbe25dc133859101fa09cc02782d5085a097c76286b3052e3eac06640cb97060f045be858b07f206cc37482f70be21c944f8898913162a0c30783d50a92042c3bd877514dd032605b857f16fa1fd40168b79167604b44c4898b0c1e0ee205bc57f170d02b61f18b868143198c5be40818cc20172016cb7d005901d6204869f015201d2016cb7b005a15fc5c340698dba03d2011c0d1004500b65c184770192025c244802d0a9e0352016c0c900d201040fd812908ee2ddc08882bb012e15ec244857d033a028423e80f5028a00b411f4069822204a423b80f100d203245bb82bb012e15ec244808107b6032c193858b05ee02b43fd87fd082a035c064848901e2025c15d84a7011608f423980b681af1f2406b80bd0bc1035e2be80c901e20aec0ce825304c60a2c03c818e815b11dc064848901e204a404b82bb01020f6c193858b094e293409584790326056c23980ac81ab10fc1fc40a783f60aec28483390bde0a4433840a18912035406d84a90876051c17587c301ea133417b80a70c5e050c1db817f0b8e07d45bf4081825211dc040806901922ddc0888a390af612242be83ef026203c45f082270cde0aec04b819d0bb610fc21d832702ca05bc124840901ae147425185ef05c20a7405780a081af05bc0b2843b087e06742d1890f01ae21440c741318b16029c23987c2822304a423b80f100d2032404582bb012e15ec244857d08f606745c0852b096600640888059026e02dc1f783110d7e1f0c1c9816f02e2030c2d14111970214ac0788419069205e41f782de816f094c1ed8163064e1afc0ab80b1814e162a040c57f16ee1fd459d812d016202040648b83091211dc2878847026102c64f889ed13d20324094847717061224040886b0cde025c3fa8b3b016e2e041a5852b0966026408880b111ae10d2088c1310a2204445c18059064e06ca088c4190256247c08883af0a8504c65c180970fea2cec52688e90386247c2ed8130816f208c4f4808101922e0c244809708ee02dc5c187f5167604aa05bc91f02220fe417b80b70bb604c42888697051104c615d819d07be213a040c7f5013d01a62bf80c916ee19bc1aa819b0d16019c3238b81007605a407882bb033a04c406480d1004605a423b816500d22cec3fa8b83010223a404b821e80d3059406480d1004611dc03482350466087c5c1406982ca03245bb864717020344011816908ee04a415d846908e606e439a8b8311b21afc52b80bd00d106e61c4815b00d2064c52a83e3010104c60988b770cde066c34580670a6e06e45c1413184c62e0c2448309026210b446c84090df613dc0e487fb0cf602bc0e7827c83731224098c0d100760aec04b888a80d303c40ad806903261234204867b08521462094c129044a089c30a4129825215fc45d80c9170e18544c0804d0ff61ff41f186810c5a0b4a094cb770372032407882bb002a2e0409480c9008e122c287834b057604c407b8b82826306742eb81cb02ca1ccc0ad412996fe04a45268981167228d42bf856f026223c20dcc4090afe00760df8b86802b005400d801d00d104a62bf8b868193344c003800b0072160c19f850f1bee07540f1857f170e293459c898116f607fc0ce8b7d0cc61dc430a856f0262252c5c18f191c1610cc11384090af6121414989151c6a20e413782db0a560e7c064852b033a2604287804d02520f8c332862d0bae0dbc1be84908193) (ReplayFast.packedGroup 6 0x2e0c2428847000e2dec35d8b850e6614ac5be81830012002c51f8b830072245432a819d019a0b4c0ad85d702e201bc24884d903ca231c0e1827f03a5070e45781c3137a0aca0bec4b902fa3bbc0c18ed903960a243b48f9b1bee075c16d859104a616845be80cd05a6096c32a8b7b03fe36e470586cd1a26079c41d8d27060e15746d187df025e1fdc0fbc1f11d89072e01c82710526057c71a84b7019a002c1698b7d04b6195478c8e0b1bee344c1704183970600e448a8007170a2e043998485030600e46fb81fb03ae09c4219815f0526225c16d8e35096e164478c8edb026a094c5bd8b85170214ac0ce8255170636e40038d13051a07dc1268491011e017c6938343044a031414480168307211c0ad4017802e08ca0becb850af6002c5c18271007224546fb81fb03ae10cc0af8293112e0b6c71a84b70b2203341698b7d04b6001c5c2833f0caa2dec0ce850f04aa3c647058d1305ce28fc004857d07620934047817d16fa2e145bd819d019a002c003817104a22ab40c1838f09b6066a0c1cb8516f606740fb818316f614ac1be84908307060c5be8009001628fc32a890f0922079416e8067118e0b2c3f8895b06362b7c07f81c305c505f632482a71db212e412982eb00162dec13880cd05a62e141c7852503960a940cd817d15560b742f942eb85d62b7c28282f1000e002c5c2833f0caa2dec138817b0202138c0b48281050a0b8c0f281c30a190bc611982e105110bae003844d170a002c5c18485147e22ec5bd819d0a72019c24888470bad0b9e5c18271007224546fb81fb03ae10cc0af8293112e0b6c71a84b70b222e145bd819d000e095478c8db91a262e0476d852b07320e6c1778135121e05c412985ef1a4e0d0c2798225018a0b92170c0c51032174c330889305c23b12172c289046500ee01d80f70bad0b8e066800b05a6077405682b485c304bc0f842df9b722dec1388e3503790b7600581e50d050b5e693830681e737dc07980c485a709fc18141cf84fe073a0d4c27f035106c613f81b0813309fc04c401d84fe007208ac27f02290b4613f801c82a309fc0a841f584fe07d20f3c27f03cd04e613f8138853b09fc14e8b86848309fc12041f184fe07c20eec27f03b9047613f811d170d04b613f812c84b709fc12d42cf84fe2042091c27f0245078613f81e0831709fc0c540e584fe0392164c27f039d0b1e13f88de858b09fc30a425784fe095a0e5c27f0395072613f81c8858709fc5268b86801309fc004404d84fe01320e1c27f038503a613f80e8837f09fc0df41b984fe06e215cc27f10bd0ad613f894c856709fc4a542b184fe18d45c342af84fe1f920cdc27f0335065e13f8196855b09fc3c8419384fe064a0c7c27f031d058613f8160828f09fc0a3414384fe050a098c27f026104be13f812e806709fc01942ab84fe2552094c27f0251044613f8110815b09fc056410b84fe042a07ac27f01e907f613f81fc81b709fc06d40d784fe035a154c27f0681035613f80d4854b09fc19940cd84fe0332065c27f01950a8e13f8520819309fc064427184fe002c5c183c1052a001c24280cd06062e145bd893f16fa0d0443581c90a9a20444ae891f04e10a5632a8b7c84e30afc2fb825d02b5057e0af80391bee09c46d1829504fe34a44088e0a852b0a8c3224271852a00e46fb8d1305862dec6dc81ff04e10a8e1e98b7a852b09fc0af8d29007237dc6898b791b420b0c32288111c15057e5bb80391bee344c366815e80f701ec297422b91260b1a01fc349034d00ee01d803f000d040e6fb8e0b052608aa03fcb811db601fa049c585107501fe5bf8ec500fd01f603e809281bf1ecc6fb810306ce037a148c83b00c30874182806101650a2626a8b8280af36e41418b791b46015a13fc57f1709015e5bd8db903fe015a139c249034909966938264810337dc155808084e3156c081426f857e1b2a136c64704fd098e093810e84bf368c11b425d96f2059444242339f361da416a820d9f563e6c084823283e710cc10641a59e5a12e406f81f3034909560168f5684a73c645c18277021d092670588aa84571914115423f9706059419386e91266162a11ec813127900de5bf8b8305ea24b401b42378da61f7a115ce35096d06a6193815b0dd206a2044c0890f9a185a099cb790576058c39b40558456145418c80db0266015211ac28b104d06962d081a48467169c11941a58b4e0692119c2ad0165071e5bc82bb033a011c28784ca834b0abc059415d845a087413a80b282a72e0419b815c827b053c0a9813c8167069405981c6816f21ac05b413982722e1a0dec0390379068e0d18b84844b03c4173412383ea048a10fc7d5046d04ae2a5812b170d080e2b1867b170d03b61e7821e81d303b407440fb81f6080a062c0c50425087e17b858a834b069412a421587960fba106cdb916f603c46fb825c83f700e46fb8d130b0607520d2c0b3034906c60d88b86813302645c341f596762e1a0f8c215170d07862dc8b8681cb03945c341d38a7e2e1a0e7c621170d072e2e58b8683930eec5c3400980122e1a026c04d170d070e3d68b86837f24e45c341b992362e1a0cdc451170d065e23c8b8683271c6c5c3418f8d222e1a0b0c723170d051e3648b8682871ac45c341318c3e2e1a097c4eb170d00ce0198b8682532ce45c341118706)))) (q (q (ReplayFast.packedGroup 6 0xc8c048820d02f6159c21d843f04d21552024c03b001600e46fb81fb03ae09c4219815f0526225c16d8d131b720a1c0068da10206164478c8b7916fa0334169825b006e00d406481f11d8a049c1298f9b05120b5471a8e0b0212001c3b48233045a02cc13a821d10760c8c02481dd081206b201dc3c1170500de01c8df703f6075c138843302be0a4c44b82db1a2636e414381030b223e6c78c8edb026a094c01b883300da168401d406d9db600e41388d131b720a1c00681031e32031416f8d26807700dc419803903f609c4219815f0526225c6898db9050e040c78c8edb026a0a243b480371066033400582d3055a089c5bd8b850a56001c19b8f9b04e20424116820d016605ec13a821d00763cd420e8413114a21e420d87e8807709c476d8d131b7200346d08b8300720a4c70586cd1bee20ec3ad8f411e86114c22d82051c6a099201bc00b007237dc0fd81d704e210cc0af8293112e0b6c6898db9050e003408185911e323b6c09a8253000e0e7c7cd8b8305a612145be803703ba102469382df018a0a2401d800b05a6077445c810b001a2de406680070e3e1744567889511da23cc0db842707220fc404d81c513a21ba201dc2d51e3200e41388d131b720a1c0068da102063b6c7628661103238d40fd843302be0a4c44b81351f362e0c70586cd1bee042400382df108216c4048822d016606b413a823b043900de0058271001a2dec5be8b79019a0b4c12d860f1192005c01d817b010a00da01dc00b007237dc0fd81d704e210cc0af8293112e0b6c6898db9050e00346d0855b0206164478c8edb026a094c7cd8007073e00ec14482d516fa2de406682d304b619540978e35046608347ab81fd146a0b4447884091d8a19840488841035a1f7a024c00b170600dc0478b7b04e205ec5c28b7d001a2de406682d304b6183c4648035015a214c22380170afa001c242857b1b96251c4a2820f041201b405e80b903b100ee0068e35007209c46898db9050e040c78c8b7b018a06f46934037801a2de45c28b7d006a02b42e28169019a002c169825b0c1e214c5bd852b000e0cdc5c181b50ede069c0ab807b0bfd00d6066800b05a62df412d8655001a2de4074811a802f033400582d304b619540068b79044e03a4472400d970a002c169800d044e04b42be8007170612142bd80cd055a0a5407480d70236088411182ff056a2dec0ce850f006a14ac00b89270076025422e883d0dd1005e01c81fb04e210cc0af8293112e002c78c800d1c6a12dc6fb8d131c16089c169812d052a03a406b811b1126174c13380fd000e00d41cf8da316f607fc3668db91a4e050440c828903ae0b6c2c88253170a088c0ce8255002d00d67cd8b8504aa002c01c8df703f6075c138843302be0a4c44b82db001a38d425b85911e32344c705822705a604b414a80e901ae046c44985d304ce03f412985a11b462dec0ff8db90d9a084c144876903ce20ec16b400d96f62e140ce800704aa3e6c0058f19170636e401c8df703f6075c138843302be0a4c44b82db019a0b4c6898b7d1c6a0cfc25b859100de10242a7855103920b8c2be812116fa01bc20482e3019a002c16982b30392195445d8a3f001217ac006811d0b1a237441880ef006a03340038957033500d64a78adf006a0474004800b147e195441540358f0a142c27f86851356062411c811e801b2df4037840905c617ac0058a3f1176001c5c1848502d2033416982b307b2077401c8df703f6075c138843302be0a4c44b82db1c6a12dc2c8825b170a0cfc5bd81ff033a143c12a8f9b1e3236e470586cd1a263b1401b812704a61684006860f01fe368c44985530ba6141414b82890ed2060c0f3883b1a4e0c1a006c007170a143c5be865500160cfc06682d300de10241718b83090a28fc2f580391bee07ec0eb82710866057c149889705b638d425b85911e323b1409382530aa215f415983d9006e00d40b48b7b033a0954006838f0a0a012401c8df703f6075c138843302be0a4c44b82db096e164478c812704a617ac0b48e0b1a26060c49a828907a208aa024ced90cc20124119817b09c60a041428794801b00e46fb81fb03ae09c4219815f0526225c16d8e35096e164478c8ec5024e094c705817d001a060c14482970ba606ba006c00b1e3200e40fd82710866057c14988971c6a12dc762812702fa37dc0eb82db0b22094c51f88bb000e2e0c2428b85067e143c12a8b7b1db214e43308449009208cc26c84e3001a0402090cb811db60e7c295813504a616840908b7b00ce12440fc875d0d8212ac3bf41218396002c16981dd0caa033400381c3113a04c456788f311de04843c041cb9d8a198440c82890ed2349c1a18225108220ec0f341c39f362e1412a80391bee07ec0eb82710866057c149889705b612dc2c88f19026a094c2d08b7b03fe36e470586cd1a26368c44985d3018a0a243b481e704ca20ea0cdc5fd0c75060e1388b850e662dec0ce8255000e08cc00b84d909c600360b8800d02b501265c2857d007209c4149815f1c6a12dc78c8e0b1bee0a2402481ae82fb002c01c8df703f6075c138843302be0a4c44b82db1c6a12dc2c88253000e2e1419f825516f6033433a86bb0466066c76c8289155a2aac0e58171076901be5c28255007209c4149815f1c6a12dc0fd8433112e002c78c817d000e) (q (ReplayFast.packedGroup 6 0x83401f80cd000a2dfc20482b9056608344708a93031d00fe1938007087e03c404b8b81096614ac2be808b0ace0c5c3b783470a0a01f42bd82b70181006e003800516fe2e140168b7900422e0400b8b83003200dc033814b004e03c409b83c10912025c295857d01420334025801b007600fc1358851119e0db42a880828097001c5c18097064e06a41fc80ed048e0aaa01fc0f1044e02b430b80890dee079413782ca8077001c5c2802d16f200145bf8acf004203345c08b830782122404b84b30f86162c374821105ee234c0c982ab057100de0038017004e2e140108b81005a2de45c183c10912025c259852b0afa022c23d80a1000a2dfc3a087b90692084401d8007170a00845c084b30f7208440168b7917060f04244852b0142001c3a287470556025c013800516fe03340c981a9015a00da01dc0cd159e064c01d80f102de00fc00382bf058212f40df85c2807f0d440ab8169015a00da01dc32702b606a407686e9030227a44f88105036204e201bc85103d1009e0138b81096600dc5c2802717020d2c02c852b071a016c2484037804e2e0402c8b850063001c5c0852b011612cc01f4027800e00845c24017802e0aa404f8b76802f2e140168b788027099c07e8f18800b001c0788017055237dc693889f03aa10cc5bb82931c1607ac06480d5170a025405180f905b600145c18f1900263c6401380f11bee164471a8248804f021412940139e5a09dc46a80210e61001600282771705001604a80051a4e03e400b82a901e2028c5c28b831e32004c0fe8007002e0aa469380f901e237dc5c28e350492028c2458037004205ac5c08edb019a21ec5c18f190d3a025c1e08289035203140374013811e013a002c03b000e00dc69380170552089c0788df7170a1da443f825509162de46d08e3501f209240188db9000e03c45bc804d1706025c78c839f03fa005c1548d271b4203e46fb8e350492028c2458037019203543698013004e1d24762807f00da3b6c3308005012221043ef83c1128a03340d440139a4e36843698b79170a013478c8b77146a07f400b82a901f203c46fb8e350492028c33780d513ea019476d81350026005c1548d2701e2368405180f91bee38d41248b79009a3c6406a80c900ca3b6c09a86d303fa038c07a852d0e3e01b2009c0ad0c1e012c3ef8a07027a282c009878900da21d435b8053029a053c09d404b800e02b476d8f19170614ac19f80c50b62210425983c102620b1c2f6840b00ed00c6796802102d63cd45c08edb026e03341cf8b831e32025c1e08819018a1984762806f02b60c9c01881a90ea603b402580eb0d9500ee1748007170a0264003820d0076005c5c2833f006e228c5c181b50136001c0fe82c708120584045815681370084431800703fa122c0ad832108de087c163409980422e0204acda1005a2e12047c00701e237dc0108e351db6092409a408581e237dc5c2802d16f238d41248135024e01ee0fb8eda80df37dc4a287df0da636e2036c0071db60e7c2458df71d8a198404888410fbe211c37f4065800e00845c2404d800e2e140108b8080933b6471a80f30da636e201dc00702f62e14292833f006e005c15482270042022c11484170ace1e3c5c0834d0d72077c18b84b30ede056c5c1814902da08c201ccb7701c61d1c4298142806f001c5c2802104862e12015c007056e081c0a28234802f00dc5c28b8300722ddc337803b10a200ac024801702b6090c003802117090126003802b00722ddc337803b10a22e1429583371706126c04b80cd006e095c04f8acf0092000418883c305e61f6415782a301b602ec013860f0556183412c85ed02a6100c14e4049800e00e45c288a307dd00ae00382c500722e0c24d8097005602940d9856907821b7a01dc007058a00e45c28b830936025c01b8b79038217dc0b2815b064e02940d9856907821b7a01cc007170a00845c04037800e03340894035800e03c4083827b024500ae2208b82802f026430b4007800e2dda006c327090d002e0f7826701fa0a22004c1ed04a5001e00580391bee07ec0eb82710866057c149889705b6344c6dc8287001a36842ad81030b223c6400484b904a62e0476c8b791f362e0c70586cd019a0b4c5be8e35006a096c06481f11d8a1984079828905aa349c03285b1006e005c0038b83090a211a00bc01700160b4c5be800d16f2033412d82711192183c0ee84090caa00245c08a3f03ca190478c80391c16344c6dc8da10ab60a1c0818e351db200d406481f11d8a198407986cd052637dc69380650b6207ec0eb843302be225c16d85910972094c7cd828905aa2e0c084800704ee0f0414d81ad10fe08ec0ae401796f609c45be80170fa22dec0bd8b850a4a00345bc8b7d019a002c169825b00122e0401a80c903e215f42bd8007067e2e0c14783b1026e0ff401584fd043500de05a820c801300e41388d131b720a1c006810316f2002c78c80cd05a600dc0048b7d006a096c06481f11d8a0a5c16f8d26801300ec00580391bee07ec0eb82710866057c149889705b6344c6dc8287001a368408185911e322de45c28b7d019a0b4c12d8037006a03240f88ec5024e094c7cd828905aa002400b86551c6a15f40038b83090a15ec1cf8b7b1c16349c16f879b00923d5c0fe82d1009a1d243b38241019604f417b80530b16) (ReplayFast.packedGroup 6 0x1c0078b770012368437680f11bee07540f18b7916fa38d40668b831e32122441f83c104ee006c0f98d27107203e416d82490b22005400c8005000e00c40048b791706003c71a801b01e207cc41c8da10dda37dc0ea81e305b6122469380f90492164413b883f1e32211c00b80f11c6a37dc6d08d2701f209240088012802f043c1198005000e00245bc8b7d170612240788847003638d46fb8da11a4e03e4124883f1e322ddc027828905a6005c0088036802f0014003800916f22e0c2bd883f031a0f0404b84890afa14ac0458851002e06cc0d3836c80333b0c09382630466013c14482d304b600ac208843d043e20642c58661008a0062015c0311c6a368469380f9049209dc093826304660a240088296803307c476d4015800a00c40038e3500122de45c1801b01e207cc41c8da10dda37dc0ea81e305b6122469380f90492164441f82771e32003c5bf8ec5108e049c13182331d8a38d46d08d2701f2092414482970023001c71a80d90ea636e41028236801f001c2598b85019a0d2c2be800f17061e9424480970782218c55680b90af6005400280070af620fc06883c101e2025c24487a50afa022c0048b79011a13c42ff854705ee1c9420486e90022092a00ac15b00b200ac06983a701861cfa008c2b70321003e003800509a220fc5c1400997062e14066800701e212240078009056a191c204830902c60be434f80970dd2087c2be8165033a14ac15d8733094e056c1f7803f0082115c054833909bd002601880071c6a005476180f1001e349c44f8df703aa078c166819d0a560d2c5bf809709122df45bb86470576089c15480c9037210cc41c86eb0e66074400c8001079619ac056804d05a6129c20482b31b72002414184ab0492012c008877f0bda02fc05840118466011c76d893b0b1a26f44304009800e0d2c00c857d01e215ec15d82270b921d745be8001015a004404b81b90c8e1ccc0e880151d8638d4693889f1bee07540f182cd055210cc41c86eb0a5636e4141824900a6001c71a80f11bee227c0ea8433107200547618db9050609244b9852b069615f42bd875d03c60b343758b7f16fa2ddc0ff86471db6130c03c8da30da61f7c3cd8009005a3c640054053808e012c016404d800e0f2c008834b05761dbc2a382ed12160bdc08387c908121bc2025cf1904c5011e00380151d8603c45be82a91c6a37dc69382830492198400c83cb0e66227c0ea84331072025c15d81b9044e2dfc24480470da6368c5678f19024e0a2440c823f0f7e1922023c0f11c6a37dc124897303fe1f7c07d804385123c64062402d80620674119876f0d66141428485ee8033001c007826d000e001407887330576089c2e4857b0a56025c2448163006a1f2437383d90afa02e40bc80190956115426687bd01b2001a00cc28b030d003e003819d0a5603c404b82bb16fa00640078227005a06e41e084b3062208f2016c26d02c606643e484fb0531003e003857d0c8e0f0425980f1003215ec0ce852b069600545bf809709120aec007855f177e181c0cb802d0fb201d4184843b080e0bdc48581650d7e073c01580a7155a082c5c8400f801e059427c8732801f001c1e080f10afa12cc2bd819d0a56191c15d87330f920fbc188800f0f8609841b64015800e122432382bb066a011c00a822704420fbc17c82f30d3e2e140ce850f0586010c15a82a30ad223ac3dd84f8802b001c07880970fa600545c2800701e20aec2e4857b05de0e641cd80410afa2e4200ac007008e191c15d804b170a001c07880970fa6011c19a8923000e12241a580470a1e03dc07882c30576212417b801502b61cca025cb85033a067c42481330bee1bf417c8086808304fc003403f800e2e0c04b848908ba08541bf403b81aa199a01bc0c901aa031403d8296806b05440034003819a2df415481f50392000a019c2831b71000e0038033170a2e0c06381ab16ee0f0404b848907ea0fe41678007087610fc17b8b79057615ec1848165064e000c02085fd039e144429a857d042d00ce5be82a9069d00c67ab8005800a2df2016c6e904061b7a013c7f7004b3c6440c8091052100860388288803b01c4014401b800e2df40028b7706960d6c0c68146802b001c04b828f1232005200bc0071706025c24d812b125100165bd8b85002e00145bf8b77005a2de40188017003a001c0028b85002e2dfc5bb80f1005a2de401287350cde07f401384090042001c2048017000a2dfc5c2802d16f22e0c244834b0a5600940788735004e052c033801b026e087c237809c804300840038b8309120f0410f4021826e093c15f8033004203542bb40319702078403c80ad0589008601a812c8037001c12781db057e037200bc0071e5a005c70580f11bee0a4c0f580051d862dfc5c2802d014200840458b791b422e0476d8e350dda2ddc1668b831e32075413b843310721bac46a801b035600c40d385e900ce07340008f9b0296349c6e58db9015a033407c86d300e60a7c01b827f00a900de06f87df010221d442a82d5032a3cd41b282fb00c1006e0038f2d170a00845c0802d16f23c645c18277000a3b0c00b8e0b01e237dc14981eb1c6a0b346d086ed03aa10cc41c86eb11aa006476d847b004e2dfc01b806700be052c69380f90492023c330804f00361d146dc82ab0da601740ca82e90076))) (q (q (ReplayFast.packedGroup 6 0x2ddc4358185000500060098007002e2df45c18097091238d45bb8d270022003c51f8db911760b4c066800116f236843a2874708ea1b4c08882b30dd2003400c8947128a0c9a00cc01f0fbd0036004801716fa001c00a8031170612240088b85001a13440078b7b0a4a00045bc8475019a0b4c3a2874702220acc34f81ab09be3e6c71a8d27113e075401981251e32134c41c818d004204d412985a11036002c1af83571d8a3bbc0134001802a0024003803116fa005c5c28011001a003c5bd8f9b1c6a349c44f81d50066049478c84d310720634010813504a6168406682d30a4a05ec6dc84d101a2033c0d081ff07ae16f4000874f0016096c00c801316fa2ddc51f82a910d61f3c001806b021a0ac200cc60f04bd002e00a8013001200c440d821300161da40498060801f349c0198e35031a008400a80310012001c00b80d1001e002400b8b7d1e3238d4693889f03aa00cc0928b8304ee3cb446a84d310722ddc0c6801b0039003e1f7800f1b72349c00c8da10da63c6471a889f03aa00cc0928b8304ee3cb446a8b7b1f36168400685670782134c41c8b77031a122409a804f0ed2018401480710426211c238814700c60e72010c01716fa2ddc00dc24910d6009200cc0c7000e2e1400881ab001e00342688b7b0a4a137c0bd8b8307820344067875f023204041eb81bb0bc62dfc06680ab0611003e0048017000e2e140068b79170606843178f191c6a349c44f81d50066049413b8f2d11aa134c41c8057003900360038b8309122e1400c8b7b001a00240188017002a003c78c8e351a4e227c0ea8033024a2e0c13b8f2d11aa134c41c8b77031a051c1198249026a013a006cb79026607042fb862f02ca003200cc031002e00245c1800f1c6a349c44f81d50066134c41c8f19022e013c09282771e5a2354119400f8026005400b8b7d0062002400c8e351a4e227c0ea80110066134c41c81251e322e0c1698b7b1b7203340f0825b0c1e2de46d1805703fe1b4c43d8135001e1f7c12982a90466006c0104019800e00c4004801716fe3eac71a8d27113e075401984d3107204945bb818d170a3c645c18019002e00545be8007170a2dfc19f8ec51a4e00440198e351706122400d82a901aa0924330802d002a005c003803116fa031c0048e351a4e227c0ea80110066049478c84d31072006c1548249026a094c70580c9044e2e140998747022200d41198da100920a22016c62f00020bcc307885a80333e6c08480cd00320bcc3178133028e09ca00cc017000e2df4018800916fe3e6c5c183c1170a0cfc71a8d27113e075401984d3107204942448f190d3e18ac08a801903490096009801704921404001401b800e2df41698011170a2e0c074812b003618bc09980cd04b6183a00dc0071706025c4484011802e00540638009000e2df40188d27113e07545bb8e35170612245c28f19003621ac6dc8e0b08660a0c41c8125049204d4129801106a600fc00a8017001200c45be80131c6a349c44f81d516ee006c6dc8283024a3c6443584331072092409a825316f63e6c2d081e5170a05ec292802d16fe3b0c2608661006e251c017819d1b421b4c3ef8585004900de5be8007006e2ddc00d886b170600441e58b8506a613441768b7b03ca025c24481370082001c5be8b8300220f2c5c2835309a20bb409b8b77003621ac5bd817b03ca1032020c3f902521f440668227039100fe01f8015006200240038013019a2e0c1e580011e3204d404b8489046600741448a3f05a601c417982790d3e0acc06b81c916fa004c00480c9015a1a6440085eb099d00fe5bf8ec505e619843158b791b4201241448232806f0054004801716fa00445bb801b1c6a349c44f81d51b720a0c0928f1910d610cc41c8249026a094c00e402d9706004415e8b848023001c5be8b7700362dec43581e501a2033c5c2862f07de069c0ba8011034214940bb802f02ce1ca4073802d16fd004600a801716fa00240188b77003638d4693889f03aa36e414181251e3221ac2198839049204d41298037000e18bc06883ef00362e1409980e50012005c00a803116fa004c00380c7170a04cc5c180e102fe2ddc5bd8e351a4e227c0ea8db90506049478c886b086620e4124813504a621ec0078233009e00440f881630a1e0e244b887c8806f01c4172402d800e2e0c244884702e5004600a800916fa001c00b8b7710d638d46938db90506092478c889f03aa10cc41c8135051201c45c184891b42211c008401b96fa002400380171a4e227c0ea81e316ee38d478c8b8305420aa42198839048a00b4317801b1e5a09dc46a801d04920a0c6dc401d802a00c40048f9b0b422e1478c8b83026a013c3b4823300c20af400e402d96fa001c00b8d27113e075415082a9086638d441c8b77170a006c0158789026500ae00b803100123e6c78c889f03aa078c2198245170609dc79688d50b422e1408b804f0ed208cc03081a100520064038401b8542006c0048007002a005c5be8e351a4e227c0ea82a9086620e46dc8283049221ec5bd81e3048a03440678b83170a07fc015833f0202003c3ef86d30f12368a015cb7d0026032406a8b7f03c216340ac401b8f122de200cc0171b4203e471a8248802f37dc063401580123b62009cb810011003e01880fb10360554119804280132dec5c280050062) (ReplayFast.packedGroup 4 0x8bc0344011800e001400780cd17062e1400086ef01161224008801b001a101420484870ca2062a00dc293002e001c0188009018e0054008800f1f362e145fa80031c1607ac5c180011a4e227c0ea84331c6a20e412283c104ee022c04b84891e323cb446a8b7b1b7216841418249026a00740278157034e1da4119816900461ffc03085670a4a056403380290426006c0048013002e031c00388b71706122442380cd1c6a2e140008b77078220b46938003159e1a6444a8379063629fc4a8863b05921bfc20487df06120ef200dcec50cc203cc3698da1034613642738171079100665be82d304b500461498b7d002600c400b80091f36000c70581eb1706349c44f81d5086638d441c824516ee3c645bf811703e2094c02785a10ed236e4030828300520924038400f802e2df400980cd0006349c44f81d5086638d441c8b7702fe003c0038db916f605d4110817f170612244238011000a001c5be8b83019a2e140008b770dde003421184250812250c01c818a80230a4c00a80310012005c5c18f1900062e14693889f03aa10cc71a88390506092409a804f0ed23e6c70581eb048a094c2d08221046601840d084170052368410282370425003e5bf802b05a6096c0f8400d800a001c0008b83012e12245c283c105fa1bba001c01316fa)) (q (ReplayFast.packedGroup 3 0xc400480171e32000c5c18b850002349c44f81d5086638d441c800f1b4603e4124813500e20a243b48f9b1c1607ac12282530b422de42bd83c109061bbc25a800b00c200a4006854f1b72086411b400f96fa2ddc00780c90e8a214c28d400f800a001c1498017002a004c0188b7d0012003c0668f9b170a15ec0018e0b03d62e0c0008d27113e07542198e35107209145bb8489078220b437784b50116025c78c8011007607945bd8db90506092409a82530b42006400e804f02ae069c3b4823300a201842b3817b0d6600a413e8201015e0fe427a807116fa001c5c18b8500022ddc5bd8023012e1224423803d016e) (ReplayFast.packedGroup 1 0x140038b850af62e0c00084890782120c37784b5001e2de415d8003108e2dec0ce825d038e17dc2a782d880070a4c0028007002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004a0001000000000400020000000080000100880000004a0000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004a0001000000000400020000000080000100880000004a0000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004a0001000000000400020000000080000100880000004a0000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 55, 58, 87, 91, 100, 123, 157, 174, 212, 229, 231, 234, 250] 0x40004a0001000000000400020000000080000100880000004a0000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j9.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
