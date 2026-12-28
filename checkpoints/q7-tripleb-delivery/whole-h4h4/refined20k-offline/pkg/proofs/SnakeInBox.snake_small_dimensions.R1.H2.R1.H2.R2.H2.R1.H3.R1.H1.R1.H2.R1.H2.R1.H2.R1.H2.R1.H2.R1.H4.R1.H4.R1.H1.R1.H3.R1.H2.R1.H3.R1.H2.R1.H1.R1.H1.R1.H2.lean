import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16bed029c)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xa21342280d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21bc2782f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21642b849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13623445883) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xe616c2b853) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc39867) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a23346284d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1558fa)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1621c418811) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61dc39863) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1742d855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x11318f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2ec5989b)) (.fork (leaf 0xbe1642b847) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c53867)) (.fork (leaf 0xf61cc2d83b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c64851)) (.fork (leaf 0xf61b43582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5602c)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [8, 56, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x176ee65ca)) (leaf 0x17a2c4568a5)) (.fork (leaf 0xde1442784b) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021c437851) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1aa1642a845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021e42c839) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12a824))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ba2744681d) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2b9)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc214426811) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b633c668cb)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee15c23817) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2022043f841) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12222408809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150870)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x19a1742680d) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023045f8b1)) (.fork (leaf 0xc21642a849) (leaf 0xced96242))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13a2444688b) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba15429815) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023846e8d1)) (.fork (leaf 0xee19c2b837) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1be3446788f)) (.fork (leaf 0x1ce1a433863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15787e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xe214427849) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe618c29833) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce33c63847)) (.fork (leaf 0xba1542681d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16228448889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ae1642b817) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2402803004003004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1538f6)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xde17c2784b) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca354648c5)) (.fork (leaf 0x1b616c2981b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023c4768e9)) (.fork (leaf 0x19e2444788b) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822e45a839)) (.fork (leaf 0x1aa1d42a815) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ce19c23827) (leaf 0x12b826))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023c470881)) (.fork (leaf 0x1822844e899) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xae15429813) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ea1d439835) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d633c658c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae2644b893) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1de3ac658ab)) (.fork (leaf 0x18628c41803) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235469855)) (.fork (leaf 0xe21b42682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xda13425845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14f8ee)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xda1442680d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1141bf)) (.fork (leaf 0x1b21642b849) (leaf 0x121892))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19623c45883) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1a61cc2b853) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1141df)) (.fork (leaf 0xee1cc33837) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3344684d)) (.fork (leaf 0xe619c31843) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62744d88b) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15687c)) (leaf 0x16e2d459893)) (.fork (leaf 0xe21442784d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b634c6589b)) (.fork (leaf 0x1e61ec39863) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ce33c638c3)) (.fork (leaf 0xc21742a84d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1762cc5589b)) (.fork (leaf 0xb215c23817) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10817b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d61bc35863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x6704e)) (.fork (leaf 0x16629451883) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1528f4)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x19e1bc2884f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61dc3a873) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1722dc54839)) (.fork (leaf 0x1aa1742a815) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023fc70881)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x63e)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1a214426811) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21d439835) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16a2744c895) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de3b47586b)) (.fork (leaf 0x14622c41803) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(finish h)⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x173ee02a0)) (leaf 0x17a2b45582d)) (.fork (leaf 0x3303605009a1282200c) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1bc2782f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a631461883)) (.fork (leaf 0xf21642a819) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da394668ad)) (.fork (leaf 0x13a2344580d) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba1642a815) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e43b839) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be33c6588f)) (.fork (leaf 0xee1bc33863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x18ff1862e)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1a214427811) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a232462889)) (.fork (leaf 0xfa1742681d) (leaf 0x12681c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xae14c23817) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c72869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1548f8)) (leaf 0x1622b454831)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf61dc39863) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2ec598ab)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3686b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x85)) (.fork (leaf 0x1c22844e891) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xb615429813) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1d633c6584b)) (.fork (leaf 0x1021842f851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x111197) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1822f45a89d)) (.fork (leaf 0xb215c2a849) (leaf 0x120810))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15226444809) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x10716d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16ced229c)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xda1742884d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac3382f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1b21842c857) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13623c45883) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xe615c29843) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a23344684d)) (.fork (leaf 0xd619c31843) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x112a23)) (.fork (leaf 0x1b62744d893) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1857032aa)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xa213c26849) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c6985b)) (.fork (leaf 0x1e61dc39833) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1742d84d) (leaf 0x12589a))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ae17c2c857) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e234467851)) (.fork (leaf 0x1d61b43582b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5b036)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1776e75cc)) (leaf 0x1da2b44682d)) (.fork (leaf 0xde17c2884f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c436851) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b617c2d853) (leaf 0x123816))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19a2744680d) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1822e45b839)) (.fork (leaf 0x1aa1642a815) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea394628a5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ce19c31827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc7e881)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2bd)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xe214426811) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b6334658c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ae15c23817) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d239454869)) (.fork (leaf 0x20220438841) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b635c69893)) (.fork (leaf 0xe21b43584d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b452825) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 56 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x172ede2a0)) (leaf 0x1622b4558a5)) (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c63897)) (.fork (leaf 0xde19c2782f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21642a849) (leaf 0x122814))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x19e32c6388f)) (.fork (leaf 0xd219c23827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023f4768dd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18bf102ae)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xc214427811) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1101c7)) (.fork (leaf 0xfa1742a81d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a625c49883) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ae17c2b853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e6f52a6)) (leaf 0x1822c4568a9)) (.fork (leaf 0x19e1bc27847) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61d439863) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca33462845)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1722d44c839)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a433849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x109147) (leaf 0x20238460881)) (.fork (leaf 0x1422744c821) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xb615429843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b633c6588b)) (.fork (leaf 0x1be17c2781f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x104139) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15224444809) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea35469895)) (.fork (leaf 0x1da1b42682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722a453889) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 58 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16fed829e)) (leaf 0x1d62b45588b)) (.fork (leaf 0x19a17426845) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ae34c63897)) (.fork (leaf 0x1de1bc3584f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023045f8bd)) (.fork (leaf 0x1b21e42c857) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1962ac45883) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe616c29813) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1dc33857) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c6588f)) (.fork (leaf 0xe61ac31843) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762744d81b) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1887092ac)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1a21442784d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61ec39853) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xc21742681d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14224446889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1642b817) (leaf 0x11d88a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43d86d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61bc3582b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2102202402803004)) (.fork (leaf 0x16629c51883) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 54 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 61 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17aeee2a4)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xde13c25847) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca31461845)) (.fork (leaf 0x1b616c2984b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de39c6786f)) (.fork (leaf 0x10e18d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1aa1d42a845) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce1dc33847) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023f470881)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x16a2944a835)) (.fork (leaf 0xae15429843) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d439835) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d63346588b)) (.fork (leaf 0xbe15c2781f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 57 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1518f2)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x3303605c0a013425044) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c4b857)) (.fork (leaf 0x108a0f) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a631c61883)) (.fork (leaf 0x1b617c2e85b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15a2744888d) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xea1642a845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021e434859) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023fc778df)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2b5)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xe214426849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d234464889)) (.fork (leaf 0xc217c2b81f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ae15c29817) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043f879) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 2 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x181efc2a8)) (leaf 0x1622b448831)) (.fork (leaf 0x3383705009e1282300e) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19e324638c3)) (.fork (leaf 0xc21742d84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x11018f) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61cc3585b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61b435863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x87)) (.fork (leaf 0x1822844e821) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x16e2cc53837)) (.fork (leaf 0xe615429813) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d636c6588b)) (.fork (leaf 0x1021842c851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xb215c2a819) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1922a444809) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba35462895)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16c6d129c)) (leaf 0x1762b4558a3)) (.fork (leaf 0x19a14426845) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba3544a855)) (.fork (leaf 0xde1ac3384f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc21642b819) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15623445883) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2dc53837)) (.fork (leaf 0xb615c29813) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39857) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da374688cd)) (.fork (leaf 0xe61ac33863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762744d893) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x184f022aa)) (leaf 0x10e1b1)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c698cb)) (.fork (leaf 0x1e61dc39853) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ce33c648c7)) (.fork (leaf 0xba16c2a81d) (leaf 0x12581a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e634c59873)) (.fork (leaf 0x11718f) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17e2ec5983b)) (.fork (leaf 0xee17c2c857) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5702e)) (.fork (leaf 0x1141a1) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 60 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1776e72a2)) (leaf 0x1da2b45288d)) (.fork (leaf 0xde14427847) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c436869) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1aa324628c3)) (.fork (leaf 0x1b61742d81b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15a2744680d) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822e45b899)) (.fork (leaf 0xea1642a815) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da394628a5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ce19c31847) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2bb)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1a21842884d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe17c2d857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239464869)) (.fork (leaf 0x2022043c871) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(start h 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1508f0)) (leaf 0x1d62ec5582b)) (.fork (leaf 0x3303605c0a01342200c) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b21842c855) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2444688b) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x129822))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1578fe)) (leaf 0x1762d459833)) (.fork (leaf 0x1a214427849) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61cc31853) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a625449883) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xbe15c29817) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17def42a6)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x19e1bc2784b) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235464859)) (.fork (leaf 0xea1cc31833) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ca354668c5)) (.fork (leaf 0xf616c2581b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023c4768d1)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722d454839)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a433849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x107147) (leaf 0x2023c460881)) (.fork (leaf 0x1c22844e899) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1722dc598a7)) (.fork (leaf 0x1a615c2a853) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xf21d42a835) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d636c678cb)) (.fork (leaf 0xfe17c2781f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13224444809) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1b42682d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xde13c1780f)) (.fork (leaf 0x10d1a7) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 58 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16f6d729e)) (leaf 0x1762b45582b)) (.fork (leaf 0x19a1442680d) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be3646b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x118a2f)) (.fork (leaf 0xf21642b819) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15626c45883) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xe616c29843) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1181df)) (.fork (leaf 0xee1cc2b837) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe619c31823) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e4748b9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1568fc)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xa213c26811) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b634c6585b)) (.fork (leaf 0xf61cc29833) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19e31c61847)) (.fork (leaf 0xc21742a81d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ae1642b847) (leaf 0x11d80a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021f43d875) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x10e1d1)) (.fork (leaf 0xf61bc3584b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x79072)) (.fork (leaf 0x15629c51883) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a6ed2a4)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x19e1442780f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646b899)) (.fork (leaf 0xee1d439863) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b617c2d81b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f22e45b899)) (.fork (leaf 0xea15422815) (leaf 0xb5563234))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ce1bc33847) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x2023fc60881)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1722d44a835)) (.fork (leaf 0xb615c2a853) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d439855) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b63346588b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac658ab)) (.fork (leaf 0x18622c41803) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b43582d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba1340e80d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 57 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x151872)) (leaf 0x1da2b45588d)) (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19631c61883)) (.fork (leaf 0x1b21e42c855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2b44688b) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1722dc5a899)) (.fork (leaf 0x1aa1742c855) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e43a859) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be33c6584f)) (.fork (leaf 0xde19c31847) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ba2844e81d) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2b3)) (leaf 0x1762dc59893)) (.fork (leaf 0xc214426849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d232462889)) (.fork (leaf 0xc217c2b84f) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a2644a893) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ae15c29847) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2022043f87d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b635469853)) (.fork (leaf 0xf61ac2582b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(start h 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1816fb2a8)) (leaf 0x1822c456831)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xba15426845))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61dc39833) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x10f1c5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x10d18f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7)) (.fork (leaf 0x14227448821) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1722dc53897)) (.fork (leaf 0xe615429843) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3746689d)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021842e859) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21642b855) (leaf 0x120890))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19226444809) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xea1541a815)) (.fork (leaf 0x1722c454889) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 59 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14f86e)) (leaf 0x1762b45588b)) (.fork (leaf 0xba1442680d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf21642b849) (leaf 0x121812))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15623c45883) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xe615c29813) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xee1cc33857) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19a3144684d)) (.fork (leaf 0xd619c31823) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1762744d88b) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x185703604)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xc21442784d) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6585b)) (.fork (leaf 0xf61cc31833) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae33c638c3)) (.fork (leaf 0xba16c2681d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10813d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xee1642b847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac3184b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5d03a)) (.fork (leaf 0x15629451883) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x152874)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xde1442780f) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b617c2d84b) (leaf 0x123896))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1aa1742a845) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de37c6784f)) (.fork (leaf 0xee1bc33847) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023fc78881)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2bf)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1a21c42884d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d439855) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d6334658c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa25449815) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3b4758cb)) (.fork (leaf 0x12622c41803) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b635c69853)) (.fork (leaf 0xe21b43582d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x19222424809)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1736df2a0)) (leaf 0x15a2ac5282d)) (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19631461883)) (.fork (leaf 0x1b21642a849) (leaf 0x122894))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2744688b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1aa15429815) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e43b875) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ce1a433827) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023f4768bd)) (.fork (leaf 0x1422744d895) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18c7112ae)) (leaf 0x1e62d459893)) (.fork (leaf 0xe214427811) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d232463889)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16626c49883) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xee15c29847) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3783f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2b4528a3) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x154878)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca35462845)) (.fork (leaf 0x1b616c2581b) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1b435863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5)) (.fork (leaf 0x1822844e891) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2e45b897)) (.fork (leaf 0xe616c2a853) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21dc39867) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1d633c6588b)) (.fork (leaf 0x10aa13) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21642b855) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d632c5586b)) (.fork (leaf 0x19224444809) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea35469855)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xba1540e815)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1706d929e)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x19a1b42e84d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ae34c63857)) (.fork (leaf 0x1de1bc3582f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023045f8b9)) (.fork (leaf 0x1b21642b819) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xea1742a853) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be344678c7)) (.fork (leaf 0xe61ac31823) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x10ea1b)) (.fork (leaf 0x1b62744d81b) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x188f0a2ac)) (leaf 0x1762d459893)) (.fork (leaf 0xc214427849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61ec39833) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1742a84d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16224446889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1662ac51883) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x153876)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x19e13c25847) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646b899)) (.fork (leaf 0xf61d439863) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x114a27)) (.fork (leaf 0x10f18d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f22e45b839)) (.fork (leaf 0x1aa15422815) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ce1dc33827) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023e470881)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea2d44a835)) (.fork (leaf 0xe615c2a853) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ba36c6689d)) (.fork (leaf 0xea1cc2a835) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2644b893) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac5586b)) (.fork (leaf 0x18624c41803) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e636c69893)) (.fork (leaf 0x1da1b43584d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x176ee62a2)) (leaf 0x1da2b45582d)) (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a632c61883)) (.fork (leaf 0x1b61742d84b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19a2744888d) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1722dc5a839)) (.fork (leaf 0xb215422815) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021e434839) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de33c6584f)) (.fork (leaf 0xee19c31827) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2b7)) (leaf 0x1762dc59833)) (.fork (leaf 0x1a214426849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19e334658c3)) (.fork (leaf 0xc217c2781f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2022043f861) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e635469893)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15587a)) (leaf 0x1e22c456831)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba36c6985b)) (.fork (leaf 0xee1cc31833) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae324638c3)) (.fork (leaf 0xba16c2a84d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x11218f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c638a7)) (.fork (leaf 0xf61cc3583b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233c66851)) (.fork (leaf 0xf61b43584b) (leaf 0x12c828))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4e01c)) (.fork (leaf 0x1c22844e821) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2dc53897)) (.fork (leaf 0xb615c29843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc2b837) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d636c6584b)) (.fork (leaf 0x1021842c821) (leaf 0x128820))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722844c889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b21642b855) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x11e23445883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ba35462855)) (.fork (leaf 0xe21bc3382f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e922aecbc10e422c44414455787a20f2c17d43d587ba0f522aac34310aa1f5c3e8454b96b62d1a2a0c3430fae20143e8453384860c7a296c31f18620c62292c4fd09f20c1228ec2151785146e5a58bca8a272ddc5e5450d8f522efa284ca7d15062f5a280ca250a011416245848d05f51406513831089cf1eb45df43d587aa0bea270c135026e0c1226fc68b014e0aea26ec68b0cb1133e4e789d305f91336243848505f511d623c847505f513260438104898711f423d82fa8983159c2ba84b1939a295a256c44508960c12255d05920d10eae1d58eb889530eac75b449d87563ad224bc3ab1d6512561d58eb086d70dac6e5446786d63722231c36b1b8d11661b58dc488a70dac6e1437586ea36f2228c3751b75113e1ba8db8886b0dd46db443386ea36d21bcc3791b3d10be1bc8d9c88570de46cd442986f23662206c3791b2d102e0058d8e88130e1c69f43ef870e34f21f6c3871a750fae1c38d3887bf0ddc68e437f86fe34321e3c37f1a150e061c08cfe87130e0467e437399de0e241b98ce0878b0e2466e43c3977a254a1e0cbbd0e710efe5de8736877b2ef439a43bb97721c9a1dcc0a9076f15b409343b589060bea1d9c3350eca27643ac43b19d963b341d7c3af17910eae75680011d5d0ea61088bc28063049c018812c874f2f0c1cdc05917910e66043807c80c71054031841c87072f044178c6110590df668a80951a2d0de66c983431b290dd66d88db3031f2f0c0c743719b42304c6d1436f9b9a373c1b6c1c717850dae6df83471b81038e3c680e3178d07a66c08d7f1ab2303c6ad400b801635bc6be400b873207a41c38d41070a34cc1c18d2306fe344c1b7836d06e20dd41bc836b0016419c8328ca28017002c658436b86d632fa1bcc37919910dd61ba8cd686e30dc4673436d86da33da1b7c37d1a0907a61c3838506ee0dfc1c08d551aae350c6a28d3f1a5e34c46928d1f1a1a33fc1cd837306de337c6708cdb199e07a4666439b99de047c6744399870e0e141bb8d6b1ada35646ad838d1aa234fc6988d1d1a2a2fe468b438d9ab635646a18c071a890e261c48ccb066233321c4c36f199d0e1e69a83451a6d0e161bb83831a410dde1c2838706ee0dcc1b78cf119e633ac66f8ce119b6333c0f38ccc870f0e04680438586fe343a1c1c38307020df4681438386fe34421c0ccf9000633ea1bfcd07066a34221bec36d06ee33d21b6c37106da33921b8c37506e233521bac37906ea331a1bcc37906fa41948318ca086fb002c657437986d632f21bbc36d06e6338a1b6c37106da334a1b8c37506e233121bac37506ee418c8308c9e86ef002c656437586d632ea1b9c36d06de33421b6c37106da330a1b8c37106e6418482f8c9c86e7002c655437186d632e21b7c36d19820dbc1b8905d20b632621b8c00b194d0dbe1b58cb486db0db41b7905f20ba326a1b7c00b19510db665b836b977632ca005cbb7194900260048c5f00150da60048c5d00150d660048c5b00150d460048c5900150d260048c530015001e0048c39001500160028be7000d0d1e0028be5000d0d160028be3000d000e0028be1000d00060008bdf00050d0e0008bdd00050cd60008bdb00050cc60008bd900050c465de8bb917a50c165dd8bb717a10bf65dc8bbd179d0bee5db8bbb17990bd60058bb500110bce0058bb100110bc60058baf00110b9e0058bad00110b565d0800a85632e7c00542ab973a002a14dcb9700150a66549800a852b2a3c005428d951a002a144c95b000d0a1648d80028507245c001427f9226002a13cc911001509de487800a84e71ff400342718efe001a137c77d000d09b63a8800684d71d3c00342698e9a001a11fc749000d08e63a38006846f1d14003420f8e12000a102c707000507a6380800283cf1bfc00141d9800e1bec00241d7800e1be400241cd800e1bd400241a780061bc400041a580061bb400041a380061bac00041a180061ba4000419f80061b9c000419d80121b94005419b8dae00220ccc6d10011065e3658008832b1a8400441938d3e00220c8c69d0011062e34d800882ff1a5c004417d8c4200220bcc61f001105de2bf800882eb0f140024165878600120b1c3c1000905861df800482bf0eec002415d877200120adc3b7000905661c4800082af0e1c0004155870a00020a8c381000105161be800082830ddc004413386ea0022092c373001104761b7800882370db4004411986d6002208bc3690011043e0d180048203067c00240fd833a001207dc199000903e60cb800481eb065400240f182ca000205fc163000102f60b080008177056c00040b982ae000205bc155000102d605f8004816702f400240b181760012057c0b9000902b605b8004812702d4002407b8166001203cc0b1000901de057800480eb02b4002407380f60002037c079000101b603a800080d701cc000406980de0012033c06d00090196035800480c701a4002406180ce001202fc06500090176031800480670184002403180be0012016c05d000900ae0168000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x7dc5e041f983f22f021bdc3430fa1001e003837a887310e45e447ef904e2f023f3c82f17811f5e4148bc08fab0da45cc444188822f2221bc43717911f3e5a58bca8f9b2d145e547cb91b22f1a3e4cb4d17951f1e5a38bca8cb7196c5e5431b86362f1a18ec31d178d14b62968bc68db30cd43ac45b591b62f1a2d9c8d5178d10ae4688bc68013002436c43ed8b6616d45ea438188560fb46c48d811afe1f1c1f68d8903d2362c6b78d731abe0e046a180e31a891f1e09e8bbe87db35bc1f647c584861ee61ab83208d3b3db434e8f6e8c4f2f1c476862687d313bc29284fb09ee08bc1198bd483e707cc5e043e387c60fa417d47b797962de442e847e8f67037c06d82fa8f632f0c0e0818707511eb65e18181043e086a3d5c0090d721b6221dcbc9086e10ec1ce806706091e8e57f8c8b15f11d3e3a78cec87db0fb46bb473f8e7e40b23d0c73f20550df61be8d188e531ca4694479f963a2bfa3cec03f00d2105a3cbc0a906c20aea3c6d007164e4022226cf1f089a3c823c0c33508f21c6a3bfce55113e395a3becf6d14523dba3bdc3670ae204a23bcca6f0d46294c4b582fc8eef10540b084168ee725fc1f28a528ecb001418247579d260d9c74847559cc6399472a8e571c9230d47204105977e041460181028ea710745f584188ea302e405b83a88e5b11ac29f84bc8e1f03843608320843308645e14109977e04345f581088c2f0b24161443d8c1606c42f1440b900a203417e43ef971e1cb21b3c36717850996133826505f50f7e30b8bca871b06ec18b438782e61b4a1c2c43d17910de6407881105f90dde198870e82e705cc3f28bc086eb27644ea82fc86e304ac5ff813086d713ec27b8bd4822329546488a5080170dc43a8836b06ea0dfc6d7837907de0f7c0058377070a0e1c6c78d91071a04446a28d431b0235fc68a8d1701d21e5c5df41119a3a34c42058d431afe0444692440b9a7e34b469e8d531ace35bc6bc43df87be353420581e91ac50fbe20581e907de359c6bd800b1b211d461b78dd886e337b46f587511bb60dc46ee475186fe36ac2288467085f0dbc6eb437f885e1d441f68d7b06fe0fbc6b447519b1a0fb46b78d7687db0dfc6b28d63071a0e061b98d4886ff0dcc1ef8d4e86e70fb43a8875306fe0e043a783728ea70df468d47518e5234aa3a7cce900b633aa3a6ce9f000e3a823a5ced9000a3b6a3a4cee712fe3ba23a3cf9f0ae23e723a2c7451ffa2c6c7ff474597823ff42fa8ffe8e7f40a433890268e7341241b4904a88134144004905287df0f7c6a984090e520e1469743df87de1ce41be83de8e731ca4696436f9b9a0dbc5e388131b9d1cde166808f05451cd60c1821f04311cc65e18223009a1472395cbcb0ba215e45a247299a4a02ac69347279afe36043dd87b506211c6e044807c8e3311b41c884bc842b1c543d242119786084407c82148e270e8c1f1838a8e1b2f2c4eb86fa8e17277c3b1875888d32aac6418aac88bf11a422f8304830b1a440c287098dc61c1e0508304830b0614372447f97962d146498b4a876b11fc1da4705816a02bc150465f8cbe2f2a381cbcb16ee2d120afc4e902be13ba380c3a7076e2f2237fcbc1037617b40fa46fd90562f021b6c36d10162f1a338cb590ce22f2a123c245048e0bea37dcb5516991be6478833d178117962f285e917a91bde3d58bbe8deb2fec15246f3978206c4378cbc102e2087c0fc46ef859605c415346ed848e01f202dc05b1785033606680d105f51bae2c7858d05f506565e4843d17e211020c9c005032a064c1e446e9895a105a373c22717851b9616582c28dc70aec16080fb0dc30b3418246df8122041236ec7b70f722f5a36dcad715a62b4456a83110f621ecc5eb46d79fbe2b647f046d5895a10fa369c2a117ea0a92368cbc706b606b429645f78d1617da366c9ef0f222942170ce5505c2395a365c7bd0f7e2f5a364c7630f491b1e41d883f17ad1b165e18bc90c42182c2fc843704220574339c0f9060915e64f785788c4f2f1c401886511a5009602f8025004e2f0c31386728d6f259417e46a393da1a8a355d02f0d2a40c2351c96514a51a863c289ef14a51a7e47688d28d3b28c451683108d37305410b469995b62b745eb469788762f22349ce091c3d0b4672a82d11cad15ee3ad857a862f0c5c5e3468d9786086c60b851c8cfb200c33bc7d90fa10d468088351202513fe7b684ff1edd16564768bc706aa1652339c3610261195e237865c8c8b11bc32f463f97fa04aa31dcf431ea918de7d483491f55187e819861e8c5f0d6c0954627804e009402f8bff17fa04aa312cc4d0cc1188e5e3878b11ad18865e4860b087517862f0903c8c3f178481d461d95a62b445eb46178cc630ac32c461393da174a18ccbc7063230a418a460f90122bfa306c7df0621181e33786038492197a2ffc66f0cbd17f63c58a568bf32f0c305851c8bef092433245e1a06e0d6481c45d390ce219417e459b93d6166a2e8c86310c20bf22e6c80915fd169e3c287a48b3727a417e421b84362f0a2cacbc711fe14ca16bce5505ae395a2c9c93316aa2a9a2bfcbc7101223622bec319178d0c5618a8bc68af727bc43187850eb115e64f682fc887f10fc5e4457786b21a8a18fcbc706b60c7a2bac31f178d15765e088ed101215722b4c65d1795158e5df8a6f0f16) (ReplayFast.packedGroup 6 0x2ab4497891f8fc20c42144caad05122a9a48ec9291015246e472880911b916d60e281b1178223941b685b492331a2c34a87cc845f08a41178524922f2b5456b8310922b07140d88bc106da1a7a485c6351215244e5e08223007e07d2488cbfb0975243e1618c0105891a6e5e1869b0a392436337890b8ce21f1a483c809161e2c0a36fcbbf06721b7a1b1c34f06c62f52482c391071523de01a80d3035e1fca47acbcb0cde096432f48ef8cde022425a46078c0e2f2a475c26304c20bea474c36706aa10aa470c21f0446149246dc1ad036610aa46cc1870ff1235e2c5858905f523560f88c1903e5234e10f82230609234607086fb8aca14ea042c0a7010a1bea467cbc1067205b40f948c997962d543e348c5806e07243f948b792fa294212bc257116b05b414f410d89fe3de2083cbbf021a2fdc08344979f6e3e5424b4435886a3d8a459cf491ec522c67a48f5c915f3c9479d486f87623c3a421cef91e1d1d3677c8f148e931d343a4483f9cb639c241bce5b1ced20d62298e44906338bc722482f9c5e392a219c4331c3d0dbe1b78dfa905b37846fd482b86de37d23abcde11be91d2e24a883f1ee5125621a88371ebd10d621a88351e9510d61e388311e790f1e1e387571e4d0f1e1d8874b1e210ec61d883c7086a125476143b187623bea1e3c7a9078e20bc74447a98f4a20b473947a58e9e20ac72e474f88a61ea4723445388a61e94718445388661d3c71044338866114c705443386de10cc6fb4399866a004c261839886df10341b78de2805f003c006833100aa155c01747458ae22a1a2bdc3350ede15ea33ec34310ca19f23a1c90b0e851d0659787408e7f2e444aa473d97221cf239ccb8f10850dce1b9886e87130dcc6b983890e8a361a206c373081a1ce46ba435186a21cfa42fc85f0e7d21ae1a8886a915b217c43548ab9fba3fb2454cfdb1fd9229e7ee8fea914b3f6c7f548a39f7a3f32450cfbd1f95227e7c684a8912b3dac7bf48939ed23dfa448cf6b1ef9223e7b48f7c911b3d0c7ab488b9e363cc2442cf1d1e6522062318f04875739f41d5487f9cfe0eaa43dce531ccd21e67298e6890ef389c71d48759c5238f2005c00b1c2d21ce0058e1490df35cc206437390de0dcc6a5486f9a8e3582204d0410811119e81f840888a34104822442fa07e41121bfc37f1bfd0f161bf8dfc80170dfc0058e0087030f146f2437f90de10bc233845107020dfc6d6486f878a37a2436c3c51bcd102682184088bc340d42f0473fa04a1cfa435d0230e7d1e8681087a090d3407c3d043519ff60d4242fcff906a11ca67fb87288e8f3fd439447239fe21c8a254cf9b095112767cc849c8c6f3e5c31b87471f4518de31b8fae907f3d6c41bcf47106b3ce4418cf230eaf3c343a5c3b11ded118e764846288b33b1c22c444f9d8a113a3a4cec108690ec624a87490e963afc1d88ece8e971d2c76e47498e923baa1d5ce8f075510a6746842887d73a2c1f5474d9d0e0f1a24ac82f092a1d3474287571d291d363a68ea2905f39bc416ce591057390c3d4ce2d0f4b38743a7ce0708a737cc219c36f1bbd10366c2838886df1d141b78453086636946c1840c86df0dbc6e847459ae21ce66a38d5c86fb336c1be44ab99b20df2204c4ab08121ce482744098812415a255c4ab0e8a1ce48264745881241521a8c351201e1d14802435186a24062394c729201a1d14801472986a2405a391c72320161d14800472386a24052254c4a90e8e3e9a254c6371f65127624e87471f49127631b8fb0892f125c3a38fa0892f18dc7d6446388c6125c1d88ed6892f1d2c77244638e923bca22cc45908c60ec476a44638e963b8a22cc7491de1113e227845907623b4a22cc74b1dc1113e3a48eee886b10d422783b11da1113e3a58ede886b1d2477643ab875610d43ab8e9c886b1d347554429895210a43ab8e9a88531d3475443eb893a0fac3ab8e9887d71d3475343c7892e0f1c3ab8e96878f1d3475243c5878a118c1c08da9089d0f161b78dd487130e2422c84350852369a1c4c36f1ba50df61f5872906fa0f1c1c483c50e9d010e3918043177d1d7e3ed885506f50a665ab8b510ce22d4c14f8bd7012a02445df84e705321e920e9c05f026e019c0a48bbf082e29ac3d441d183a2074c08786e88ddb0cd405186ec82cf0d0c0e0818702cd1d6619a875f0eb11d9e19a87670eb101f619a808500f91c4e000871290530cd406180a300f91f965e08b0f0fca20ba385c3350e151bd616581710dea1bba33bc3430ced1bee19a86ec8dcb1bec5e546dd83021b9236dcad115a61b7436d4827879e2f22411c367120d12265e5848909b920865e383290a651e9e2778c4109e11c6e06c8335014a11c4127871a87671e4442783b28cc713cc5ff84ec83ef2efc3d38c6709cd07d65e081f5182207da32ecbcb0cc630c432e463f8c7e04ba060c345018119863308bca8cb319645e548178cc62f2a409c8311781202e00089208d9f0d645c6436986d21b3a400c7a5177d1ffe3d38bbe8ffb235c5e347fb91a62f1a1c5c00107151fe61a181668b030d242c047f7868e20023fac33500f9040e0818bbe821b04345df4107820e2efa085c10b177d1fce198802e842f085c5e143c9800a0f220d4c3470351084e1098bc283f707ec5e047f183ea2f02038c00300e107c60f88bc08fa3))) (q (q (ReplayFast.packedGroup 6 0x46c05b81671785046e08d81c11785046e3fc82a9178e13e408d850b0c2e29fc07e836b0a4a08cc5e1450b978e142c3cb8bc2855305b45e0419d86820a7a09cc4650aa200f420b411b8f162efc47288f102361e2c3ca88f10211046e52f84e0823300b435f8bc70d4a1ac431886490c7a193c2e085b902322f0415487f909f62a140ce811714fe256c3c58795177e04e454380fd023614940198370950f08641a98bc2950b13dc27d85e494ff185c1178bc28c2f0d9c10c411790a2217430b82c9022e0a8a536cbc7168615e440387fa85532f0c3bc416982f62f0a08cc1690bce05b41b5833305520464398416982d21fe4292817b17851de605b8166805b170c016449986c20ea2016c6490c9e29b435e86bf178e00b424c89c1178206dc3bc4499978e0d0c24c809501222efc2b1878b0e421c943fd8bc3178206cc53f4a6d94da14920b4c1690a492a065bb8b4e8ef32f0437c877894ff088c0fa4a738ffa0d9c10d477982da28ca24cc867168602445df878b0ef100b6324864f14e6176c2e58499093e19243278a7f15020184016869a9503104c034805d0d3529fe536852494f702a40944a758c460d9c28e4a738932127c20e806302ea0c14536c16b02ce2f0a095c12b00ee049a535c7930af126e65bc87cc89bb2f2c12f84dc81ab11ac06a8561137124462b680a909d11c66236839112221c62533c1f301fa1fc2491c5ed124529865378a5494bf0a7c08082a294b30e4c20e4139827204ec5ea49bb97821f8c58787d691eb2f2c5bc8b44902f2f2c40b858f11ea1baa40bcbcb0cde198440b8255098523d626188f4881b26ec2064a4d8826311420d44b38966312c25a49c588de262e33784b4870312ac6f88bc3178237744d083811bf238323c6c78d1315217e3c6885e913f271444f44979f6a271424b47238f1a1c8a31bc9c50c6d21b6255886c8e93264c3a443b18956264c1be83b11e29113e4c9844e8f4b12ac1be87a51ced11664c984589103264c44043c589560f12524c4ab07010dbe1be84ab06dd0dfe255837e90df0df4255899310dd20d6255837d10691d3e255837d0e9d12561be8993095612521e3c37d0956264c1e38f3a90570df4255882a8f5312ac1be87a8948b0df425587a51ce110ce255837d08651036255837d081907a6255837d03d1114e255837d08a6392a43bc00b10ed21d60058874886b12ac4c9837d086922b63c688ac86a31e341a8486b8f1a21aa394c78d0e511d1e3c6874691473ed445148a19f6a228224ec9c5093912a64e28f8f095128fe7da8fb8946f3ed47dd4a358f061e1c17e4821978e0d5c4104a3383e601840fc4a31837e070c17d4a2f831a0b0a516cbc7063a30342ba4a2b85a2398a409cb0516162f5a37ecbc1102631bc37e4a298426308410d457f9caa0bbc72b450b90ba15fa281c5030a162f52513c44b007a106a1e9c3d307b20bea512cbcb10ba2dec3e6460397961a2c30143899e8a13fc1c44a238d22063415e4a2182e61f8c1534a1f922e2ab2509cbc7038a0d5418e4a118dae3f9a506c9310621280e5e08715140323ec3eb49ff86fa12ac6f8843293f729a43c48a5293f3105c4fbc44708922f524f8c4ad073e11024f5ca6514a5279e04582cd054d1b7e5df80410aa21b7a4efcbc9089a3cb24eec5e110d2187c4e149db9622263a4e5c60b0c3625a44e4cb0d160127064768091177d21ce1d78194801712ac43989c91bde271c4e0800a93930f1400549c79342376a255cda102e6368a1bec9c706fa010c25549c7978212ac022837c938b3e4c2a98f909387411c20449c187020dfa025c04b004a1fca196cbc7018e0cb24dfcb79169d26f61d084f90cc526ee6c0813d1afd26e62a1853a8a830bf43f68540936f015401ac0350fe5012601280490fe526d630285e293672f1c0e2831986b60c624d8cbc300ae2f0c30a818d03860ea24d7c3a5071526b601c87f280ff026c03f49ab81560aea4d4ce03046a38124d3cdf10ead0e267a683739ec23dd20f4c37303d20e221fdc08d11a50fe61fc83fb03e5269679489a39dfa3c4a41cce03107238124d0ce03044e3812287cf6d0a1e3dba3eecbc10fba20e43f3499f9f863f4a4cec0a9024d266e7158e32913b2c4457d414f829e001a12ec3e707c20bea12dc25b04ba0bea126c24d049e0bea44bc897113926661ad8126913b22745eb49979ea226567b28f7880ff01fc3fa49939d760e5475e4991866a0bea47bc05711ed09ae3eb826b0fcd263e2058afa931b3f5c7f345178a2e0c124c5c8ad0e8e1784434842f0c3e119a196cbc7065a1b4244dc89b062126267198e48930f20f43f749858ec21b624c1cbc7062a306c18d4981979609444bcc66f0cb525de3cb8975031e2b124bac691031a1e5a4b9c0e106ae049a490c917124125c62f68bc10fc62c6c556496f8cb21a2a4b1c0cf01a60bea4b0ca6314e2187215fc2bf182a0b024afc36304310f7e5e5868b07bd25765e5868b0c0d256e2158c750ff9256638b837692af02ec14f49558df20c9c3fe4953859606044874951836e0bea4a7cbbf0db6245c38e81f692971594064853a92930d541904803900e200c17e4947806a1b7a4a1c2fb048e24f2241c16d03121fe2042c483019e021249ec16d03561fe2496c2cd01420afa491cb1b17811bee3d986fa8cef200c33b4921955e) (ReplayFast.packedGroup 6 0x50c6bf48ab9f7e3f0c7ec88ab115a17844e1861f10d228443a34b4596c21f5237ccbc70df22d062d98c7d0ff52cf6492880a967724ac4054b33978e25ec4be896b05fa21643fd4b3197aa1804112851c92d725ec1bc46b792d61ada597c7fd06ce2f0c596c0590251198602c8bc28cb72f2c32d8c4f0cc127f65e181c513f92cae5e3890111c61ff2594c80f15f12c9e5e081fb17da07e23e5cbc7085631ac3e54b25827a1ed45df4849960e0bf44bd8a508f1f21243ba8984881b10343c78d451ade07a2206cbbf1ab6032c6a2840c96431e143b0884915dd06d60da81b905f52c7e0ba830496370a7c05682a4962b392472f4a0197821c8450047358e6a2f0a120c78f04812c4e11181fc94b7296c6368a5085c325ec40542d785c20b5c5ea46e185961b82081cbbf00820ce40814947977e150c5df80d3128d2c1e4f089e505f92bf64bd89e114a52bbe4f287750db111ee23d89af87220f2c4d74aeb922e2b2a574cbc9070a30f434b4ae596ee1b92571c357059e19fc05482c095c303743f949eb93ae27aa568c71506ed2b0e5df8a6f0e421ffa551c9d714ff29a45294a4d8aa629bc526479d9cda0c4c7354777883230ec20b45c18b8216e428e40b9814a1fd205bc0c3018a0bea016c0b9005a1afc318863d0c9e193405b8a7e82df1ddc3ce40b782de2f1c551891d016e1e5c5e1479d8f3a0c12551c9d70aa2024425c4a8f8aa6295a542ca371f8d29fe32786491786059a536c0a909d927f630583a8926f1a8c529896b0ba521ce1c9830482df2d5449b40b982de00b435e86bf0c62192431e864f0c9a21cc59d8a7f02e605b45e08b0f02da2f045e38bbf151e02e43c58aa714da27f253fc6490c9e059c5e14a6d900e1c543eb4a6b812a0a82491cc3b097121ce55188730ff22a12439cbc7177e1e2c55180b7151e1ff41b3887316722d540b58a6b1246154c25c828714fe0b0a535c36717862efc3c5830514d617f4529857112fe2f2402c86c490e72f1c5df878b151e1ff41a18ac314da21ca561c367016e247405482ba94ff2404481896092471e2c2fe8a530ae2248a535c553072612f2439c16d1781206e3c9879105f91e560938c03025109fe2a98a65097106de5e3879314fd05be01683430d7e2f1c318863d0c9a05bc53587930f2206dc1a182fd04fe25ec405427f929a0ebc33141b78f260d0c3c882fd0f162efc1ca892b15b905be01686bd0d7e18c4324864f0c9a06dc0b7827f0f2a27f4439427f82de00b435f86310c9218f4327864d15862b845e38bbf151e02dc49a8b3b12b61fec1b38b5516a62d440b98aab1626206c56884b9012a0a1c40084e70586298c13f890317ad2b860b68bc095872b0c0e08bc295871fe454249fd978e2efc54783430af20e545e483cf15862efc5e38a69125627f452b4ac3897a154c5298a57050627f62e985711792188c1b3823c90e71fe4542479583822f0a276c4ef187a13b20b7c8730f2a27f41ca816f126a2f024fec6490c9e059c5e1492392fe2a7a0b7c16f15511e56324864f15862b8405b887306861af40db8579005a1afc5e386310c7a193c3268ae30f2a24d449589330ba60bf45a7895b06ce2de415d80ab0db227f4529897f179212b44914ae182da2f0256ec4bd17ee12da561ca850ff207045e147958d7e2f1c31886490c9e2b0c0b4879511ca05ac3fd836d0ff12b0e428879490e700b4318864d16aa24da137c187057506de01686bf0c621924327864d04de2cec59a81b716aa09ba0dbc937177e068c0cf8bc706f21a7c5e0816d036e1fe40c78bc9079e2f0c305818902f62b1c2568872926f154404884b88ef32f1c401869e84df1afc5e386490c9e09bc4288a7f0ef22f02137c1a3033e00b435f8bc70c9e1934318864915c200b435e86bf0c621924327864d168609bc0488593126e2f02137cac3177e068c0cf8bc7100623b438a8ae514d207dc52b880104de2ba40b68adc95d315c45df8bc711da2f241e789350dfa24c41368311068e12b456d8bc295cb2b4425e839512692b0e5e0816d15852b863bc8bc110062b843fd4ae38aa212f253fc1a3033e29fc5e34ae191da2efc4e089368ef306dc0b687f90ef22f0a56fc56d17912b760b38bc295b701643104ad18aa630ec4008095096d24de2a884bf097224dc49a4ac382ce2f0a560c0a909dd248e0b98aa9155a24dc4918752954707045e1423d978608f454fcbc917860144305869700d217e2549c04f0c7d2a465aa8934951f23b40b68bc0951b239c3b68800950f000c1824a858ef22f0a53fc8e510061fea49acaa918de2aba48ec85d16f22d3a478c04103e51ba61e786e88f2b05ac16586d2805b00b45e4860b1785185e4a6880a823317ec1b5411796ae2d3a016c119005a1af435f86a50d6218c4324863d0c9e045c1e78bc8842f2f0c10b8bef0431164e0b68339053d0aa63c5824194de294a11ec0590d8904e64b2891c807b2efc01e85510215046e52888b70551045e08b81c11785045e08d87950ff208f43fc8bc7048223b447288f1177e297c0b98525161e185c59d8b43022e2a9c1b5813912d2164c49a8a530aa6271230bc95b06ce185c019875084832f1c40484f90ff616cc42e811706ce185c1b580fd03ba1c2412087e4847b05b45e0423b847608f41b54795816e059c5e1450b92fa0aa64bd85d28237)) (q (ReplayFast.packedGroup 6 0x21d665e8e2510e91d56727875495b72b6c5e4422b845e08ac1b542ef8a1a318c27342eb85de0bac1824cc18d821fea65fc1b3178532f670c824b1c3528ae7208e4d145532ee0a4812899730cf42d94cb7807e112c3bb4cb586ce16ca659c03f0dd132c65428fd6995f010c20a4cad95aa2aba4a8c1bd12a132ae37a8ca4995320fc3a44ca78ae2295a021c043008a2f02652c6e1060a023c1534ca395aa24d2650c4f1180213ca64fc52508de12fa58ace2b05a238cc58a4c9d979215b402c8c9298ef1e2c63b4c9b85fa2c1c4054c998d161e5a649cbc90c160f3c21b4c918dc2243a162c6e1058931fe63f8c8f9a86032c6a24c2f9c6a39246174c8d812a1432322c68b0c89306e0548c1a991715f478b4c8992ce25b417e4c87812a0a7a303c68b08de19bc2b48c570c0d321605384e899072c345574c81909a213c17e42e5895a0b944fb4c7f9ade07a263bc8ed0b650dee407837a98eb2b246438aca976b05cc553438d978e0c9c5e38251071914f629e8bb488bf3c7c22f8f2098df0fac72f8e7498db11b417d4c6b821e0c12634c0bd0575312e2748c4b09d514ce5e383270a65317662e87cc98cf00fc11d81f4937b14944de84ef013e0c1262fca6918bd31961218a2c98c312d405784bc98bf1db450243eb97f20faa3a4cbf90e9110a65fc842890ff2fe443f43ab97f20eaa437cbf910dd0f1e5fc83c698bb31ec3e44c5b81f203d40fc4c59978e0d5418a4c5581be014c3f943fb897a12e41c983fa98a7199c3358bde86d319ac1b44107977e00ec0834c51856e0ad41d4406f80da01bc15d4c4d80da01cc2744c4981f60c12623c4f300f613a2622c53f08d614ea620c327116130fe78c89de8a972f2c4eb854a987b01644cc4c399796278c3e6407d84b2121c052807c9337398c3aa877f133530de02c8370986b19c45ab829e8bab197c2ea85689867380c41e8e04985f0b4472f427384d609cc3f3466d8cda0da2616cb55150130ae19e88009853154c20a4c2386ae0b0407d82ba984302544004c1d96e62d240974c1b86ae0aea60bc3271635304e16782c917a904c604e813097e32f242208bf10709303e42a885705f924ee5e4861500b210da39fc73f127504265df81350211302e3f6837a93d725a44f549bf909626fa2ddc3410b762bfa603c4730f9930162fa8b0f1781300e48782cb0e112ffe054856509d12ff61198bca97f33a0c19e8e8086ff0dfc6f88df897ef3cdc2398f3486830d045e449598f0e25625fac67116aa12e25f7cbc9073a13cc0ba843e823b0a7c08e82a097d719c431687ce97d314942784be781220ce414f8be5984e0a72264cbbf05f6258c2644be3978223944dd49799796130c4bc496f837a25ba1ccc0b707312f865e480590ace10da5efc22504422f525eec7630db12f6e18286e1011e2f665a48b4b16e603025e9cb0118ee2be25e8cddd105a2f047068e0f134237bc3ab4a7f86ea29fa5e7cb7910962d5c5a74949819615e452848b1848625223becf751eee1df47ac88b0976f2f0438e8bb6979b0a9458d810f09592f16022837697770e9c1d44bb981220a7a5dbc23f0df92ed62a28bd4941b2d5448b8a1f15221f7c5064bb3854a2fec153498f8a4a2eba119c9d7131d08ae11582330a492ec672a82eb1cad2ebe25d8bfb09792eb633a8368975725ec4be85d0967b2f1c18b8c090639263e5aa88fe90f72c3c4c7487990f621e472a8e571c9a390461a4a07940e28245284a3f96ae2a9a51bc97d15f527e619489b784a20c824afc011002e0ed41d1856109d123fe5e587c718fe1f22451c0cb0ff504663048118914317944fc489f978613ec27b88e112bd18de44f8636895312a431b444f895222821f5c3eb089d0f161e28e1086ff0dfc7094637946e228a24eca371f91118e24e8f711f0d116622c899308c63c1a30dc4591e0515f622c8f00893b18dc51f40e79f161272072c0e501cd0d0630d8bc2867b0cf45e0834111fe2efa06bc81b178e035c1ad857c8d8b2a7c362494192822cf2085cbbf026e02dc08542539796094c4dc496f818a26da429c8511796214c4b744838356120a5a3cbcb16aa2d1a462c3dd11890e6600683988a83069c2a0403580a600d223dc58908f528a65148bc292b7256c5e34939872a2ee449c482d90da20b25d4c34305f523e630e86db11f214325d3c97d12f60bf2596cb770f9104be0978c090251161e1ad8b2c8b0b16142c382fa974b21443e34ba38dd60e2a5d0c93316ce28125cfcf8909392e760e18b9b80ae1fca5ccc5f306d12e5e195832317a92e4e0708b92972b2efc01b810a9727031c06584b1177d039e07382fa97232f0438a89ba971f1f6c1bd4b8d86aa061c162494595aa25145634b8b939e253459d4b6596ca1f525c4c6c114b52e1e2a082fc970b1c441bb4b838ace14ea2a0c1a50342211c2a044b194d212c2071c0d901ba0bea065c0cb01c62efa096c12d17de04ba5bfc89f114100d606281af00692df60b684c296eb29a452b4131825a2fc40984b7380ea01e41514109977e022c0844b6d9eea2da651f8f850c6d2d865e38021003216cc3fd836718fa1b8c04e4b5d91da2d025acc02100321b8404e82be8d8f380c3638e048c5f01643174b4b815e02d41514b49812602c415146f7977e143463086f69423216c42c82fc84e709cc18849c39b02) (ReplayFast.packedGroup 6 0x112c20c429b8152308a086c063177e2f041a08bcb178604344b48cdd15f22f1c65f832704860aba086cbc31796018c5df810d19ba25f44bd85d3168d043677a8bcb20363e045df8ddd14920dfc43a8cef18fe2f446768e3910f23f3c7ac8bc11fde2f1c7368327048606b41d58881055e25f44bd829b17923c2c0a98e411456113458a8e791f7e222c73a84290dae0fac2be8efd134a30fc6788ceb1ea622347b28895021a2dfc5cf88a5150a3f5c7f3874713b90abe55180cb063d0a6e5e58b79175611fa106cbc9059a1b84256820b873a10fa0a9cbcb181e152a031c34100c625a44e4412d829a2f52031c2af02a614bc29085290a6a14e403186a7025a2f0c5e4820b041214e41dc412d97862f245e0888302fa066421184270c8d018e1a087b7053610740318bc3025a092c5a3412d81520d840968953024e318c10684f1069e243a323c445088e1a2c6098c4711a612b40c081710f5a06a40c883628a7b0964323819b05f50d3e0ae86e0855f054c5e3824317820c9c29c8bc3035a0d542ba415386822f240a9834f055e25a44e442af97822f0c5f9856106820f341578bc117960d0465f8af912fa25ec2e98b46855f0a6c434853d049609141238919076a0e8c4af8c47055e1eb436a453d879a2fcc5e587b70ac20d044898cc919c221944338ba715f20de459d83af087e111437080a9057d0d3e5e3824317820c9c5e181ad06aa28b214dcbcb180a2c044be897b0ba633220a9c34102a625a44e4419b87460e2a04dc503013613c20c8c679032213ca0a9c24917920f345e18bf30c3218040cd8bbf0f160a6c240856114d22f041a081530336346c240868b0cde197a0a9c68b16e230142f98bed16022bfc4be897b12d62fbc385853d06662efc3b18221069e0b244a98709057e001c0a980ab0a1a22e45ee4b718d1612042b0891313191c2e34588af059e174c15f80ab0e1526361b080a919fd14f61e6853d13ee106a457c6790cd2197a455c3af074626444c9466d867619b2434c3cd10d200e4315c52308290c5e4d28cf083370a6c5e48bc1178e0c9c1288a2d062e066c29b8523178622ac10189cb17820c9c2408561164e05c40b680e507460e2c44184ad188e18ac33c8b9913ed220e20e8bed08351ea658588130c3a2dc4565457f8cf2311a1edc7a90e910a6e1a08bc1197e347c57c897b12fa25a41ed8bbf0f162f2457f8bc3035a26841038df1115e39ac5df8a110ff610ac14d88e7120635bc68d901d1ab231fc6ee87570d262f446768e351c5620bc785844d1dea29241bf887519de38e443c83ab1102222c3aa8e79085215f478b8f2d19d622346028bbf1f9e3d647f786d709fe223c7df857f0e9e360444388830db62b2a457c249193115fe7858f591cc239d41f589a519e23d4c2bf8f651ef2113c073878d914a2a144c6878c8aff113477a8f591a3a22bc42187490a7e20fc20e8bb10afe12b268fcbc1178e06b45e1470f864e09443874319978e038418c4d1d9e9e3d8427f8f74918b0d645ef47d38fda2e3a062c053018a23121bdc7d30fd20dea5adc73d0e5d1d2e3a582fa937f2d6c4df4d1b96aa247268cc0a90f290cfe19f85590cd91f1606383290f89345e532896914b921be437844d115d333642188ae924f249c30b4ab58902151c46848f186722f2c4788b550f922cec4958ab51999345609583049a272f1c40488510ff534464a987089a1f2de44c94d0d974e2a8a685c4810a8e252a684c2510ff5340631d8d0086970d2c191831c99f7216c67d4d07978e20243fd4d0586862e9a681c24b04be1fea680c88f16fd1be619386f884d309a42864cff82be1b8a4d2cf0b17923bd422689a499fb29a44004cfb8eea2f72387c35b0e1d33e620381f499ef1ca44ee4cf5830e0bea506cb0f141930b64e88c2c99e705b417d4cad926232b2670c6950d161b9266fc33d11da3342175ce5505d6395a5c2c379170a0bf266aca97159932f61a28310991f0bbc66a850c97f312b42118c46915722ac5e34bf7804a337a4c9cce105f91e3e3c2878e91570c941a5831c90d300e43f9842708311d2e2668712895721a430f4497867a0c9c3fd437d97ee323c65e8bf9092e264c1be84ab0e963e0a355c6ab115527fe65e8c8f13fd1e36355878c915f2fdc45743b1997a323c5fc83b08f4b323c65e87a4911b2fdc446463b97ee18ea1b7cc8f06dd21be6478cbd10dd20d66478cbd10691d3e6478cbd0e9d12565fb8cbd191e2fe424a482b991e20aa3d4cc8f197a1ea2522cc8f197a2912219cc8f197a10ca0f4cc8f03d11a4e65e869288a732f4647845290ef32f443b400b997a002c7138e3c886b2fdc65e8c8f17f210d22f0c6ab0bc1187e355861e99e32fdc79f4cef997a3892676ccbd1c4533ae5fb8f4099d32f0c3058bc899cf010c41281f299cb0ccc11081f899c72bdc46e4ce18fda2b1266fc0470fe5226e44c889a99bb29a43c58a5299b70bec3d98cd9807200ba66bc09d025133562a9841498ab00e462a4cd38f1623721e3ccbd17ee323c78583c693bb1aac43589dc99a32f040b88b27021e0a92667c671012212ca666c1731551332e587880915f523c66028b0f11e22f02664cbcb13ae2322663ccbd191e20ac34989c7086520de41b83ea974b2f2c5ab8ba4998b2c3c57f4cc3961a2bea631c0b300ce2c7a2b5c56b0011)))) (q (q (ReplayFast.packedGroup 6 0x1e3c5e48bf30a660c9c53486d512fe2e4c2b8825f0682307247ccbcb16ee1c32434c8b910d11e3e5e48bc317e601fc5e38063177e29a41a080cb14a634845c98a8314fa2efc53480cb0eda1e3c5d387ed11f231d2691cbc9095a0c141cb843e9a43018c5df8a6901962f1c5c98a8314fa2f0c3b6825f068223e463a818f19313076193835b035a33c445c818f0436234c3378c1c9a3f2f1c1938251063934764478f6516fe3de45cf878d9f9e3efc36b878c98bf322449382fc96cb1a4c41748fd96ce317a41fc83505a220fa47ccbbf11f22c2c47e8b6491f323e45df4d1b980a16ea5b7c97b1715204e5b7881299e3286c50b8ac4932f33ac4cb8b9e86e70dcc0734381870233b25e8cbd119d933667958cf0993f1e445d34197908e397a0c5c19703162f521e3cbc31be226841e34487890e13ca642c4ad110530fe6c081491afd2fe64b489c88ab301042ac85f303b52dc60d28bf8963f037466c4a6586b60c8248fc22300e123c63c5854c825b052c09648478efe390205ccb0d15fd021e04380b89043247c234481b86c2049a3e9c0a906c21e522bfcb0114a630142bf42df8072106216dce551cae0b7c16d84ac8edf12747eb43c180b60f023acc8470fa519b677a8bc91e161134666426984d2200232bc6790ad1053e6ee8bc1178637c44d0814e8c973c4c101464785a2397a0fdca6512d2294a01dc03b03f50d361a685748c7339e4214457f8aa6076a2a6c84511ce1ff229ec6a70a8a19b2283c37915fd121e623845b80d22c7a211ce0d19d9076e0ed84148843301457f40639792018c30a8bc2867f111452c42598cde195a104c4871909080e7948cf080ff0d841dc406380fe080c031834117822f2c1048cbf15f225ec4be85d3199108265e58bc1168e219c4328ba716022be447883788407018c5e08bc7178606b441041db8842104a0eac76f0eb1064622d8c12829f1d5c34940d784aa096417d407f80fe0d044b489c8813701e405a84ec80ff2f041a080d7197e026c5e080d7197e01fc031804117920ce41a08aff180a0cfc20c8425178618641048c19035606bc0f884cd02e20754256867905ca053c4fb40d780fe2f040318041179230fc1a08bc30c32180406b897f08420f445808c05119e07d419f8413099a155c10182010442153412c84df17aa346c45740d780c601fc6858c3f0682018c5e4807f17822f0c30c84231a3a301457f8b0112d60cd4407833912f6035c2f98bf30082303c0c88bc103b62dc20c8c1fb02da133417d83a3087e0642211c063178600d45e041918c022fcc30c84230c8d026e4bf8af880ff2f040318041068201fc65f8af915fe25fc6028551082901fe0cc8bc100c601045e4833906822f0c3008c9f00fe25fc216842108622c0460286f1119e07d44898413099a155c11085590a9a2f5404d857f0322141c23f407f993e2f2429e8063179206645e18c9f1a3a30143258bc917e606645e08041067212042a385610d4e220c45c8423088e15fc0fd817102da12b403f86388c9730fc1a08bc115fe203c5808c9f00c62f245e18bf300820ce44bd896b10360cd4607863902da2dc229ec2550c9614f268ecbc10082233c0fa8415083213342ac854d08461114212857e80ff033c03f457f91a615fc5ef4c9f97920f440318bc3006a2f0231cc8b917922f0417d84cd03360e8c31c843f188e234c256817103f530fe5e08063065a2f0a607c571084a295c2a9888296e32f245e08339164e087c3378b7097f31e1453f4821978e031c4104bef873a198a5d8c44507912dc60488551144e327a4eec2451133061c3cb47f78fd62b5c3f088990fed26961508c11054526460b68874931b1a4c71a48db857e22ae0af86e091131a4c41847a188d61046292852e881f104420787f08e171c8c30fc7a10c3d13ae77f8f12841b3ca46788f4c821b28cc1824063977e018c1068cdd12fe29a43c58a570ae22f0c5e48bf312d222e45e0810d0d1609241a0870b09d6222465f8209040e2bfc6018c05055d22265df8063041a2f2466e810d178629a43c58a570e162f04275897f0ae22fcc45c86190c0221a243acbc1064e06b459348698d1609244348181193121a65e0836101521c2416081290f97244c16482cf028e17cc5ea420b8406082a275cbc917e615c44bd897d12fe1e2c3458249068228441b080a9041604a443487ad0436063c27583af158a22244438bdd06f21f2a275c43f18c613aa434c68b11b606ac0d78887099a22ac488470b92fe15c45e48bc10d16092419381ad06aa082c593816d10ea2f040d68bc917e615c44bf834106261c2c4d684cd131a244c2258c05087e2bfc1d1886890eb21d462048b997920e74222843e90eb1a2c07180a9090a066c0aa84e890d326444b5420d80c604345e1846f17822efc5348bc7064e09240d683550daa1a2c4bf852d0196295c2b8820b164e05b45e489110746038a105cbc917e6088c100821f041a0b1c05084ad04160c12385c97d12f628445e48bf30ae20d041898309178206b44bf89ad064e25ec5e4878b187a04ac05580a517ba0de45d38aff0686301417d86f1095a10fc266815503351c1e0b884ac8dab294c06586d08a5f13cc277839d0e0d148673a83ea88ff0c1425683c8884f1a4c71a8e48810302043fa434f874613a20eac1d502e22fe420c42af807e) (q (ReplayFast.packedGroup 6 0x269e41689a70f21329e114800680c7182c03189d7194e19543208a8b00b22d641b086dd1a4a0d8402c8a909a4b2efc534878b14ae1dcc2b884ad0d2d34762b886c4994f018c4eb8ca710123492653c6bf1a3a2efc534878b038a182c1e785e307fe329c56d4d1d8d7e031c68e4d259a4a1e2c5df805906c22a4209ac15b02c2110a098c135026134960318d2506c201645484d25977e23b431387fb10ce343268cc15b02c22fc2548c56d1a31129e38482af80a2112c5744063894e018c5df878b14d2275c476839502a2163c5488b5515ae257c2b380590f660abc31f871d0f7607da031c5670d7a0f943058d2506c201642b383e50c16018c0a28be09a4b178c1ff8ada92bf0164345807f0152257c3d940638392070417d87b300c534860e082fa894f0f9435e80c9094e120429dc5610a7534760e2835b13f1228e18988a29a17239c67dc78b0ff533e672f842899df05c41824ced980a2c0232bc6690cad31ce5668c73159129ae2be8a6a90533c5c4144ceb96b60f0253bcbbf0f0e29da674c1490609339e38f87fe99cb2f2c42e8b790f9d156e2ad8bde99831d645d38af8990b3cb442c477f99521dfc1724c65843e2c9a62ac3d71a150b7e1e882de8c972f24785844d0c95310604082fa88a32f1c193824d167910262288408985b239c66948478d16133433243eb906e211c1f540e79eea039a607c46f130123e65e3835511f1265e30d8f1690533cb44cb426384c620a2604c6eb0e952ef63d98b8295172d5448e4467978214842338e6a8e871d0c54546cb9b021b2c6bf4b8b8cde11bc2fb4b858fd234725bdc68b15812dc63ed8aa6871b2f1c0dd838d1812347a5a2c67116aa196a44cc2510bfd0116674804484c31a2c1308898913724ac30b47b9908a226c4384467864e1ee2217c42f08cd2c7e03e80c50dd5082634582088f73038c3dc4ab584a20c9c532c0e314c917fe23785fe94ef2efc53b871715192a661e68b82952706e423d826494f307a43ab4a6b9e2e293e79687e8948b19bc04882a2910306b468f4045808a2202387c1ad0e1d23c6237836b09dd22be5fb82fa8c8f38ac719882f0c8d11867b38f7885cb38ac3a78ca905a10646609846103210b8e17282e313ed223604e86e28f071e0c67d4881979218545e143fb96f62d3a1ccc55107f5004e0098015073121fe0cf8b7086f721341bd445990fe11621d5c3ab08b121a643f88808bc30eac44044518bc21142217c5e1085d2166675888c907f33ac7a947e999d63d421e2c3c519dd0dfe1bf8cee885339ec21447919c1e33b23bac8f1178d1d9e3608ab48a9b15345e34753915e2f2a12cc25917951d262a68bc68e6733945e045f58bea339a303c607179519163228bca8a7b2f242b880590d2d08ce1198bca85df17cc29e40c385de2efa03ec0c300f916ee60285ba8cef21643f68676877f016c1df470780b62ef439943bd80b60ef21e1c3af0785126e24d8882837306e458f46ed907e1d2209bc13715251b965df8a77151a1c5c640457f95ae1fa463a4045808a0d044b489c887170e5c1c543d9946a08e45c240638146049a022c063008a2f2c5bb86e482fb0f640be455981121bb2196cbc10356233a105c0db0103025c04041db94f22d120d7c1ad188104260d781ab05f504165228748808b2f041a08bc9008a0104084854703b630145808a4f178201140208bc90212151c0ed832d180a0f344418a270ab22f0c0318bc917820ce41a08b01084a0f342a380410c02186457f8cbf12d6082c4be897b142221a43ba87670209082e12481910d16082c15f8b2701421c1a084cbc9008a2f0c19680630afe1e443c580cb178201041a08a6b12fe25ac68d8753088a0ce408484ad11a62a622bfcbc117920114020857f12fe303c5e18bf306c2346254cc17103e129ae57c8a0597160de2434ccfb10d115fe1a0857e90d325ac54c4045977e0cb43c58bc914d60d04022806317160f3457c8567140905f60d78c54808b2efc196878b0089030604780c0808b21a45e4804517822f0c30c8a6b148205f2434cbc314d630b45e08cbf1792180430c83cd17e6159c4344c2d977e0cb40318341185a2a6654c8afe985b2efc67d896a916323cc471861c808b2f240228a6a8767050c66b4045977e0cb4473876d17862fcc5e08a4f148225ec4be850d1002320402288b1079a32fc1bc83b30156159c1b087ad024e04a42918143190922c668d8cc10c561fec0d68497116129ae5e0832d00c62efc3c58cdd12fe25ec4be8bc9181e2f0c2588a0506822bfc300861917e62a641248a6b040e3262535cbbf142e286c5358868953325f44bd878b19f628445d38c0b0fda2a6463a4a6b99f6264a502cbc9177e2f0c300861917e62f041968063197e0de467d88689323101467c478f93222f02299c867174d140672f8836832f065c61742af8a02245c3b58a0483230644370417d9a3614f412483cd055e14fc33785331106010c0be8447088a304c3c7833d182229ac40047a58ba630b21f5c7a507d52a365468bbe983b04ac2564b9384e2139a484c74112110cb61968bc1178e2f0c0d6835511f32f1c1938c648c5714dc315453386822be468d897f08290cb603188f9178214cc1968bc291f32f2c5bb870c8f1f1bd43378bda8dab1a2c688453380c623e45e18063178e2efc5e081ad06aa) (ReplayFast.packedGroup 6 0x359c2b6803492df1afc5e388511ab508761f1896e810f060410e40359aaa193431e864f1a7e021c01683e30069359e35f8bc710a2193431e86bd177e342c6b389ed13de0de26b3cbc710a2239c3118367178606c468583cf15ee2d5c5a78a5b0ae201645bb8d3f0d8935962bc8bce913f2f0c44f85249abf027c0528d5e9ac702940094d618c9e021c27e8d5e810f02940094035816e00d404382fa9abf00b417d4d5d82e61f8c0fc4d5b96ae2a0244fc181113d2a064f18a809aaf2f1c46f89010ff935561c880170022005462b874b179130ae0478bc701222efc3c58095178606c4469860b00b230ac4e08a749857234c0d885ed122607d4182804318561bca6a9cbc30362182c4cc4d5186660a926a7c8b1158d35365e1860b00b2329a6a5c68b122135265e48341074e10dc21ccc43087119765e5868711ae19720cdc3910aae066a389c58d0e25351e0d68bc2815f02bc03a84ee9a8b02cc03b84ee9a870bec2ab8b9b94622e6a491c923096d350605a89231a7522864368bc31be237e4450499b9c6628ac727899a94c325a45304d3f803e006404f852509dd04be03d812f0166024c25b407b80ea01ec25b4d3d977e1db4534850c9a7702d405684b6998b0db46624d398c322f22229c9c3187e0c120cbcc7f10da37e42118e3508a6065c3494d339796275c3e34d318e422c6441946d9909e1b62684cb0f15f533fe2b380e118790fae3a783ea820b3904082481b8146206a67dc0ab025132e63b886d8996b13b45e44c5f979615e43e34ae181121fd24d4ce031c0a2f0c4d48ae0987306043cb49b9979621744dc4bd98d2a02a40af4b9790ba1f3258bcbcb13c61c0a545cbcb16ee30e24e8c47309f22b724ccc22300a21a6a498cbcb0d7e2602349cc7f10da37e421187570d26191c715874f05a220da48ac3cf00bd1f765e58b550f8d129e4a984d9094d115622a82be8ed7133c62f460d8c1a2b6a37dc7dd0a391bde34b860d82ba10da2f4c8ed19f517663c5891485db0ebc21b41f786ce0bb20edc18103ed017e305805f1796076c53489d713a22b6c2228bd884db24c465141db977e216a031c5d30f8d017e031860b10b62efc47681db0f1609b435880590ada017c42d8bbf04da1afc3c588ed10122d0202fc2490d160d840548b5912a634cc09482bf095a0b24221846f073a2dec46d8ae502ee017c54544d9888a32e2136c85b177e076c3c588ed00c6182c02c856d162e216c5df878b11da253c136858f0b1a15b402c88090bb22d0456d80e3088e30f426c899884db182c42d8bbf00b215b44a78a690f1623b44048b0f1a4a34c4684826d168217a45a2865b06b618343348829068a1dac1578adb117227dc18286f706461ed437d4b1784921a2c1b080a90dba2d6441482bf1a6604a425682c9088611bc1ce8cff15ca017c0a38a8b9586179420c49998ada182c4048d0916822b6c3a9835b14ca11244148b96929f275c54544e58c76223a0edc85b177e182c0ed86bd0d621a94534878b139a130452b80590a7a324c17184e509c6135442d8bbf03b61af4534878b139a294c33b8783174d135612482be83b7216c5df88ed03b61e2c26a8583139a29a44a78bbf0b1a163c3c5856d00b223b43d98c9309ca049c4cc88091969253e2588a53142e286c541894f15e62b3226ac85b177e1e2c2b6805911da182c4048d0919261354271866f0cc9076e58b81da8ec71d8c37b4d098496342226cc4d909a6324a69bc4ad060a0e742214d358dc2100a699c2490cf60b3c1604d218d6e294a171c44508960b8a674c181060911563708455182508760d888d3043925be4b782fa85d323943f187e685c70ba41714cb9873a1102653c3610f61067619e819c98fb063c562460d922e2ab4656860c97cb280c17e4063879e018a5eccbcb13ae2d5411987c90f8e1a5412580a906c21b8c157454b979621442a5456b974e241a09ac68f0ad5018e0318bcb0c16275c02c856d01520d8409a812915b6019c37087b7168e338412582be963f1b845ec830495cb0ecc67442ad855a0acc1524ae1845a0c12548c0510d2d27d61b38cb893b32c3c55349d18ae2159c2fe419d97ca06724d3cbcb13a22b9249acb091605195e1d7880a85a70b4c4fb4493860a12b402884428907072469042ed831e0ea2174c2ed05d20c12031c49300c5100e0c082c687fb0d84694416184aa120a031c3cf02c2018c49a88ed0f16182c02c856d026a1a9462b86bf0d620abc57483fd0802111c2018657101216cc3fd824b18fa1b52450c9a7138e108a32bc36706a6256c450824b0cad24d65df885b80b20d8454846fb85c6329c4fb41f7845a28a20b0c3cf1a6634d437d860b00b205441ca8ae9080207dc124836102c107de58f858f0cee1e2c47685d910b623b458781db0f1629a44ec8375174e1c5448381f710022c8c36d893490b733745d3833510b60bec5708d068e871d0c3a2493593ea24d237dc1510b1e016430586fb07fa2ba2136c71d03ee09b437e494f929e1b6c3b586f69a6b34cc5df80c500fa1baa699c06307bd34c640485e3038a2d02697c7df15ae2aaa5ecc08b17b134b60b186e089b71a0c5ea44d589b6135421b4d2b84921a2c2b448298d0615aa0b0c2af15d2058436a478d8f1a15f44144d298d12063415d4a2f8d1228ba693c8e519021fea692c5ed0879))) (q (q (ReplayFast.packedGroup 6 0xb401a86a50d622f2417183cf178615b456d40358542023c01e8bc90ada2f1c42e8035178500f62f4862317860db41b380590ada1b1201acbc9079e0d84098402d9792004c5e080250c6205cc3f1864f177e02441c3811d0d621a94171864f177e358c0488c57059e0b34165802d007a08ec01a408b867a270414f405f83020864087890e804b042c5df863d0c9e0094048805f16f22f0c05482be80bf042c5df8025166a154431880131782193402f80b5097e0e544ec405f8c9e042c5df8d630d4a1ac462b802d05920b2c1678121006a0e4411d8bc8807b2efc1c88393016e0c14270803c806b0f545df8551016e0bec5ca8037027613842f28393083d009608580351792193c5df86310d7e2f1c04581170da60b340168bbf01220f3c31880131782193435f8bc70596009402f8bc2822f214408b4025977e154425a83910049013e5f88697009e0154182839705f5042e35f8bc70f16004c5e088ed02c61afc009810b0c7a193c5e3885d06ce1e2c5e088ed117e2d844138bc90ada04c45e14163901216ca098cbc90dba12b456d410b8d7e004c5e08bc7101217a2062c2cb0805009613184b9096a0bec0b18305004a042a023c361026100d620782810116193431886bf178e1af45e180351786103c140808b00262f0435f8bc704fe21740238360806b0d840628bbf006a02240478191090600b417d8053050e0f8c051802503921154100806915d111562fc8bc883930ea451485b900d21dda01acbc306c2193431886a50d62248c115803500a607242fc8bc8806b193431889230d7e2f0c0628bbf06c218f432786a50d62357c01a8059179100d65e1822b145203d42928035178e2f0c42e85d90bf22f2201ac2bf059200d21f1c0f501fa28a2143cd1d0bf903163268631012203146b08922808f2f0c5e4856d0c1601643a88047013e029424183e30d89011e5e48059178e049c3ca812901962efc4768a6f0bb22b0c3b98143008d09fe5e1808b0c9a18c431e864f0d4a1ac461c80a906c20afc14384571786013400e80a9057e0b241b08bc9006a15b41dc827f08aa032c3b944578daa149425b815b15be13d222acbc3179201443058a9f15d2120c22b80a708a9103e0098bc10d7e2f1c5e4891517850a061c88c57002a005c5e480110e9508ee00b8011002a1d2a045c6bf178e004c5e08b4313da27bc40185e9177e275c3268631178602442a8892309660e440628d60806b2f0c5e4860b04560dac2fc84570bb62ba2009c0130322022c35e86bf178e1e2c009897f1546172c2ef80350c9a18c432789a51246350427c8bc3043a1cc41b041918112023c01683d480271afc5e386bd01161e2c01a86310c9e1a943588013134a06444eb8a6914ae2f242b882e315b62f0a0c8c23b0c9e18c401a8013134a064435f8bc70d7a022c3c5864d0d4a1ac425a855305022f1c3c589ed13de2d0c1bc87fa8503295c5e4857105c62b6c5e1423b8c9e18c401a8013134a177c35f8bc70d7a022c2f6864d0d4a1ac44768cdf04762f1c3c589d714d2295c5e4857105c62b6c5e1423b9246319c292401383221afc00985ed1aaa18f432786a50d620224047802d05f600e43bb84150aa608ec2228bc8847708ec090828086a701a433941918bbe35540c883930112023c01682fb011e2f0c02988d3179217e41b04191806a18c432786a50d6226940c882e3179106460c8803f0c9e18c401a89a50bbe022c326863d0d7e1af45e48bc70f160d4c3058bc286a72f0c1a9809b1a8214f42584353843a3462140cbc301520afa11dcbc710ba30ac5e441218596048210ecbc3060a234c07d82168323004c2f6877682430b340c8845d08ca0c12045cbbf024200d4318864f005a022c2c94121977e35540908bbf018a2f0a090c07d05f504660478d411349041e2f68019003632ca051c5530a4a248c25e808f10e5011e3fe83670d89004e4b480350d7a1afc5e3804705522efc6aa86310c9e02442c98bc9043a004c051404793c6193431e804709f2198c1ce8bc8808f18f435e89d70c9a278c24b8395020e29bc35f8bc70f1629542b88d3f005a27bc5a189ed0ef200d46aa86310c9e1a94023833d067230444aa8367178606c446981211786234c0d88333050212dc08c8731148904864d280950112200417d872500a617043e840478c7a1af432689e3092e0e540838a6f0d7e2f1c3c58a550ae234fc4f78b4313da1de401a8d550c62193c11d808912a2103c31e864d13c634fc0168d5501120bec4a889ef0d7e2f1c3c58b4313da1de435286b1004a011c0908223178504860fa85e70b7e1fcc5e185c106a60484478440f860a05c41528bc301f6043c4e886f284771af44eb89e3092e0e5408389ef0d7e2f1c3c58b4313da18f43268a6f14aa15c469f80350c62193c35286b114be271425b83050476103c0d88bc2881f1afc5e3878b0ef2103a522cc49042d27462dc8216820f275c01a864d0c62193c5df8339012229144e88a5f1a76041a24bcbc9161a18f432689e30ada34fc0168b39168627bc4f680351aaa18c432786bf178e2ed45dc8bbf0f161de46b38bc70f1627bc4f68379092d359e2f6829f0112254417d803903e52ee619c8bb899df1f8c51f496f98b6149201ac03517911cce4898cef0e6500d601a8bc2820f13846aa802d060a02dc083403592de) (ReplayFast.packedGroup 6 0x1e82685cbc9079a1b4a67bc5fd121d33b606c830f060e2be41a083a7075202f40718ce902aa10da674c15700560bea66fc52512452c663b480c294032c643f18a009977013465d40d196220342661ca6f019632f464a8a54855315e415440358616032c18088bb10a2095c5e68095006a200265ec9690481291607e80f518d510ce52284329973234c28e4485890a301a659cbc304461482610cc21053d2c4e01f8b1296871c5402181f28d3f2f0c464880917810dde4be83768bb307142ec8bc68bd30d045744405879e27b44f7869f1782102c5a185e90ada275c59f847300262f0c3058361038a178c0748adb0262101420f469f8d3e2f0a657c5ed079e32da34fc0131191103e5e388090d3d0236046840e994f25a466141b793da27bc5e38803036d325e0c38c9895530e5448b8aa8991f02842764c7b98fe053a63ccbc10bda087c0fa4b478726106a4d6c9d7168d1dce5e188e118d513d6237852509e9148e3b98bc0871b2f1c35f838c837b06f41ee89ac883b16c47e7423d97820c9c29140eb8aa61072074c23d179103464b48c68806f03ac07484b48023034401b801098d72f0c10c8bf3043531a64048afa98cf35242b98bc89893312462cc97b160131262058afe907320e465e89a8985727b44f78579081628da612c6b51051054e4bd897d02a5308e404836d18b22f0a34ec69d0006143a0c1c5fd03060c12608cb0700791e36214878c91ef11bc3e3489d96ae227204bc083012e1fd23d5c56f0f5503be34a8b7911ee34fc0774bd996f21f3a3eecbcb13ae1f725dcc6710c621f3a5dacbc90ada0eb449d4bad997e0d044784ba38fc62c3c14449f193e20c125cdc91511922f02547c53f151d2e5e3238c2f16ae00b472045cb8b960c4203bc077057d2e565bb87f318f61f325b0c18f13f92d365b48b4189fe3dd2466c36706b6115a060c0a1018115d606588cd0ae92ce63388b4e908f04840aa8846966b1a2c054836102be04a46a2830495872f0440187d6936f0c9c4db46d584921b5255ac7610185291602184e693cf1a2c48c86798af22f2a26dc67909b5274e345852e93a3012417d49b5836226d20c2c0210032090c0c249c184860ca44f34999803e0064239852509d9258e1ca841492b70f3c65749518aca31121e2c3c51c060dfc5248ddd1bb6309470243bb80860eea253c4a71791013e0278bc888bb11745e143eb87d61a4a399c7331781249e0d68ab48867323c5df41978866065a008c011173524264738cde804b10cc01243fb93c60fea47bcb7717b123c64cc8bc289b313645e448e9994e2f0a0edc1db178517a62f48bc691ab34ac5e548cf9a162f1a464c3cf1a4922ae2f68cec855f0abc5e4489991322f2a2ffc5ff179510862f684208cb3273c49346259796189432c489d97961f3c64b87c688af115c5e34873969a2f2a389c4850e250bb62b882ec904f2d045e3482387ce23da3c1c9d30f050b864f682e08a1f143c7b64813811e248a3f9cb2d17951f7e00e801913511f46011801f13511de612382c48ee701044674751872613e45d7474b93de2612395c3cd1791164e3388b570122164a392c8ab058d1bbe347867f17bd19ce2928ca08cab2f2c5bc872a8c9f1d6c65c452391aa2f021efc36b175d03c60788c68833b2e5c5e540d3978e202469340bf92fa25ec05f85310a7203840648bc7177e20242f485d307bd033e6938bc6817f25ec4be8531149614e4295852312fe032c39280e1178e20242e98d270c9e341c2f48bc3177e067406780d312fe1bac3e38671012202fc377419d961e2bfc1a0819d0caa18d4339419d8ba6018c4648671012212d40ce81510176258a392c5310a72257238fc34115fd039621b83a902aa02f4072470582aa02f417d46f386821a5a377c96302a22d1c25a46d3895a1102339cbc90c06136415786d50ba623a2327cbc7168223b40648bbe80c7018c5e5464d81a61baa05fcbcb017603c405f87c712b6242c5fa870517862f241b380590d8917f610c803318d509be1aa826e88832f2421f8bf3088117ae5e388031a4d179e4098acc8bb73f9480d8cf68a2f17ac5d643bd904624241de41a98596087c0d4450f9ede143c28b45cb8fbe287a151c247054517060d88bc08b7f21445ab87ce82eb0e4c52c8175175d16e61c884b489c32f241f284e08a43014428e451b97860d6c39844e9978223ec4dd44e18c162f8211ac30511a608d41c144978bda1dda232c24918260a9222ec69b043201446744033843200cc1d444578b6631e421544559832084a21cc8e70ffe143438f8769122d107e047840f89fa12e2201c18f07510f8e12588510ddd0e5e587804117810e1e5e4861500b210e449d42cf98c2116c25e42878fc62d5c14441b7978e21440db8d2685032f2c4f18a2484ff2d54699426397460bea11dc56d025108063f18b571559072625682e3032b023c4d24191901222720b1cf67112a2dfc45288ad081212ac3a38fe71fae2a145cf84ff1ef104ee2368391097504c6338866f0f9d048600b8011099a1a2c274411d979215c40ca8bf3087d042e2b8856514a903be6118304816f20245e0408b87c60a7408780fb145100f64948616806b154c20e841f14de03bc5df402d9796212c5bc851a804b065c2904013804a05cc0098bc10c6218f432786bf178e1f8c0458bc9079e)) (q (ReplayFast.packedGroup 6 0x1e3c07144af808a03644d5870517821bc429580e1113a2f0c187830701962f2425684af118a2f0a257c4af072632cc18244af8a7a12ba462cce9017a0c3c1838059075112be5478882808b039433787050de214ac0708bc30616032c18084b114d227345e482cf12fe0114072830b06020544257895701c50116022853d1a311c1607088c5179225fc4048b0f0de214ac5e180e50616032c180866f0e0a12c448a857115fe01641a086970b0e12b2382c9ab01b223145e48b0f11e6202457f834112fe1bc41878307095a03743828bf0942b02f41d4458796e62d242c349ab81ca19bc1858301011e2c6c5a580bb1246037426147058e0a2eea479c58d0b1e038a462c809161e2bec2c6858f01c51bc65e188b110120c0418786f117920c3c18380dd01b201643758aff06820842458c023003e2f040b888d310e922764b48cc28de3301458786f08f7721d41118bc08f371864004479997822c3c38a8ac28bcf301458789128b1311145a3453782e6291411a851c8a57031c5df4433980a0e5c20a4425961623cc5388b530fa9106e5e5886515150ac65e58867162d05d647188b102e903960728bc281d72be41a083a881cb039415880eb109e213446580cb174e0384424857119d907fe5578c71155505d62f38afe81cb0ac4075884f109a232c0ff80eb0562232c0728b0f146d039615880eb02ea0c3c5e4884f109a232c065830108360c1c0ba830f0682016c107851d0442039220dcba7146e0ddc60280430fe2088402c80e483ff2e9c57c40e586820c3c18381ff0a6e14ac07241ff856203ac4658afb06820c3c18383a9017a214406582cf03fe055c07141ff980a0c4c185830706022f245e5855306d207fa1fecefd1a390b3e52a8c9514a50ac607588511796163c2c680e283ff2ba43228c250cce27da0bac0eb10a22f2c0ba858f0b1a038a0bacbc101d6213c4268ba7199503ae07580c7177d056e4b48b0d15f503ae473830f06160c1c065889d02b60b3c0758571018e037406c86eb19da05d40c783fc82eb28ec64a8b8f174e1d844c2864f04d2286450a841a81d722740ad82cf185a0ac40708cd5061e0c2c18380cb060212c406e80d90dd62f24075889d031e0ff2075cb8f17860ff402c80bd01c6130c0a8815508662f245e18059096222746028b0f18b62f04075834115ce3524633851d14aa157c2a981fe81d72c3c5e08c05178601645c78a610962227457c8c7512fa2e9c56b8ad5160e2614327866f06222a3c0558c610f7605d4441858906ce04a43bd842501d6295a2c4c35308b910ce51b8aff160e0d046a48c6714ae2a3c108851d0abe1e640ff84e88837245c56343fd97862eec64c8b2119810b3e2c5858901c5056e408880f160e231c158889d01c2103466a88e71f7e0c3c185830701961b5c6ad901d059e0384408880f160e2f245e180590ae232f44048bc10562227466a830f06160c1c06583010f5a0ecc256853d023a18640aa80e3017602f459388d302b6220c2a985490a9e294c5ef896b0cf62c844d58984859f29441678ce31fdd0b3e436837f114238e4404814f1c6a1d54408880f160e2f2465e8ef517862f047c080cb0962212452b8f45164226142a9879b1c8202ac6b78d5907fa01647e787ad118a35fc4e1811515ca12b469242b1913a03847c0840d10da0dfc4738fbf019636046b780c701ba03646ac8d3d11ae356c3758f451f9e40747f788a10dae38e41588e41145634cc5308ef5118a239c06580c71a7a3d14206886d06fe002c6b78d811ab2228471c8879056228ac0708d3314c23bd4434889d01ba036437588d717921134785888b0c76390436b8fef1ab640747e78f8119aa3efc1878307178637c402c8cc7185e10a42be8f171e5a1fa40b18f4d0c963bf4167840d1b02031c6ac88a1178637c46638c2f17920164473830f060e032c4d088351bba2c3c6348aff06822eec28e8403017a07945d380e30ec2054421942cf9782376c2748b91161e20d40218aff1c061f441a08bbb0cde100c05e8b0701c6130c5478151059e106a41ac83505a220da699c40d10da0dfc6b78d81018e35644508e39056228ac720889d01b2037446b86d70dd63fbc6ad901d1f9e239c0658d3d1e8a03847c08cd51f7e0c3c18383010ae2325465e8bc91dea23146768a3b0a1a1ffc3b08043174e11bc1a18b8f01c6063c5e1815102aa31ac5dd8059088210dc57f8447089616ec69c8b0f14ce2f041c28c53025d23167858bc9089a21b41bf800b114238e443c8869111618ec4048bc11bba053c5e18df1134230bc41a84290afa3c5c79687e902c63d343258efd05a220da158c89d01b2037446b86eb061e0c1c5908d2b174e0ac42b88c9519da0de4000894d0c2e038c05e8bbb18e62a5c58042b18196239c5e18b21113a036406e86eb01c20c4c187830706022e9c4248a5510222e4451b855314c629c46168cc1180a2c14158890106820e9c5e48ced06d22f5c28e855f0ae62312695c80f0eb12ea60c7830f060e00a44fe81f7068231221c2cba71a462ea20ffc1ff070a349e62982ce9a4b0e4c441440388062e3a66ac157061e0c2c18380d901c6356c2eb897f178602f41a1802b1796235c5dd8af9160220445838c9717022c841bc894d19aa185a44ec89d17952eee1a08bba9a3b192c7a64d19888a112c5ed47a18ac2) (ReplayFast.packedGroup 6 0x2e9c156404f819621745e4813110a6149405184ed14aa01b45b984ad0ada25fc02740af8a4a0c1405789228ccb168c5e4834108fe21744dc890b0ca62a3c3a8841f10a60c1223fcd1112a600841ce84f9072611fa2d1cbc90682253c4eb8a6914ba15b44bf84a68b232d544eb878c8a6f0c3c1838bba8433038429b813b061e0c2c1838bc904320c1c187813b0cca2f2429b8591081a3bd40158313061e0c2c18380cb0b46134c785844d1be20f1400588a11c7221e45bc8a2b10d2222c55e84ff0682175c7c08f591f7e3d1437a863b0aa62a3c4478a5513de2cfc5bf8af3174e3fbc33e814f07091bd65bc86951786227423986f4913b2de434a834114a225fc2b684a68b472efc42d8bc28b232b1c2d28bba84332b24567859d0b4616942c88b79043200cc1c5890f021e17f444ac5250fe30e4c5d8478d82362d3a269c9d709a5175e5e18cb3055e2f044bf85d719951bd63a88d108ccb032c0708a61018e2efa29bc5370cca063c187830b060e2f2460d818f178631cc02c84848ccb063c1878307177514de09d86950b422b34183830f031e2eea269ca6914ad119e5318a5686a325fc1e78af8827704ec5e141858616325c071413b97920384065866509a62f2407086650dea00ac189830f06160c1c06583010fe203842a9802b179214dc33286f509fe3d1477a840d10da0dfc0058f811eb23efc189830f06160c1c4648fef0f1a11cc51e89ef13da1d44665837917a222c457d8e390bce21e40518525060a19bc5fd813b030a1a5404f84ec830b16fc0988e2b10ba266c720818510d20e3c58a8fcf0dae10a423383508f1b19945e480e10196046c015830b01ba03642b680a912320e3c3c682fa8fe32f043f88a5112fe2c3c08d872316ae026c157802889a7295c52a847313de25fc2448ba70686038a15dc4890686038a04dc3410c16183a014c90d10a6026c039846d08de26e43e686951a32129c57484d3005233d415d485380b208423f8c5530dea00ac189830f06160c1c1808473147a332c3058b0f079e2254239875110a6217459b8953055e149465287f1175d2256157809b00b2084204dc5530ea2028c29283050ce22fec0988baf0d2a0e5404d8a2113b11fc60b98395154d1e361d18c4a8e471f1c5c546f58196275c52b8a69018e2efa332c3130c1b303c5e5453781c2032c53080c7177d13765e584dd189e1892257c917062224bc641448987462412219c6950d161f3a218c181043e31aa1c5c90f05990e1680d8b970f190ab6480896114a900ae01580c7177d060e586855108660f2c5e44079831a00cc5178d2900f2060a0c9c03f04461fc2022c101021e07e2015c04506260c2c244802b11962e2c381402b86160c4c022802b17961a2c312402b8326038444e80cb060e0c2c1878313008a2f0c2448bc916ee045c015830101ba036402c82ad0dea0e3c17d843112fa0e1465b85bb0a350ab65e08b0f1996183c51b897b06822eec2e98211030e1c0c59c82fb09860e441c286650716006429b82ac83270c4c022819317160ac20c9cbc9095e00040c944af97860114070831301960c1c185830f09122f244648bc111da182c1e78301095e2f0458788ed06160c4c0228bc91722320417e8d5b19a60d0c5c78ba912f112be257860d10ca19f4669805903ed18365e088ed1792182c17e88b70f320e6c2b881730422183454f8ca4895f0114257448993c6122230fc379161e1f8c6658aff146e2ab45d38ab319022e3a1fecb9517950d46785861b1e2e22144ef863b0fd23d9444a8b7f114a3de45cf8a851fae3f9c3a38351085e187c3918fe51fa63f0c5b48f7507fa3d8245ec8e716311fae60285ed15fd1cde5e483a5127512162428bc28e0b23b437846618cc22d82378c80919a51ade3f585f595ae2b1a2c0ca690f062e9c167452b9786062602c8188895f2f2c237893083132f0c0c484858c2a0ea2232c675173110c64f182cf0aa60e444418d190ce219bc3f9402b808a25fc01583cb19962f0406c80e3030e250a1c7c18712790e160008b770ba612140988bdb071e0e2a0c9cd4d01c505d617e86b71821039658d85fd05490116072830f06160c1c18080451796278c5e482b108362a2c3f98ba7119619c42b6873719da175c074412d979212b430a8a9113e101165e184af01c214ac0ba8bc90c02186437880451356227425688bd0b920d0447980e50cde03643828bc1018e0c4c187830b01960c0423285531732220c4bf8ce9086210b458080bb0f1e0a9414f85f511a6064c04a84e717be04b41c24465978612bc070852b02ea20444078b071792180430c86f1008a26ac44e84ad11e6039433787051782032c18082cf14ae25fc08e888302aa153c2a480e3017611921c2c5110b0105d625785c9068223cc02280d913561c145e086f10a56038444e8bc3061e032c2dd8af9122625fc5e48305095a2fcc52c82df070a14ac070889d095e17241a08af912fe16ec378804513562f24256877700860c3c07287051786244c1828a590aa62fcc462866f018e0c2c06583010ae229f4541811d1a460ebc0718175017630821c2ca8f13ca15b41c248c581b2037446b44af81c212bc4f288f3008a03644d5870517821bc4295889d1786032c5e484ad118a220c5f8855302aa0b3c68280e291e701144d5870517822f0c0a8839311a6))))) (q (q (q (ReplayFast.packedGroup 6 0xd0443288670ad5225e01983410b922fe23b9cf4509fe2e1239ac65313a51b4e01983410b921b4c2268ef500da3774524837f00162f047f781a3034e047c027857100560c3c18083070626103462c897b17a2301457c8bc3029e10c471c88790326232c4f384110e6a194c13f8f448e6b13fc0d181a71eb2279c3d084111f02194c1c28f0a8327064c5e046d392ce272231ac0330682013c44b811f16f20c041878313060e0c74015894f0a6e00cc1a0804f0ae2190431a8bc30c1601b45e086d3031e31ac3b98223043e13cc1ce87348da72f045e18571158a2b2c1d78ad90dea31342798c4711a61dcc59380bd148a33a43694897937227bc52189ed0946182c5e144a386f22be2019c0d90065017e5e1805e84330f3c15740338432055401980e281cb19c45ab86e109462f6a019c219073a0c3c1858301060e0c4c05e80e50066163c44b831d17b100ce07280bd005608641ce830f0616013c1838571178631ac019889719ca24744a786410c6a290c39a8ccb043e2f02072c0bb017a08641ce830f06160c04183867116ae039244bc38b19ed225605d82fa894703d41524219861e0c1c10c418989f2149460186e101ea0a9425182a6823f062408f86151785047e08f846d135d06261878307178606240714885929a326a1b4cbc10e2a1bf2197c32f0d5217cc1b4458b88fa23ba0b0c58b02c1211e4428f0b1e2d133602c860b086d0d3e17d84cd069d04862b680a9074604823abcc7f0ead03fe07f83709073092c61887fc8fe312045ff44999786063424c47e5925e2b540ff47a786820e9c28e478d84a22f1a3b1cdf908451cfe5df8a690f0a1d8a39ac46f015d1bfe481889688672d5c21946438d2a190c60346139792008401186128deb008c00e88948cfb0e745e4457797aa2b642bb467399fa2efa18ec24b10ba0c7232ac5510ca9197650488fc8b3f24fc4928c9a894329c4167449b92fe128424d45999c9a398a2c2c0cb197a325453044f792d20b3a1d0cbcb08de1972091c97f196d047e06e80d90b0a235c5e5802b06020c1c185830f009e2f0c27b8ccb178225d442e85710e6a146c08f847302b22e9448580e3017602f407283a90742048a08fc525137a1e9c08f85990b3e0ea2091cbc30246013408f86950b32301c39a8be88cab2d5466745919202237229bc46f180d0f0e6198838850f27bc5a742858dd62e2a027c0e1009d06962358672809f14dc02781a5034e0a120d2c0cb009e2f0c29b81a517920f0c180830706160c3c0158655050e013c5e183af19390a1e665859100da2c3c4bf897d17e6014455f82870ba619f4615802914ad0a160d1828512911a46237866f124516465e48ccb00da2c3c4be897f06822aec14385d315d208440988d18878724542c88abb00d90a1e3f18a3f050e24e439f83c28cab2f0c1d78c9d01a1069629b8df1078a002c5e1804f075e00ac7ac831301962f046ee89a1149237e42118e3910f2031c07080a9177e31fc0a781a51e8a13fc32a8bc90ada312c3488f0b1f0232742268fef14c23bd41c246cd830e038a332cbc1044600fc37f4655809e0ebc015868b08de24445e446138ac2342a2fec97d18bd179671582d107b5175e469878e8b9b05ec10d45a594d2168e3b687ae8a6f2f2c23785368b4319bc45885e7014516764588d0a8a6f2f2c02783af00562f246a544f792fe2ed21c2cbcb1f7e38d43aa8869070a222c680410d821a134e0228c5b121d11fe0198c90845f02844cc421997862f242b68059086e2854674406189f613e427b84fd045e08ac1a985250bca153c03084168247047c0918c4a834b275c5ba404f8626013c5e588990d15061656f8d4882ff245c639415792d2272209dcb0f0b99013e06380cb177e04ec10c804f0d2a2de45588157179203842698a611f0225fc55c856d18fe0c2c183817f17861724253417f9fde01b40a78bc318fe22846f88ef5089a3c2c1e28e391456002c43c88691116390461784290afa3c5c796885900563d647df831306163d1427f888f16fe0e1406e80a90c6a325c423818482af2efc0278b7904322ac434a813b1792241c5e08bc300560c3c1858307019610c407080d9183615b45308a51017a11cc67488ab00d332dc208404f978604ec1878307009e16742d283a900b22f22027c13b0432013c56280690276086402783070196038452886cd13da0de45e4866115f101a6034813b0432013c5e1830f06160c1c065830112fe03845e4897b12fa174c2c880c712ee2ed45df8d0f0af62b140d289ef122e198432a8d6514ae242c001806d0ca63344051406d961e183a034c0e10276086402785a1158a063c3208ad917860c3c1858307019611fc4f789ed179201a44be8d0f0ba60e2c48789530f9e2a5428385c9006617f4292839d0fe101a623f89ed13de0de40c78bc315f201644fe404f868214dc05e804f0c820384065847f061e0c1c5e1806d0a3a08445e4830b0602055c2df870d095a023c223844500d2149423989ef13da248c1bc8beb02fe19d445d868f194a2f7c4fb82310fc9055e574815701c511fe08d87cc855b19c45f586130f9101b602c8bc8809f2f241a0830f060e175c5e48ad917860c2c183847f0602032c183830b061e00ac5e18ad9018e2efc33289ed13de0de423985a3164614dc05e834110ba03840278759185a) (q (ReplayFast.packedGroup 6 0x61c10d41058e9e04122c8ca6f0f160b3a2acc8e51a2511e623c85588ae7159c270452f812e0c12291c3a706822f0c1098c19177513362668bc88a170d942b9879a832332240c841058efe0412270c05910351376584879e80130d9434186b30011134e4e18c3f0eca1c9a25dc60900111266459877c892312445e44273804609ca248c0cb178601fe02c807e891f2e3c3ed8ab7155911fe235875088ab2f0c30a818d07b20d8402c845482d705ac0bd858f0ff1069e0d3859b0c2d119e7ac8388886f3d144598b408863211446f8590885326845e140c1859a13f406043b59792138402c807f07461eca033c3b51881017602e80670c7d103666c8f0b108510162b9861100110f665e180590c2a12621d0cbcb0cde0e821dec2fb0072350a198cbc710120cc21c5ca7d08cd0e1649482fc870714542888bde86ef001429d435180b217e2198cbc70f162d7218fcbbf0f162a3218ec5d10f99035636180d4861f03642ac430b8d2a2ddc312418b8b7632da0bbc4b5097605dc0c543078a4a0c1433e84f285bf2f0c02c89fc858b1944319892285770d043028af885572f045878382853311541d4427f9e162f24226888a84e700741ce84f483e3000c48b415d8aee31d205ac341074e1a6c21b8bc30d2e057446940ad98c202b431482c0815b02d405684ba83a307440f842578af223d211ecbc7035a0c620fcc1ad063d07665e485670e6d067e5e484e107ca159c02c815d0c4106264cd8638829f2f0c0d68430823f2efc3c58672823b259c01e40e597921584253406b8cbe315c2b4403394de1a82014c6710cde3392002c005178607e4019804f0ae20c3c1858301060e0c4c306806b0c160f3c34f88c90bc62f042f788ed055e1364014885d12a611fc1828ca501ca0d140b9826b143d00a6035803306262f0c305830f079e178c2f7869f01960c1c0278301061600ac002860d173623245e082af0ae213640148a4312f625f42e9818880532c0c58e82ab03f223b4378802908e627bc4f682bb0af20da438a879904f20ddc0b98bb7077a0a642028ce480530abc0658029121a294c429846b017501ae01983130c1a07e418580cb01c201ac5a289d71546142c391406b80660014189860d1786013c2b8830f06160c04183806b19962c3c4bf8a4312f625f404d85d3055e13640c4406b9be20f14005840d114238e443c80051c56266c0a78647085211640708f811fde00cc08f802b1eb20c4c08e830706020c3c5e18159178200cc189860d023e07e40278b79063a14dc098806b0006179c1118cb3033e31ac1a0897b031e141c2bd8aea823b39045c582d11062406c08e4189921a214c5ed411d906e0622035cbc10a4a02ec491839d088a1d44035811d07ea155c1fb816d0479067e5e185e719660d0458040bb8a4a204c1824005817634ac189830b0066095c672800503f2239c02780cb08de0b140ec8d65123a067c0d1871114720f6406387fe83b30c4c019860c81770014001827317860c3c1858301060e076400f802302b202ea002c005161e0c041878bc3180a064c183815903b30c4c185802b0066095c027857109ba00d442887c7086611cc208400586260c2c015803304ae2f0c0278571061e0c04183800504e60c4c185803304ae07e44738bc3061e0c040278307068a07643b482df1786008c13f815885bf12b416f801d06622f0c028801d068a032c65988d3007e0d040388b0101da1ed451d850c866309fc5e042df868a12b41398bc3009e0c141ce811d12fe06145804005922e2ab40b987e30fc22c9c5e081590622088c002830509ba00d405088510f8e10cc4cc42c586260c2c0198257009e290c48e898084ff1f8c3dc80ba84e70c4c185803304ae07e44738bc3009e15c418783070c160f3c34f88c90bc626ec5e085ef12e21c743f18ba304e60abc26c83450ed20c143dc805e84af19c45ab865a83f3031c5df41899e8a3c2c30d88471e2e18ec4ef8fbf0ee505665e08a4518c904364088a7e819b10c401a40bb8276332c1a0897f00be0abc182403380662f2c23783130066257201ac68b006901b630c8828806b11bc208403380660d041878307006a02ec036860b178502ee5e0807388622f0a01ac0330682013c1878301060e00d4225807300660d04036860b178501ce5e08bc317e6064c11188ab043625fc05e811d02aa038a01ac02b006a103444b863500660d0408f804f06160c04183831300e6172403640738ae2149439a827f1e8a13fc436837f0016113477a83411eb22f045e88e3910f201cc436837f00162f4471c8879089a171c1e68fef1e163e040a7838480e701cc2db88ab1fde053c5238f0b1f020e12039c52500e61a54321815880e714940a8873500d21c240398473067e11141c987c709220b7c44a8c34806b225c369863500660d04027857100560c3c1858301060e214446585d306a20cc444c8bc10842134c05d80350d2a32dc0c480690e120544039833f05f6124424782568177134c5e086410ca601a201ac02b009e0c3c08f889700660d04465835111322f042108635060e0c0418584d3019a2efc36985d3066215c465b852502a20564039847305f621cc05e80bb0ce20e2c0fc8b43006a0e4c08641598a5e328460083af073a31f416241518746056465040cd9782010429180cd02a2154420a48998066) (ReplayFast.packedGroup 6 0xffc0ff827d012a000c038891701ee2e4a13ec3050f5909de13889130609001e02d8367048a06cc0f88205000e086a138c36700b61eb2122c36700b6233c5e48005077107c60f8866f03f904f6537878b06ce016c2b187af027a031e063837083fb238402582770f160d9c473805b097212f41cc80950726200427388d314c608e4138814300ea1dec1b887c1009e1f0c4678741040a0f02092c277024a0cdc40084e714c608e413887c107821d043e141f186ce016c0bd8bc8836f064c4b7419b9a0619120bdc1b10bf105e64b5837916022a5c30b41698492181a025c19b040a203c0bc805b033608144638169101206cc3c588e70ea219bc20f88d314e6012c0034179979615e45d2404b85260a5c593400786ce06cc3a8866f083e234c346851d068220243c588e7138a1a442dc8395036e0cd43b0817b0be630140bc83f103fe2f2430c836b06662c9c0ac816d0516149417d800703e2012c07687b509cd06de0c7880f101206cc3c5836705fa25ac62c88ab0bce07d40bd86d5072e240448187a914c6029408587ff0f7e04a20bdc91303ea149401c817b05f505a60cd88c703661e2c1b3805b0bda06dc0b48c570ea219bc28b841f11a6147430485fb048a0e5413e836b097202240fe427d83661ccc40f8cef0c0509162f689c50b1607f614b8293048a1baa0dbc1b317962e945ab81b70b7e00b43d687510f32085413e80ba82d3016c1b3819b0f1617b40d988e70ea219bc20f88d31452147430485fb02d20e4428b86e709720254048808904f60a5c1498801162607f4051803902d60bea0b4c7510cde107c46985ed0f16239c5d789c50b1612dc04a827b052e0a4c4008b1303fa35740518169007221c41ea826316ae131c12c46e7918e06cc3c5836b081e1cca28bc6a50a2d091601c81fc8337066c5e588cf035a0d9c02d8bc90b7e1a545bc87ad0ea2090c3848cb30bce1cd20cdc19b119e06b41b388e700b6091437387510cde20bc20f8d1b197109162c7858d18ae249a0cdc8cf1792001412180a7048a066c1de46e786ce04ec3f18b0f068220cc373851c905f244c3a888b10cde02ea2d5c5ab0b620a62416c3cd1791206e73680051cd5085634a86dd0e11068e0d081a30429204e23b853f15310176095805c8b4b04f42d247f9889a293a3f4ce490fc30b4463747659c561d9221bc43716d112de048898a816312f456e84b7177e02542a988e7100101de05880768f73270c4d447ab901e2bea3cfc8e71569149e4bf85710a4e294228fc97f0aa6147c52947818446014403845a391ce168a09cc2fd160e253409c42c186b630da15bc4ad058227da0b3cbc70d820ada007c00f11d6059a3a6c0a50f01126677f874c886f126421b447188e231b23cdc6bd14a1093e30a877c8103036412780808c671a3c31941cb83962f0a3cccbc1036217b448942cd889a2f220cac2cd03291b4e3698f0b1e2504de2b38136806302a4018405580aa0ee233fc97d1789108610185011345029e053847115c110664fb84188583028433f82dd058109766058ba683b310843bb40159792005c00a825d03b11e460548975184e288a21dc341042210ea2b7c56f0f2237c43ab42b7978e03841ad831485330a645e142b5856a0adc10d46898d2a1a2456645358cf61a144fb43b58a6a2f0c5e48d4d076914d6588853512d22c023bfc4a916d2127218ecb7906391d965b28c6f05a114d629a83410bde20245e38c0d0ec91df65e1805906b608423b9cbc70eae376c19381f88d57108c4e380f8893b1274355401d8ac200741ce81a48c8f22244e386468ecb1c6c5e48561178633fc3178be1074e0d6c04f83a3087628c4108474f86c229ea39bc1ad11f11cd61a0860b15fd1c8e111821f0f411c565aa89d712390b7e5e1835b05bd085651a88ed04290ba61748bc08e23196451546f58eae22221dbc059076d10ae5e3849110ba10aa378ce4105a2392467c40f981f21e446f88a788853167c4c684291bb5062643b81888c0b194c32c8879145618122d0c46f0b4103360668bc281df2ddc077436f8bc60dba369cf2f0fd11a7e797883e8cfb3cbc42c461b8c36211a339c61b1e3115f62be8846878b0f1471c400b878a002a1bfc37f1c6d19661bf8e388ca70dfc005465193fe20ba323c9ff1061167e4ff8e348adf31fc41641e998fe21b207cc1e91059018607c8060887310e45df40678f66019a1f5c59f05f901e603c8bc2832f065c41a419b802a066a0acc159178507060cb83ea801315bc004416b838205aa06ac3e501a9190e4eb89be86a30d445e141f983f22f1a320cb2d179508be4f1822e8b7f16fc5e5463f917a2efa31ac78b14c118ce1af87aa8a2f0cec28b4575849615d2008c3d1002118a64d68bca8c43278c4cc461190c2302a2acc559178d11e606d8478834f068c0d343dd98ba2f2a0e7c0dd07ba073c5fb406b80d62f2a197c54f065d0e3e1ce86f4848b09141c745d192ce19622e4c9cf113500f64b289e100790eae35e8c54870337c41e283810b9239ac1d5863918f61742154c9690551062643c81888c0b18e41d5418983120eaa2f7cb1112d22bea2f1c1e910d9174671c8e350ea9160e2c189b48b33390416885988b93002c71c88788b031e2c2c0448988da12222e3c8651a19170648a85c08b6f027c6a2812880bb0174182459b8356))) (q (q (ReplayFast.packedGroup 6 0x8be5c0861d129a2b340facac7031e148a0f8c3930825074e29f83cd1779066e4cb87f881ef3bf407b416f8b5216bc1d44159931a1fa20a1c98d16c904f65e0880317c904be2238d26824b22ac3bb411f97821f8c2ae411781521eb465d8b348223159405489730f161fea085c09f028604a207bc6730da503ce73587e0818f087c2e6400786ce016c0038bc11792239c3c58d07000a0ee2058c3d70a7e234203dc44d14d501d63a1870680e302a434584d4800f1e2c0038a6901621db4038807507821d045448933161a01ec68b8ba105aa0a34505874480f72d9c5b8837480eb239c1028717027a233a038c071000e11bc664407180e21e2c0038a6901621db41b388e700b603cc08f81e707821cec1f783bb00ea049448a8bc880eb239c003876d00b60d9c03880f3023e079c3c58a6901620f0439d83ef0776045c63488e7000e1db402d836700e203cc08f81e70f1629a405883c10e760fbc1dd8915179101c603d8007024a33240388075079a2f2203ac07b0f16001c53480b106ce016c43f8cdd13aa0de44678afb022e0c7c08880c680e3001c534878b02160d9c02d807500e214e44ce40718f1629a4058876d11ce23444a588cf1a0e047c102807080eb001c534878b00f6042c07b88e70eda0d9c02d887f19ba0b3c4ea837915f6301403a412581ee1e2c0038a6901620d9c02d897f041e0f045e4873b0ada0fbc09283bb081e0014160812b087604ea092cbc90ada29a418f87d2822f079c4128070822329a43c588e70b4a0c7a058c239046e168a03dc11112fe17b447380070eda01ec3c5836700b602c42b68bc88163045c10f80b102dd045e1b3805b02f62f22058c09f0f2a02c40944111800e29a43b6878b11ce152c08883d70d7a0eac468811f04d2341c0924111800e29a43c5810b0bda239c3b6807b00b60444097821f022e1ba45e4412f800e016c1b381b10a3a0d042f688e70eda01ec48381f4824b079c038411786ce027c3ca877b0163050c69e407b8082010c08f40758f5a2cd40e9874e800f001c23784731749001e003853f00f625a403a408d964a18fa03ac0070a9e152403a88e10aa61e2c377812e80f701d410f80070aa61e2c1b388e700b6152461d8551022e083c03d8bc912fe1e2c1b388e70ada22e4469809f025608ec0028143024a2cca03dc15900f6045c5e4897b000e153c61d854900ea23843c5836711ce016c377819b13c62a2c547808d07722874451898506f102365e4820f12fe2384110821f06ce016c124806d056e314c57480b1068202320cdca6d179105660ac8bc912fe1e2c47383b90ada228c45c874f12d62b94092415997962f24470836700da314c058819b046e20740ac41258ec2143208bc07b000e153c2a4807511c2088411285530f160d9c02d82cf14aa15c408b8bcb09b613cc2db88d3073a2f2208bc78b14aa15c452981250d4227b40c2837917920e7446788d3000a07c203dc0070a9e30ec2a4807511c2154c3c58117179608bc107807b0d621afc62988cf0162207411b8ceb077501ee473878b000e154c03a85490a9e045c117897f179617b461d821f06ce016c5e4807b00da314a117c221044a2f2c26d821f04460d9c52a8571045e1ac462b8c5319be09ec2b4422f844208945e584db043e088c25d8c5319be09ec32f41f1813e30f2097c2cf14aa15c4560411780ea001c2a4854f0dde0d9c02d821f0446154c3c5812f022e182c5e4411792fe238414c8bc915d211141a9822f0142045c5bb84ec825f0b3c52a857108222f2207fc2cf14aa15c42088bc880eb0d9c02d8075025e03dc28e834102ad03ce07980fe833308e4673412f80b60d9c0bd8bc880eb001c2a989a106ce016c29f85490a9e15440f880950a3a086c1a0818f00ea016c1b381f1012a173c28e40759fde04ec6ee8bc900ea18045e5901d1792016c1b3868d0dae086c0c78fcf0a3a06641a08f810f1637c43d682d70d163efc09782451c82221c15a8d2b158a2e9c2b683af1642312a097c341115604ba122cf451e163bd400581e91bf2108c1e288790eae26343aa886917921134445863b06ce016c7248cf91916293c0b18f4d062e31bc3ce83b883fb119c3bf41f1800e154429f855306ce016c0f8836700b605ec5e441f181ee147410d8341031e257403ac78b11ce0494107897b011a20043b08075174d01ee5e4856d00f504be1678a550ae201a42168d4a80f732dc45c8cdf060a01ec0978093165d023611b808d02b30efc5ad83ba824b294c57c8b29040a15e204ac1b3012901d61bc875e800f001c5e5866f00ea04941c98223043e02ea092c07511c22eba003c00700ea23840f38b57150208dc5d7839311a60d1455487db0af2045c34a80a1196901d6003823703ce0d9c02d807501ee14741a0815702760eec397873d077d03de65f8095835a233a046c8250c1d01d61b3805b02f62f22038cceb0775001e122800717962e944f689ef06f1001e003866f03f9012e5e483ad0ada0e1a003c66f06ce016c12281b30436063c28e83410d1a07c4404820500961e2c473800700e2025402d83670a3a0d040ab878b11ce13f427d849f00ea17cc455897f1792220c30c84ad13ee04940ac407584e2149401f81f480e312f41ca839300e202543c588e7068a023403a84e70472245c3458c75196901c613b8c0517da) (ReplayFast.packedGroup 6 0x32dc2f988ab12d609246b2874b015613b403682be83bf2f2442d8bbe839710b40e541cd873a184a0e5c5570a4e08220ccc47311ed064677f864a82c72efc2a3839109910566011802108bd050600c801b08bd04e65e58b790b7d04963b8875d0db1047e237852509d903fe4b58a04811b08fc11b86fc80eb05f4282405d8af2294a02dc78b1792216c003805d00b629dc07f8bc911ce01d4046824b108a21440c88bca81ff25a4092408d91ce174437287fd14ee09c467f80ab02c60a2a02dc78b00b62f2c42888e7000e2374102880f179615e45d24075979201fc00287fc80db05041b5405b97920564036846f00ba2f24046885104962114345806b0ce2016c58681cb00e90236036884d00ba213c5e48007023e073464489c90682016c34d821f11e21a2c2378a6f0272066407f40758d16216c054856d06c230e40948273011a01dc54384ae80db1e2c036800711ce01d435f87fc82f31df42974075979201b400388e70ffa001402e8705178216d4305846f00b615b41ad851b0efa0d44409812b0a4a09c4469839d194101b600388e700da01d4360878b0ff901d60368bc908de017400388e700b609c431a878b01a225a461685710ffa2f0410281c7000a0c2435489c913962c8c108851d196601d4112822102560d2426d830680db1e2c5e488e7000e1ff40bc806c83331a2c391869a80db2f24237805d000e239c02d82710c6a1e2c53780d1185a1ff45e08205038e055c4e58b2300ea0d6c3be851b06920a54036851d0a4a314c1cc819883af10347a641398272056a0e6c1ad0366115a09cc2050271072e0e681d7124105ee12f809882b3032c03f413d9c820562034c8cb15f10176003805d0f1604f40348bcb0e922f240bcc6c10a7e11dc1e6837680d32f2402e817b040a04f45e5878b000e239c02d81cb10721af429486a70d661b043fe806102c6213c6408bc1174e01a42e4819080d306cc5d3847717920f343458069179206cc5d3853f079a2c1c44283951106112c223844903be0d040bc8c75031e32620efc69b113e314c39640698e461a6c1a088ab187201a20e5c05d027a2f2c23b895c82f704f402e800711ce1e2c5e5817b08ae0384395895082f71b042d9413d8f16001c473885111ba081409e885102c62d5c62f413d800e017442888e70c461b045e483cd000a1584622405d91ce001c02e8bcb10a21e2c46e82051796058c2bc8ba4824b1e2c0b18a7e81330d540158320810f21446ad40619012115a02ec05d1792049430583cf00b62ba422484470d1611bc3c5800711ce1ff403084570496214440485d51782199c335836302f501865e4860b0f16001c473805b02c61d243fe845706c2092c427820503962bd41bc83a9109225340c78571158a1b1434a807719ad0176003812517920f3c305805b06aa01740f3846f15d21a2c2228355038a0f3c4fe85f900c2323c1a94083810e0c1202ec0050d7e097c0e2835506420f3c30585f904221ec4041860b06aa071410885f9000a1afc12f832102c60f3c3c588e7123620243f18b0f03c2213c501813d0fae212457e80430ae214f42a9858900b9020e5e088c9037a077c37584c3092e12b404180990fe904960038163024a2f2c4288c2d040a15e45d2412586c2001c5e4878b11ce016c092884f0ffa00141dc412580b6001c3c58bc903fa083c5e08163174e049211ac98d0de10496345846f11ce01fc054856d1a9629b4002823b11c21d243fe8457049606cc61c80cd0a3a318c5d6803f085a0492107c1630f16246c4278ba7161e31a20fecbc9000e1e2c47381fd02c61e2c48d884f174e2c3c63441fd978207f442787fd005601fa0fec68b11ce001c3c5816306c2016c03f80a90ada00ac11d82730e921ff422b824b040a0de461c8077109225341828a1b175a25da0b1c84d101e30b2003c00702c62144125860682f70f3c0d887ad0bda1a2c305817b00d2156c0f3c6b10269058e00388bf109e21340b18c89161a2bea0b1c00703ce058c4288bcb108a092c0c88bc883cf001c4228d6f1be2178c6fc86ab118639ac30287110c723bd42be81631eb23fbc428901d1c8222fc427884d1f022e9c6848bc91e162f046ee844d03ce322c4d08a791e8a3214527898d09fe3d94724888f1ef21f845cf831703f9079e003884d109e2e9c4608a7f14d2079c42d8a8c8323325c4af4163800e058c0c688bf109e21341b3805b174e0aec14c8d091781058e0b18191000e22fc1b3805b109a213c5e482350ace05f411680011902083c57c83a31a9108d60d58187174e03aa116c7b30ae60bea0c8cbc1000e213c42681911782001c45f84dd02c62f241e688e70a7e2edc5c889bb1a122c3c1df8c8100860a0c174873b0b1209e439c822d0fc634bc0ff8841122e0d1411a422d868e08b44204163852626845e4800704e2113478588c31cd635bc2f18df11bf21aac42287110c723bd464588c1109a213c5d382cf14d23d14527860504fe32147c08fcf1fde214480e8e41117e342436b8ddd14f2263472480f3062e3d347df81628527001c426884f174e22fc57d8b0f17810a36101869e83332c343f288e703321ffc31f879f0872079c18881ff06f60e12145c76b099e2f7213ec5ab127509ee065802b0ff509de1a085230dee1a5c0c0805c84e325a42c84245901224d211ccb5707f5)) (q (ReplayFast.packedGroup 6 0x2f1c518816686970d2c5e343e19782090c19387bb19550f561aa824312a50a3e5e380e3136509d6147827514590f4e40286108783006400d812c866b0c8c19a43bf8aae27421ddc557115d0dde1bb8bc6876f0fd42c54245963a09121d5cbab0f990e267158ddb03320e221ccc44b08810cce19989f6871331bc16842c98592354217bcb1105ee17ba1c2c44b007e1e021bdc8ed1012209a1bbc32703f10dc64408bc686df11bc05d436b849609243814365875e138c4bb43638496090c20740c38766030a18cc3b506310d4e45c80ba8693094458d403394de1a8c4b4803313b50d1e18280650a39045e1ad80d9022d015606e8054866f0dfc12743079b0235fc39387bd060d07ee3c581fa828f051c60942cd999a0b3219ac32b13ed0c7e0708812863b038c02a431798960e74371431399f20b420c8c1911e990c362108f4c861330fc08240b188d61b0c0584027804e130a183c7bf0d310c0e7f38fc31fa609dc2ed404d84460d6c02643019a1220345e58b571a12201462f42f7900a30aa174c35b0a550b665e589e307f90b5e11d8408850f32c47f7828685ab2c3c6158bce845708ac290852485a7275432b4293852615ba163cfef0e8d01be16c806e858307140e38afa857b22243dc864685773efc4cf42b587a61d9a156cba710f50aa614a8bb0852f25fc5e942958a2214545ea4137819204da149c9c70ec50a2e10f84088203327c5778ba681f303e44e38100850f08e47f3842f0e8e087a141cf7508c509de54288a684e73d9c7bd42559eca224a127c65310f1002e0058878847f406c456423ba03612aa11cd01d115908de80e886a843f4074255421b961e16820bcc0d902f1083e5988bc28247354c0914209909a100a102c88505f907f634a862d0559079e3c4867e83bf0c745e541cf8b362f0a0e6c84b0471072e63b8bc6803b008c00e41bd849e2f0a0afc78702bd06de0e68bc88357072c5e341a383462efa0b4c1691795066e39b8bc682d709540b5419982721942008c3cb0911003600680108327066c5e441398ade167a080c36f084503c61b0856700b209da077cb05163a2c02053c63b112102961b3835508ad02863408365080901b60008c8080c32f2442d405f8a7e3492027c3e107ce08b2022c6b30d0a142a018c0ef10a22d5c0cc8045086601841aa803101de01b40e28bc90c160f3c58780a1055e080456c838f060a090c02f4045808a03bc5ab806100da00b40528bc88063018409c80ef10a2064c0368bc116ae16fc2198199006215c402781af00da2f04029806106aa02a402280f10bda0714181830d0202198c05381de827304e40c9c0ef008a01b403080130b1a163c4938bc081df01140368bcb00c22f24052c58d0b1e038c1ad81c50c160f3c1db856d00b2027c05286eb039e1df469b4045808a06ac0778193171503be2df8ba513de27b44018b5710a22c3c100848f156215aa022c1930c1a0182018cbc10bda02a41ad81c509de0114332830100610116054835b0a4a03bc0c082f7008a0af20d5c06d03262f044648bc883270184189807f1791014e02981bc82bf201c5684117814a0eda007c58f001d0186030885b179102ae1b0879080d72d9c6568917104101865e48bbf0f1602ac03085591795018603680ab08de182c5df878b081e1564030833104960d9c345806b01421f8c5878671155a2a9c56c83950e260f3c1c782af060a060402f84df090502ae5df80ab1796214446781cb10222d5c62f40ab80da2f040d8860b177e239c0e5811710a2188c4678367102232cc2bc8b57169e1a5403987a10155045e0b4806d979201b4002807e818b25ec069406d9792216c036406f85a612b2036cbbf00da202446781cb109e2e9c5878afa80db01b45e4800500fd01b65e4885b1ab201bc0368bcb179240747f78d6f022e3e0406289691782057c0d9815a82bf2f240368bcb08de15b45e08b7b11c21a2c054815f06c2028422e8341139103167358ddd1492194c2b7865910f23bd42f08bc108de15b434580a902be13fc7a289a11eb237c40628a79131a1d5431c861b01ee18ec7b2888f1ef22e7c254849d16d20e2418b4117978201b45e5846f179215b45bd88e106c201644af81870356086a037cbc910b62efc473807f000a032c0368bcb024202a41b0856d00b22f0469e83b3197601bc5e4885b177e239c03f80cb1a7a0d842b68059178201b45e58845012a11bc08b406f88de02a41b0868b02be2cd44698181187201bc125810914e5031e0d580c682032f044708193036e2c9c2928101058d077e0aa82fa818b37746f88361178226847358249004a031422941cb909a203c467411f81b61d32088cbbf0eda29a40d18a7e809b0134346406d80da2f044288b57199604ec3f18b0f12f62ab430f8ab1050d028605084fd09d901b65e4885103be239c08f806d03660442036c06d06c2047c2358bc90ac201cc06684110d2a16fa088c059022101b65e481231792077c5d6815700d9047e0ef88511792047c467800500fd048e47883410b762be43d18122823f077c4288361012a2f244078811055215e44f3806d174a02ae40788110af201cc3c58851019a047c2b880ab14b61d2c4b5406d901e20442bc8ba510a20d84111809500a2086c0c3803f08961e0447886010c322eb4407881113ce15e43c5846f0396) (ReplayFast.packedGroup 6 0x1c6c2b681e90ade196409c8357015230fc345822988de09641a780bd0e4902be7df84ff1eb212d45bf828d03dd005e5e38bc1179206e40a9864308de2f0c1ad8059022e08a431886490c7a004417d8017015e088c3c7422997822f1c5e181ad06b6347a057c56d083e02ba0f7c45304dd07b65788758818707a407c86590852271c09c40b98a820ab201ec461177e23ec01e80c30fc610842058d310172089c3d3406f895a01bc0c08535045231ac1098341198901be256818100de0b0a0a9cbc702a60b645e4825f17860d5402c868b077202a4130829b060107865e38355029e06b402c825f0d1602a413083010a5a0c940f681e103de0adc28e877706820a5a180c56d01b2038c2ab83a3073213d217bc97f0aae2f4c160840c84df2e7c11c41fb8cda125a0b7cb7f03f5054e5e18bc7177e054c4b48a6f02de2f2c1378bc905ee108c529853f0e5611ac1da88d084df09bc5e04277971a0bea137cbc3178e054c1aa8157179201fc0c2852307461b320b7cbc3178e09dc5e4415382a605bc100cbcb161e2d5c100826f17962c3c100885510ae30ac6248ab107b909be18087cf0bfa2adc402855482df2f245e382771785054e77a8bc31cda07a45df8bc11bba26842b787110c7210447c08bc9084610240a98f4502de2e7c22980f7027a37c43ab416f88122f0c5e48bc1178e05bc23983dd0d2a11b405481b904de11c20b7cddd0ade39b45e18bc117922f1c0f486051dea1c4431c857d09fe3d645df8409084610440a98f4509ca3e0431b816f093d10265e18bc9178e09de03f812104c2038a11ccfbf0dae09dc6588239099e087e10f840885eb3efc36b82f488232f040cd8bc2868f097c237868b0821054e5e58153154508fe5b684a904771dbc454823f081208ec36b84ce83af12640eb409f97860d6c5e98bc906821c041d38185022e30dc04f839d14621df41a343c98d0e0eb45e1861506b601642b683c883f726545cf81fa893f3efc36b82d7996209dc11f84cf05ad09be12d826e83f73efc36b81fa89372efc4bf83cd1545125e5cf840519620bd64cf82879fca0a1a163c9a303810a1e45482c705e90706146820d050e100c0e0446589fe127a1cfcb63073d03165e38bc108c60314665428b9f022e7c1458b6d1ec208341018f45016a19b20e5cbc71012072a1d8cbc70c4e103c2998cca86eb126c55142f5897612dc20441c7838e34245e042bb9fca1352143c4ff014d07ee452828683832dfc5cf81c0816b2c340fd8969016a0dd2145c76f115208e4204821f05760b1a0e0ccb104ee08dc267828a820b07040828eff07610b9e17382f5092d0cee2a7833b08c90ba65e181bf05d10a4e0f4829317850b1e7f482c689ab3fa439442379fce08da267cfe7058d13267e28fd2897b3bfc33944bb9fde1c2a11ccfef047108fe7f7823e896f3fbc42f42558c76095225acc85111d12be6428890893f19f4448413982721d52214c98d0ea9080e1018f4e867b0cf419487fa871321bc5e4422b84562f0a1bdc42907110c961928bc6863f0dec5e340c78d820c7a00bc0c71785003e00b800e885303e4214419981f237c4415842917862d944e38198809b01345e1448996a22dac5a74081864e02046798b1a890f0c9c6688a5f011206d223ec161093d110e0258bc2823f05f408f82fa87db2f241e7835b15b60cd419040a197922a4c1978bc301420d321e4c77d0d1a121c22143bb97860d6c23d8a31062a0ba407143a188f612221cfca7116161f521c3ca3107750bf63608ba7139a2e244fd82fd1256197459d43838e360e821a6cbc908f62f0c026848906b606b430a805908fa036404b81bd02f214742568393073e0e0c11083c9070e157c1f64325864a0d32255ca6f09ed0a9617181c902e20a92187c47d061d127e0718376892b2f2c5a88b6b0f910a0e24a84ff0505127623c8cda88ff11fc05d44978a12298c52e448f8f162efa154c3930551118e5e088fb08c50e965e18bc907b206fc1ab89b10ada0e1c1d280e309c20bea246c04b1785122e3c588670b8d03e607c8bc280a70374029405d994e2c344b48a6f016a203c02e4489978606b417480e30779119e5e38327035a0d6c0be8a2d0a7e1c641264463901a2e42230cbbf11f61c84537841288732f0c6f8843882df05bc7e7445d94d6114a22bc0cb0f161b42229cf5909fe265221dc3af08810e263b289a1071110e64d086f4886713fc07341f583ea31ca093cbc306c2314409341a9830206a2217c36101050c266b787df0611095e12b8bca82df2f0c02c835b0ada06b40de804d02de26f208ec9e9023910462b6829b082100b65e58b570059030e0e381ad01850d761ae8828885b10b45e3404d835a0132216c0e306b6260a1b9cf5909fe0dca1d9c059076603a2211c0cb00fd10865e0840b0185107e2928bee88272efc3b085a6818728045e0406d84f601b43d9404f977e09c42b38b0d016a239c4b48175009e1d84061440d830e2eea05ac81112da2bea027cbc306c22c0457d8523197e061c0278567016910164598b4c880713fc23041a982e206a21ffc9a5097234b425a43758f560dd21fec327035a05ea1fdca17141e295a1f7c01907dd0c761ab8b8b0e3616342c7831d05090f4e3ec83d287df00844968c151a21019e0be806687cf082c17d407582c201d20b3c48b091a)))) (q (q (q (ReplayFast.packedGroup 6 0x2f65e483cd0a7e11ac4a982af08fd02e6124868b04c209643f88155023d01a6124806881432f0c1258c3913ba0fbc5e38bc9084615b424d8059095a10fc1d180e300fd025e4bf85e880db2f0c5ac8bc906c2254c256856d00b22ba445c85e90c021864103870902761f2c01f404597920114177806c80df2f2402c8b0f178e0d5412481670d820f342b380e1008a2a6404b831b0a8a1a5c37b8323089601bc29a888c812f0d0439a8bd3017e308a04acdf1052501b602c83cd06c209243458071036e254c07287090c02051c01f40698dba06a456c8688809f2f242b383cd06c20924345895301ca0fbc1a083651a1500b65cf86370475005e5df8bc3009e005c422802d012e2c8469580690f1601b44088849150615c41bc894d174e08141678a63179201646658bc1012a2e04473839f08aa08bc0fa8b2b152e00ac62c8341024d025e1b3835b0ee901b65df802d009e2c8400b8d2b174e1e2c03482cf14c62f245e18059108a332c5e0809501de2e04473839f05b2209c4668af90862334c075832f164625845eb86ff031e2d7c3678a07158e028454986b5069901a65e48bc3002e00b40278059177e21145908d2b174e332c5e0809501de2e04473839f05b21e2c1e680c70ace233c2a68d5710220de41b38903040a2c1c4a68069068207dc13e8ac7045e2b4c1734069929a332c5e08bc316022a5c13e8acc809f2f245e18bbf002e00b43c5804f018a00ac03f404f97860d845e480591e1637c414981e90e2239042268659049e3efc36b8017005a021c16c8bbf0f16268422a8fcf0172092c426884f174e332c6ee8757046a109c22c888b00d2005c05c884d109e2e9c5e183611792016401682d9177e1e2c1e6853f08ee05f4022804f00da204465f80ff06f2081403980d880db00b45e18361002e02e44268bc900b22efc3c5804f02fa0f344278ba708aa016c4738af915f603c42918c05030e08b4036839103ce18aa034cf8109560b3c77a8a6919163d140e089a301e606e446581ad00d2048c07581870986025a05ccbc908aa3f3c5e189a106c201647858d591be20a4c0f487111c82113432c824f1f7e2efc00b88e7073e1b5c016808705b21e2c04a80c3101e20244088ddd0eae08d42138459111602e47c084ab1dea322c6b780bd1be20a4c0f487111786268400b80c3101237743ab82351e162efc3c5802d017212ac77a8c8b1f022f242268659049e11644458e41084e11547e78fbf0dae021c08b802d002e2f0c5e4802b00fd045e07989a303823d1450e84b0817b02f45d380ff109203bc7a28571150607044d1813d01e6065c40d832f0c5e360436581af029605341ac86b5041d02e600b80c3101e00b44088b0717860d845e48bbf012a01cc02c82d90f160f3429f84770ace05f4022804f022e2f0c00b80c3179200b416c8361101e01645df878b009e14fc1e68a41025e22ac5f68bad0b1202e2097c53f079a32dc19f80b8822f045c5df878b11ce1d8436c8cfb177e1d84209850d008616245724117974e03fc1bc820501b300041ca822d110604bc0e740c39792005c5e18bbf005a239c13d807e817b1e2c3b089e50db102e636a8bc2807f112c01f891e809b39045e08ddd13421bb201ecfbf014e05ba016c01700622f0a012cbc704ce036418a4017978e2f0c1ad8df1002e0b645df815316422e0473681cd005a2f046ed846311f6150401e8b87073e2e9c5838ef5129a17244a08f45009a2f24063802500962f0a012c6b70e4e3f3c7c08bc9089a35640f482930cb2093c2f08f0b11162c8c3ab8b0f0dae0d6c5df82c114b62eec53e818f1ade2b1c0618ad30c721b1c7df8c8b004a0b1a026cbbf02a6005c590802d1782118c5c38b0f18b100b65e1801702a62f1c1ad82d9170209441bb802d000227844bd894d0c2e11f407181f5152e31642918186805b35640f48df1052619641278e6d002e2efc5e38bc305b21c3c1ad837104a20ddc2c28ef50bc23e0419384570d6a3efc0d689a1065e054c0e686d716422e0405c8ddd0eae10a431c857d005a0d041d38523009a14745e48f0b069a063c1678227089a322c7e7894514d21fdc3938f450382268c6b78024805b005c5df8bc717860b64387825106ee161477a8d5903d237c41498659049e39b42f089a102a62c8405c8ddd0eae10a431c857d11620c9c22b8fbf039a1b5c5c08bc9089a00b47e78117034215fc4c98f0b09a6322c05e89a31ade009205ecf81038202f47a24117802e0b645e38bc306b60dc45df870f02a62c841938457035a2e9c17e82cf04362c0205eca6907f5025e1a0818500cb0e8c1ce817905f501560c283a309c6099417d80bd0c4901360f68ba6805b2f0c02c8bc7037206b4197835b152611ec17483a1037a01342d584850d1a10b407184c3012e0c142cb8221044a1ad41544017802e08043c68bc71792054c00b802d0cde2f0c08b805906b615b423780a90d16048446a874f00aa08a41a78a3100ca02f46354139819604aa066cf0b0096064c7e781ee805b150416a4017802e00b40a940179ade39b45e38bc9002e15b46ac8ddd17822f0c6f889a11162009461f8034802f39b46ac8bc71ade377400b8bc9178206e409c863903d215bc32c824f08b2186c1c18fcf018e3e042b6844d17860d6c0d68f0b132e02bc4d18ef51396146c066413984a2) (ReplayFast.packedGroup 6 0xddc0cd8585134e2f24785827f18de3e0477a8f45089a11544cb89a3149e3f3c106846508062e7c31b849e806700b45e18361179209240088bbf178e0ddc0cd8371065e1ad42c281e0805b013c00b82d103d238ac1bf85991c8237742b7898919f23c2c0088033177e01141388ef519163e045e4844d066e116413f878b005a2f0436b897f059e10e422a8a690a023f3c7a289a31f7e0702027c02d17961a2c019802d179609245e08bc300e201b464c40459792005c0168bcb0cde09245e08bc306c20bbc2b383cd008a06040b886dd0a460b240348535087501165e483cd0ace2f0c5e0817d002e11e429f8059005a2f2c124866f032a0d8425686971396220c02f839111a6073c17d4033978200b45e58249178600ca016cbc1179211346ac81e9002e38ac1bf8599066e0b447208ddd0ade262467c845904fe3c2c00889e306d62ddc5e189a1177e13fc05584231f9e0114212802d179215b45df8bc3084602ac00889e306d62ddc337868b08de09840388c99009e01b40c7897f0936155c28f8a5b011233c425c84cb1a9100b658b89a70fe61254158841b1e8a19c45d38439032a03bc2808997032612bc0168bc917860d844a984ad0ada016400883cd1a1617a41b2402d9f0212ac08d8ef5150635bc03f86cb018a206c20180c30059011600b8bc301563f3c5e08bc909fe11340f48e2b06fe166419b82d11c8237742b7898919f2116413f8f0b0022278c1b58bbf1cda0ddc0cd8c6f0b0a3e044cb8ef513460a342578033134e3d141068403173e12a424f403386c2254c054868b04c203ca008cbc306c200445e582490d16254c5ac8033161e025a019c01705a235640f48e2b06fe16647208011179602544c48cf917860d8412489530d162d6422f803301522f046ee89a101723e045cf845317923c2c090856d062e39ac61f8c6f132e0a346f88d6f020900465e18361177e00445878bc900b2108c2b683630762254c090804518d204ec04d897f12fa25ec6a482af094e1bdc0fe85d309ae1f7405d4045802e2f0c0088bbf1792108c1d88121089a3c2c16881e91c560dfc2cc8e41012a262467c80331cda31bc4cb80a11e8a1fe42298b9f06e63e04106853f0e5611ac46889a3076a3bd2008c01705a207a4715837f0b32390404a898919f200cc5e18bbf17822f24785844d084601bc02280f1008a005c5e180331c56390404a898905a207a41bf859919f22f047858bc9089a108c0378ddd0e5603e40db8bc90ada2f0412183e102da047c00883a302a213f42ce40f99cd631bc07c80a91786275c6648ce104961e5c03682be81f3265c7a28a4f08a60dcc10684eb087232a2078cf8101b201740784045802e2f0c0198e2b1c8202544c482d103d20dfc2cc8cf917823c2c5e4844d177e108c03782490d1601c464c804500da3e0402e849b01e32e7c77a8f4508b901be1688e6d033631bc7c08997173e114c527828d1e8a268c4f58ef480672f0c1b080f1161e048c0788b0f17860d845df8bc900b2108c2b683630762254c38d8117006631a409d809b12fe25f44bd8d49055e22e425381fd0ba6135c31480ba80672f0c0788bbf002e2f2421183b106c20d8c4a9871b022e11340f48e2b06fe166419b82d11c8237c4149898919f2116413f8f0b01563f3c27f8f591cda31bc4cb80e5006603c4785801705a207a4715837f0b3239046f88293131233e47368c6f132e0cdc22c827f01ca2f0c5df8bc908460ec422680ab1f9e14fc395846b00de23441da8ef513460a3422984a9093d00ce7c080330c6e3bd44d1823b16da3d8407c820c82472f2c124868b12a62d6404bcbc900b212b40908bc718d2025c09d412186c209244a9871b022f2f24054868b04c204841a38301070d03e67a280a193ae332467080a081e3005c5e180ab1f9e02a427f8f5906c20b446ac81e91c560dfc2cc8e41066e2efc5e08ddd134215bc4c48cf908b203c47c080f917960924337868b04c201c464c8953032a117c5e48f0b04fe03cc2b6831700da30fc2ab871b1be210e47358d6f020a0b942808389097a0394101828d0c6e100c14540f981e23e040f480171c560dfc2cc833705a239046ee856f131233e422c8bc1178602ac7e784ff1eb22efc5e48f0b04fe113421180f90246017406c8ef51e8a322c52780a70c6e08ec5b68439022d048e07c81e9002e38ac1bf8599066e0b447208ddd0ade262467c845904fe3c2c0788f81178602ac7e78e6d18de265c0728637093d045e1868f6081f32f242b68bbf1786108c2268d5903d2005c715837f0b320cdc1688e411bba15bc4c48cf908b209fc78580f11f022f044d080ab1f9e02a427f8f5906c21b5c124866f0d1611bc130807119322dec4a9819511b612b461f80f300ba01b477a83750aae322c7a2871b096a37c421c8e6b1ade18dc1be80c309921dbc14340f397922f1c180837681e32f0c5e0856506c22f2407980f11de903ce5e4844d03d2005c715837f0b320cdc1688e411bba15bc4c48cf908b209fc5e08f0b01e613fc7ac8c8b096a12a4229828d134610e428040f397822f0c02280ab1f9e127a078c15702b635242918cbf0746061c24e40eb961e31a4158841b12f60ab2072cf5909fe2f2422684b481b32f2c2458cc8818b075c6f883da818703e44c485011dea32a40eb83c7080902fe45984030865)) (q (ReplayFast.packedGroup 6 0x31244f2864f10f9005600b80091be20a4c0f48e2b06fe39b40c4899b0c7200546ed875700521f7c03f861b1792112c0018bbf00220cc40638f8117860164226846f0ada17a466283c91f9e3c2c21f83af02fe265c5878011177e055c6248ef50af6268c0574029806a2f242b6802917922f0c02c8048807f00245e18059177e0044198835b161e032c01f40498cde11bc1a9403f8f0a04ac62484ad0de500a65df801100120cc400b8bc9018e2f0c02c82510cde0d6c587871b0ada22e41828049021600a42c3812b0e7e0be417f8c4900aa2eea01acbc90ada00d2014c1390135005600b8bbf0022002419882510cde2f0c1ad8b0f064e06b41978bc900b2005440480d1000a1c7c190851d0d6a07940f182a50eed005600b800917862efc008833106b62f2402c832708ae06b4128866f161e005401f87310292272c38f8cb7103220740f58c8709cd00565df801100120cc45e1832706b62f2402c870f08ae19bc237856d00ea0d4a004c0111782013c0148bc300d22f045e18bbf009e00245e48059002a09c402f844b196e15b4602800300222efc1e0843f0d2e0ebc1a0871f02fe22ac62c880f102225ac3ad8a110201017e5e4856d00bd01a65e587b7137211cc4f789ed06f2056c5e480590ada02041a9405f97922f0c02c88b900d2013c008802906dd00560348bc31792016400b8011009e00a45e0817d0ace14fc23b80a1095a1a5c4e58bc90ace2f0c02c801717820044027802900d205f429f8477014212b434b8341002a342c1d78c7300122efc3c5805f060a000c65b8917180a1fac4558c59102225ac508875b15dd028604781190b72035a034cbbf009e1e2c5e08011002e00243c180ff0df2056c5e48a69098227345e18059170200a445c804b00d2209c04080a10a7e05f42378525060a023c25f839101ae22d408f40a18b0212c41c583fb0fda2a0c6a7408183160aba004cbc11786268400b8011009e00a45df81e91c560dfc6ee856f133611bc5e48f0b0096113402c856d1f9e22e40348e6b031218e46f8888b0eae01fc4cb80e50102005c7158ddd0ade013c0088029178601a47358bc113422efc6f8875700fe2f242268f0b03d20dfc0c4888b133618e44cb804b1f9e253c0508bc3009e2f2402c8017002200a45e0817d05de02ac0ab89cb030a17a400483a301ae0722055c04f00222f0c5e08bbf0f162f2402c856d009602ac0018019089632dc68585e9180a0ebc0bf88ab12fa25ec5258a1103aa141a055cbc9006902867c080b51dea268c05740819e8a02ec0c9800308960abc2298fbf0bd210fc4e5844f075e3bd465b817f13461fac455820d12d60dcc2bd823880d32f2402c856d117211bc5e0832706b606b4128832f0e3600140dc89b70d6a0a9421f83a301020ef2027cbc10022005c5df8bc7064e2f240348b8117860d6c0d6804f002e2f0c050404f97962c5c4f1824b175615d43e4804f145a09042b682cf0ce2161c2a984ad11060e441c985d701c500b6128866f02322df4016406983d2005c715837f1bba15bc4cd8e6d0c72062413f8f0b178200447ac84ff178626840258fcf014208cc7a284e50156004400b8bc301422f2c5bc8bc1178e06b4119835b179208f4233846b0d761abc03489cb045502ae7c08df10eae01fc0c98453173e12a424f40a1979215b402c88b9178e0d6c38d8bc1037219bc128832f06e211bc35a81c908820e8c17d80818102175a024c35b01ba070c0248d1480ff050c3f0407597862efc008833114d22ff41b886a90d6a01d440688051032207453f86c9174d01d600b8bbf00220cc41938b0f1a8e09445e18aff0e3e17a428e844703ba2f7c3348bcc802b05f400a807501ae01fa04dc011177e2de44eb8b55169e2eac55140979ab20c2203fc17d02c200541f3812c80e32f1c48088e30ff901be5e18059127616c42424069978206b41ad817d064e038429f81f9049609345dc83910b722ebc630888304ea116c43a404f944a094c0fc404582b2050417540338952127a016c251182d004600b8d5903d238ac1bf8337177e39042cc82d1002200b46f88293131233e422c80331bb6013c5e580eb13c62f1c73689a70fe612545e48f0b04fe31bc7a28b53089a265c527806f1dea268c232820d08060114016804f002203ac5e383d517850116022897f079a2f4c7c08a5b074a2c745918b9f0c6e29f47e786cb1ade1b1c11d8435050501165e1802d009e2f2c5e48059002e00444f187f30ce203ac5e38b1704962ddc1b0856d11722b8c022806908961a3c384406f805a004402780eb178e2f2c5878bc3177e04744b48a6f13b60b0418c86a0809f00b45878bc31792013c634880912fe1c7c036c24906c215b434584a6809f2f0c5e48bc7061e013c5e383d51785013e02782610aad013e3458bc9178601641248b59095a17a45e1802d009e2f245e38cc504922d64256830f00b20d84054856d04c222e412c844106021b540aa83be809f2f1c1878bc9005a2c3c5e1836105ee2f1c5e183d50d16013a034c3351a31013e0088b77179209245e18b59095a011602c856d0bd20d94220403383d2005c715837f0b320cdc1688e41005a37c4149898919f211640088bc3177e011400b802d161e2f0c1b082490cde06545e48059006631a409d897f0a46060425685e8808b2c5c075824b1cda) (ReplayFast.packedGroup 6 0x2ff47a28bbf178237744d08327035a1d5c03f861b06ee28b42c28f81091a3bd45e48f0b1f9e322c07b844d134611941068403173e12a424f400983d2005c715837f000a2f2c04a899b00222ff47a2800312fe1b5c19b8f5909fe2f0c00489b9199627bc4f68df1178237741bc89a10eae20b40ad8bc91e16050c7c08ef5089a0c4c434857d19163efc2728a4f16fe114c5cf82d700963f3a004cbc3000625fc5e38029178e2f0c008800517962de4001897f17921c6c1ad8557068600245878bd31a1230ac1748185101a1f240ef83af00aa2a6c40540099792000c5e38017002200145fe871b0aae0f347c0844d03d238ac1bf8095133639b431c8189178613fc7ac8f451782377419389a102da0fe477a857d1e16012c7e78009009d00a60d681c6801337c43ab807e800b000c5e1882d000a012c7e74005802e38ac0028bc7012a39ac001897f1be22efc00883311bba1d5c5e18bc1134201fc0f4837f133618e40048f4500523c2c0c98bc9089a09c477a89a3041a100c0c4861b132e11947c08b9f095203bc11c8bc70f1612844f1885d14b601c4244850880132efc0028bc70f1600a4001897f14d220b416740059792001400183cb12fe0024065809e8013000c4bf8017000a2f0c58782c106b62f2402c8bd3068214740168ddb005231a4004801117022eec0638bbf1a1220144068b0714b615c46a485b1031e0ebc2fa869d1cda35640f48e2b06fe37c4149899b0c72062413f80351e8a3c2c6b784d310560dec0c980a7158e2b4c20e8a7d16463e0425084ab0d8e3bd417281d70cda100c2028b9f0ede12a417a402d80062f2462183d1018e005c0028bc3006a2efc01e802d03ca078c469855314de07c2002cbc1000625fc00b8005178606b45e480c700522efc3c582cf04a219bc1e58487006a11bc01982230145001600b82511782000c5e483cb006a0f4401680c7065e0c9c014897f177e2f0c0d6845706ee001416780e30aa61e3c110822511a60a541c9846f175d00d601a800312fe00a45e480c7177e172401f403580522efc534800312fe2f041938bc9018e00d45e1405598e62b1c0c78bba807f21fc43d403d8052000c4bf8bbf064e00d622b82ce8053000c00880170dae07a4715837f177e19bc2378035178e39ac198878b1782377404a8bc31be2266c0c489a10eae18e403f861b17923c2c025844d079a0f441e589971f9e3e0406b80e500aa3d140c98453173e12a401481b30212056c37c80891dea297c66f89a31f7e025c10681fa80532efc008803506622f1c001801717863c2c73581e91c560dfc04a899b0c7237746f887571782268403f80551e8a064c22981890c36265c0728bc9079a3e045cf84a907a20f2c06b804b00b219bc014803f019900a65df8011006a0cc4001801717863c2c73581e91c560dfc04a899b0c7237746f887571782268403f80551e8a064c22981890c36265c0728bc9079a3e045cf84a9019a00f45df8011006a0cc45e0800317862f2423780550052155c0b683d10796035c32488d8807b005c0018055006a2f1c5e18bbf00220cc47858e6b03d238ac1bf8095133618e46ee8df10eae2f044d0807f1e8a064c5e483cd1f02012c7e781890c361e2c27f8f5900be017401e405f977e004401a83311782005c0018bc3179201547858e6b03d238ac1bf8095133618e46ee8df10eae268403f8f450326114c0c4861b132e03941e68f81173e12a40258fcf089a13fc7ac8ef5134608347b08b6d0ede0bd202ac01700062efc008803506622f1c5e18bc9079a3e040258fcf1cd607a4715837f012a266c31c8ddd1be21d5c5e089a100fe3c2c4cb844d0312186c4a780b51dea268c0574035806a2f045e1871b000625fc5e483cb14620d6c5e985571776061a01ac035002e1c6c128846f0cde000c4bf8327065e04645e483d10796155c0da816d1766001402a8bd30682061428d839d043901565d98cd1164e015409983f107ea17c41ef400586be1ad4002405583e628cc1f983f7131d00d601a846f179215b400b83270cde094438d80030aae05b414f84a516f500d65e0800312fe2f241e68bbf10fe2f4c43d818512560b4a002c451000a26da019c0290f1e155a014c66f0112337c48983f1076d000e0088003006a2f2c0198281162e2f1c4318861178622c45878029179100ce0f480171c560dfc01a8bcb012a266c0088bfd1e8a000c3e88bbf1eb213fc0198bc3006a2f2c0088b79000622c458783d318562f243e68863005100ce5e38e6b066226e40c486391bba37c45e48f0b088627bc4f6827f0eae11347e7837909ca01fc0ad81931dea114c4d1820d06e600ca027c193134609541068f6104e6039c11f403f977e00443c5885d00e2005c2128b79003e008c5e183311782234c0b88b271212255453a8a7312060d040c780fb15960a8436d8961191900d60018bc3001100a66248ba705820d043be40098046006c12483610d1602a469a400380222efc0048b0f06622f0c1ad802900122f0c5df801106620d6c5878bc900b2000c40480050e3e15b400a402997962de41e98c2b17921f243e680591756218c5e9856d058221ec1a08d4900de0ea41d7818f05c22a6c5634015983a1a5a001cbc90ada00240148bc9002a00445c0844b00062efc5e18059161e0f0421f8697007e0ebc1a0817f158a))) (q (q (ReplayFast.packedGroup 6 0x2c1c167879b0aa60d841a883d900b214f419f8221044a234c1d4844713ee14d40c78c5305ba14640ae40059e8a35646f880090092000c35f8e6b177e2f0c00586bd04e23bd42f08caf1f0206ac0098293000a26840d8860b0bda1e2c47383cf0b66209c4678d03014a001c515884f00e618e45d3850f0afa0b3c2a9833f00f20c147e789c31ade0d44415813d1f7e1b5c07b80a716fe229401980030bda002c5df815f03c6258c1024033809a075c2018b9f196200cc202866c804f003c0018bc300922efc3c588e7001623242c6858f004e1db453489cd04d201ac576804f19b9009e00180491786003c464858f0b1a2efc1e785ed0b0606c4305800b00a606ac013881115ee2bd4583804f06c2016452d8073075215c429e82ed095a063c562809d0d2a2e0409480770166024c16240278016000c0078d53178606c45df878b014a01cc2878d591be200144d08293004e37743ab84291e8a012404386d71f7e23242c7858d079e17b42c1805b1f9e239c73588cf0356209c1c08639109e04f45d3861b007e3bd407b80a71ade013c7c082cf16fe154c452833f060a270c02681d708062e7c6588033080a19b2029c3fd001500fe0058bbf12b205d2013cbc30092002c1fe8bc3177e1e2c0248809014a000c0d888c90b1e16341e785ed0b06016c005840f0356213c01f815f02ea08141ca804f06a20b3c0f18c28801f2efc3c580030092003c35e800b1782202435f81ab007e0b3c2a9811103960d9c18f840f109e092c13885c30bbe0f3c5e1800702be21241028571072a03a46a68059082a027409580270159003e5e18bbf00922f0400187e30aba20243c588e7079e002c6818053005607140bd8b0f06460a441958be3010e09ac0078043122e2e740ff881712f20e54342867b0b7a1062029cbc3177e1e2c5e08809014a0124001860b0fc61574005840f039606ac4278007174e057c069800100b2353402782cf0aa6002c5d38205072a2f044048bbf11ce000c5f18b0f07d61c744ad83110b8a1bea027c47703a5012616c800a807f2f1c4be897b193e033a019cfbf0dae00ca01ec061178500e67a2820d017d00ce4cf82370576087a018c553067d00be575831115ea1bea008cbc10e3a261a005c0111796002c5bc8bc90ada000c1e78bc30c1613641578033177e000c5e483cf0ada2f0c30580111796002c5bc84cd075e01641b08b61176a2b1c017871b04862f0c1b08bc90ada000c1e784cd0746182c26c8059055e020c0dc83270062007c029402f805e1c6c0e280a907460b7c47480e90d360ae407183450c4216546a1891711fe010c41e803880672f1c42e85370e2a04c405d801f006500e654a8a9d0fdd00be38d8243179215b400183cf178613341d1860b09b20abc5e088b103720c9c018805280172f24001856d079e2f0c56d8039177e108c266860b09b20abc0058bc7122a0d8c1b08d1112a61a3c26b83050176030409f8675056d002e0018bc91786182c1e782af0ada136437080a906c22b6c22484cd0746071431982430e360f546888ae3171a012417d830509ae0cd4071802f011e03040058401080e04fc0bb40399eb213fc7858bc9089a37742b781e9178615b400183cf099a0e8c5e0860b055e136437080391cd618144458659145618e456d82db1c8200f4715898918de265c25a8bc700b20d84041804f1f0200445da8fcf007e3c2c0f48ddd0ade19645158bc9178615b400183cf099a0e8c5e0860b055e136437080391cd618e456d82db1c8200f4715898918de265c5e3805906c2020c027801117962efc211844d03260a347a28055134500fe2298b9f095210e4654803f09d63d141068f6116da00b201cc0a9048606e438d827680632f242b68003079e2f0c26683a3007a06e412d860b0c6600c402c803911d21ab4216405594d2275c31489371de9014e6798ca4809f02a41b0817d048e1de40c3806680972f1c19381bb167901260018bc90c160f3c15780110e1a15b426c8214807f004406c8bbe807b2f1c0188bc280732f0c1aa814f0006354c292860b036202a41a882df1a9a014c2b6847107d213c41598064806b3f3c016c76f1f7e1b5c18140118006004400981688053000c5df880f15ee0432008c24900062efc00880290cde11bc5e1802d179232741e7856d0c160e8c1ce82af06de007c0b5828f006617fc3a98683098e1a4404484830662038c1f64033977e000c5e483cf10ba17641b080e8805b2f0c014846f0cde000c5e08799071a06c40188119179232741e7856d00b223241ce804915b6163c4698c791322100401c858b181100a6008800317920f3c2b680291786012c64e860b15b624541d783a3073a0abc2238449178e0a3c0e2835b06ba05ac2c7834b167a1984182832b066a140c17184db0cd215dc32d8b79158d00a65e4856d00060f3c0088bc1071a253c337846f0bfe0cec3a9868317862b6c01883330549005e237866f00062f241e7860b055e0dbc66f8445073a0e4c0448ae900ae098a008c00317862f241e7860b00d9002e0e28a648013002c002c2930789000e008800312fe00145e58b7900120a0458b89e3178e218c3e48bc306b6005c5878bd310f60b045dd894d034e063c54d848d158d005e004800500222c5c00b8bc305022f1c1ad8df103d238ac1bf8095133639b431c81890496) (ReplayFast.packedGroup 6 0x460108017002203ac5e040178022376c5248bc1007a38ac1bf824f1f023c2c5e4860b122a3d1400b8bbf1ab2002c035827100ae15bc22683cf0562106c2b5803f05021254125804f1dea266c29e8df116462c741c58e410d8e15c4434844508960e6c3ab86cb06c226246498d6f11161b8418982bd0bca1a4c645802709d6064433684650806101401c84a9006a06342d682c2803f0f5452f89f512a5005e5e4885a80232f0c00f8bc900d201b41258011002e2e9c529855300be2f0c5e4885a80bf2efc00580030062017c3f9839b0c1617b4083833f0ce20654217406d978601ac42d8bc880d72c5c0054069807e002c5e4885a806f010436f89470206058c298803680770ce4111803a80cf0bc417982e680bf29bc6904015802a2f2202ec05d00bd01962398064806300c40014065872a27cc5d7403d807a0002030c0011c5607a41bf400f801e2f2a003c0071795017e1d58bca80bb2de45e54005800a05a202dc6551795015e2128bca80ab164c5e5405397ea2f2a027c11b179501364f68bca808b27bc5e54029966e2f2a00bc8671795004e5a98bca802321945e5400f801e2194433801300222f22009cba71995003e3148005800a00a2003c0910089001600380050026150c3378bc907ca001424080850a7619342fb4007979201345e38491009e2f0c003860b079e002c124868b002e13e426884cb098a13f424982cb001e0afa00bc0131716163c2c68bc30c16013c348808909060a1402b8bc3002e0d841084007977e2a8c4be8006809f216c5e1404d9792004c18e4049807a0002023c5d31795011619c817107c624345f34025978600945e4860b026e03240cf805906c2011c041403380662f2a012c00b000200145e58b7713c62f0c5458873049619c40ca8bc90c160f5c2b3819f15b601641b0844b0105001601286bd0009010e66f802b9792182c10c4021801600f2006cbc313422f0402183c315aa26a40158b0f003e000c1948c33008a1f7c3e88525003e00ac0018043135226845e08bc9001a154438c824d004101161a2826d141a11a43388bcb02e60d22021c043071e2f22021c16513422f0456c802b161e000c7028043102a11a4556867101221544259404393422f040158bc9073a2c3c0c28afe80430ca43e887df004227041e18b1f02e619c45878288807f278c5e5403393c61902018c3cf179100ae01f8243001600c40e289a117822f2430583cf00562e041ad80590ada1984019402b97920f3c3058e051c0608c43e88355005604d419582b700b22ba201fc031038a1f12019cbc90dee01bc4a283c2805f2f2c3e487c7049600ba018c0310ada2f22018cbc90bba133435f8bcb13422f041d783ad073a26a41e1824315aa00bc563818f05bd00be34a8b7907dd00ae0e28099142500a6001803c804f03dc52780450a01009601280b1000500965e186c101c20d6c4fc81bf00fa0ad2011cbcb16f2067200dcbcb0b261902008c9151785003e5e1885d16f2007c00d8003012204c40078341002206743e789ed13de0de4251871f15420972007c85d003e006c00180251012003c19e8490801f016400f801b004a2de442e8131000602440078023042e084c60f8367004d0046001801f0922004452f8248804f2024215402381ea008a012cb7910ba007c00d800301222f0419c81710046016414c83608047007c07d81310539007e01e80008037182c02c885d004e182c02c8091003e19bc00d84910045006e33780910c16006c5e0401f803e024442e8b7902620092013cbbf0bb20d84108402390ba0d8401140258c16016400d8bc106c2008e045821106da0cf200fc0910c1621745bc87930262095c012801b8046007c00d833902e206c410e829c804b19dc5e04011867202dc19e400f81fa003a004cc05161a2c3c1cb8008801f043c14e40099782105c256817114ce0744153400780162dbc3d2400597862f1c002800307ae2f240cf8567122a2e6c2e08adb178216342c7817d01ae1ecc17d85051532082c4698990800b000c1eb8bbf0a7e11dc5e48b8301be036c37588c917820cc412480031792182c3378361017900065e48049000600041c680031786182c0248001178e1afc0e28bc1161e1f8c5df88fb04a20f3c00582df06b61df44d98059031e00941a880dd07760044375830b128a00bc1a284ad15d10006024800300021afc35e800480032f0c0008003036217b402483cf001610f42c6858f009e0014015835b136d00160018001177e002c1388caf000a2f0c02c860b0bda1e2c0048345079e06ac5d382cf06c200c4041400197822efc3c5800508c620240058009068a012400183cf1786233400086bf0d7a177c0d5800f01d100065e18bbf0f162f044048005119a0164001860b00921f8c0058009068a0f3c23184e90556010c00080c7038a03a4104800e80032f0c5df878b101200144668059001600241a280030356072c2f58ba7160e001c30b8d4d03b600041ca84ad149a2bf2007c571109100264f2812480032efc3c58049001229040af800080132efc00287690f1601240d180018bd600040274005801e2efc3c588e70092000c1e7800b178606c401386bd000a273469e8b75005215c405283b2800b2efc0248bc30016000c35e82710d7e06ac35886a50362182c2f6878b079e00144088af715ea)) (q (ReplayFast.packedGroup 5 0x39b42468fcf0016005c7c08d6f000238ac03080031ab22efc1ad80251bb615bc004899b031218e430d8019003a3d140098bc9089a00542558f0b1dea00444d1800f041a100c5cf84a9003610dc3368021003e198452d80051be22a0c56b830705c9008600a8bbf001612ac00c8f451f022f2422680231cda00946ed80091e163bd44d1820d000238ac030856f0312266c31c861b0022003c2018b9f095212347e7801b178e003472082d11be20082002c01517920164001860b0016005c018848d000a2b1c63a82ed15e6294200ac0cb17920164001860b0062008c5e3835b038a15b43be8014804b2f240118bc700060004005824300961ab435c8327003a19c4018860b00b20a94574402380162efc3c580068013002463782d080431d5c0048c6f000238ac4448ca9032210dc1664005800a144a003c005000d007e002805c803b0014019401b800a00b200cc005134d005e002803e8027001400940099ade00140008e2b0006002c6ac8bc31be206641498d7f13862624720828106c22f1c0068243038a050c3b98113022a00c4362400580120012008cbc91e163bd403d400f9e8a13fc05340099786000c5e4885a800f001c5df8011007e2c5c3f9824b0ce2002419c89a7012201542a180368013012401f8023000e1fcc3388b1704962efc0088bc11012003c04880eb178611ac00f8042800f00445e48007007e012458b87f30496006c00382b108362e9c58b824b009200445e480190a7e0024075802b178500261e68bc1004a000c04883390012005a00dc01d004a006c2a18002803719c44d3803f004a000c048801b17860ffc4118474803b00fc158841b174e019c24a87f300ae2f245e0880911da2c3c075856b048a2f0c591836117ae007413c883b039607141a8401d8fce0da45528204802f2bec5d68b00800f00445e48bc3000e2f0440483cd161e1cd400e82af0022001c5e08b0f11da20245e48bc3001602442a1846b0ac2005c022804d149621ec06a8d0703960c7c125804700520d9c688815f12a60694263808d060a019465183450b95005e011802703020b2c1b18361121d001e5e48bc3007a158400580250672208c0038809079a2c3c665871f146e25ec52584d9055e005a003c02517922f0c005803d0122150c23585610042203c4088cbf0cf2001c00e872b010a009c5d6803b02da2fe400c8bc9070a289c68580ed028a0efa013c525060a014c01740219792208c19c8025079a056c0db80410042014422585e903b10086010897d12f6292c00b402195f6301401083910305008619682fb010900460088bc2802f011c0488063121a016c37083910545) (ReplayFast.packedGroup 1 0x17862f2442d8001178e123c003800a80030004058800280032f0c0118bc7001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a40800400000004000400000000000001000a0200000a0000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a40800400000004000400000000000001000a0200000a0000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a40800400000004000400000000000001000a0200000a0000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 55, 77, 85, 87, 100, 158, 174, 206, 219, 226, 229, 231, 235, 250] 0x40008a40800400000004000400000000000001000a0200000a0000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j14.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
