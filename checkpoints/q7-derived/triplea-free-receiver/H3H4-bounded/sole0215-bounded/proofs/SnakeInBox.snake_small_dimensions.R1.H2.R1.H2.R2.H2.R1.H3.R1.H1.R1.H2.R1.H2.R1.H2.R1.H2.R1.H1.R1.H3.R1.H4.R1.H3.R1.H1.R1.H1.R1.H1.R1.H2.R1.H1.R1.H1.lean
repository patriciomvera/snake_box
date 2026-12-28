import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1822fc5d83f)) (.fork (leaf 0xd219431845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2644b817) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235469895)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1322240c809)) (.fork (leaf 0x15229c43827) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xe21bc34851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x13623c4688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x119802)) (.fork (leaf 0x16e2d459833) (leaf 0x158900)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x19a32462885)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x17627c4e89b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1f636c6989b)) (.fork (leaf 0x3043085109211421842083) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x19231c24847)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ee1e43b867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x42004)) (.fork (leaf 0x1141a1) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a626c4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xbb56f238)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 1 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 3 2 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1822fc58841)) (.fork (leaf 0xe21a433849) (leaf 0xce595242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1b22844c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1dc3783f) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3346588d)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744c891) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x20238450861)) (.fork (leaf 0x13a2344280d) (leaf 0x133836))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb5d642c6)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1ce32463847)) (.fork (leaf 0xe21bc3582f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3746685d)) (.fork (leaf 0x3185309611021c41006) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x16a2944a885)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234466851)) (.fork (leaf 0xfe1f43d86b) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16a2644a885) (leaf 0x115623444))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xc0d7a2f2)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 1 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xee1a433863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e25c49887) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1b235c69897)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x3a06c0a813)) (.fork (leaf 0x1d22a4538a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1b63346584b)) (.fork (leaf 0xe21a428831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be2844f88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1c2374688a1)) (.fork (leaf 0x15a2744688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb355f2bc)) (.fork (leaf 0x1762cc51893) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1181c5)) (.fork (leaf 0xfa1c43682d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13a26c4581b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23746a89d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ca38c32863)) (.fork (leaf 0x15a2944682d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1a233c668c9)) (.fork (leaf 0x10c177) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x43)) (.fork (leaf 0x1c62cc51883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xf61b435863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b22844c819) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1da3346284d)) (.fork (leaf 0x108175) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1822844c891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1da394718c5)) (.fork (leaf 0x15e23c4380f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb85692d0)) (leaf 0x17e2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1a232463889)) (.fork (leaf 0x1de1fc3886f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1422744a88d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15222442809) (leaf 0x1318b2))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1ae35469853)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x10a20c02803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13783e))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xc3d8023c)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 2 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1822fc5b83f)) (.fork (leaf 0xea19431825) (leaf 0x120890))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xf35df258))) (.fork (.fork (leaf 0x19214424809) (leaf 0x13e23c0f80f)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e21c436869) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1c237c68861)) (.fork (leaf 0x15626c4788b) (leaf 0x132834))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb155b2b4)) (.fork (leaf 0x16a2cc51893) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x19231442845)) (.fork (leaf 0xda1ac2682d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3105209411822042804) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xe21b42884d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1be33c6388f)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x5a034)) (.fork (leaf 0x1c62cc538a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a62cc4d893) (leaf 0x13583a))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xbc571238)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 3 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x202304588a1)) (.fork (leaf 0xf21a432849) (leaf 0x122894))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22844c895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b235464899)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xc21741081d)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3446688d)) (.fork (leaf 0x1ea1f43c875) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1822844e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1d639c71863)) (.fork (leaf 0x11318d) (leaf 0x10c611420))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11b886)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b2324638c5)) (.fork (leaf 0xe21bc3382f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1422744d81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15226444885) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1422744c895)) (.fork (leaf 0x1622bc568a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1e234464851)) (.fork (leaf 0xfa1ec3583b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x15229442825) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a885) (leaf 0x11762726c))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xc1d7c23c)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 5 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1101bf)) (.fork (leaf 0xee19c31847) (leaf 0x121892))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1131ef)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22c4548a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ba344668cb)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1822844f89d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023846c861)) (.fork (leaf 0x15a2744888d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb4561234)) (leaf 0x1161b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1942682d) (leaf 0x124898))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14e23c43883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe214424811) (leaf 0x15229444885)) (.fork (leaf 0x1622bc5588f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1a233464891)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x73)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13a2644a885) (leaf 0x114621440))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xbed7623a)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 4 2 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1ac3182b) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x10b133) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1e43b837) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023f4788e1)) (.fork (leaf 0x1c230450821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1d239c718c7)) (.fork (leaf 0x340580a012223044010) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10615d) (leaf 0xba56d2d8)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d234464849)) (.fork (leaf 0x10716f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1422744681d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1922a44c889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023fc708df)) (.fork (leaf 0x1822c454831) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ae34c49853)) (.fork (leaf 0x10617b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3a05406805)) (.fork (leaf 0x16e2a453887) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16e2644b893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xc4d82302)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 2 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [104, 116, 36] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea1b432863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1ae2644b887) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x12c828))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e29c51827) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc28831) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x13623c45883) (leaf 0x107607262))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xb0559232)) (.fork (leaf 0x1762d459893) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1aa32462885)) (.fork (leaf 0xe21b43582d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x13e2744d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3846e8db)) (.fork (leaf 0x113183) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc214427849) (leaf 0x19a32c2684b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1de3446788f)) (.fork (leaf 0x1ee1e43b837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x4e01c)) (.fork (leaf 0x1c62cc528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xbbd70238)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 3 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1822fc50841)) (.fork (leaf 0xf21c434865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23b458871)) (.fork (leaf 0x1b22644b819) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1b235c64899)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x17626c1d81b)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1e43a865) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c22844e899) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10be10266))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb6d662ca)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ce35c63847)) (.fork (leaf 0xfe1c437867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1422744d88d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15226444887) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1d232454889)) (.fork (leaf 0x17e2bc5388f) (leaf 0x181efc5f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1c234464891)) (.fork (leaf 0xfe1f43d83b) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xca12422805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x11e80c)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [13, 29, 77, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 1 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xde19c31847) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x16e27c4b817) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x420740c815)) (.fork (leaf 0x1d22c4548a7) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1d63346584b)) (.fork (leaf 0x1e21c434831) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1c237450861)) (.fork (leaf 0x19a2b44688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x11a884)) (leaf 0x10f1b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1da1c43684d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1762744d81b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23746689d)) (.fork (leaf 0x18e23c44887) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1d638c35863)) (.fork (leaf 0x1da2b44682d) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1c2344668c9)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x64048)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e23a4648a9)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x11d88a)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 1 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x400608be1782e050040)) (.fork (leaf 0xf61bc35863) (leaf 0xd259d244))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x820f41882d)) (.fork (leaf 0x1762ac5182b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1e43b867) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc788c1)) (.fork (leaf 0x1822844c821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea394718a5)) (.fork (leaf 0x1422444788d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0xb956b2d4)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1d2364648c5)) (.fork (leaf 0x1de1c43782f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023f47687d)) (.fork (leaf 0x1422744a81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe3846f85f)) (.fork (leaf 0x19226448889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a2334648c5)) (.fork (leaf 0x1822c454891) (leaf 0x188f0a612))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1aa34c49853)) (.fork (leaf 0x10117b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x9211404805)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13e2644b893) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xc458123c)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(prev h 2 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1fe3045f89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae2644b817) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1b235c698c7)) (.fork (leaf 0x1fa1f43683d) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x19e23c2780f)) (.fork (leaf 0x1622a4538a5) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e21c436851) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x14227c4d88f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1c237c50861)) (.fork (leaf 0x13a23445885) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb255d2b8)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x19a31442845)) (.fork (leaf 0xe21b43282d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1762744d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3105209411021441004) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1622b44682d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1de37c6788f)) (.fork (leaf 0x106a0b) (leaf 0x129822))) (.fork (.fork (leaf 0x18210418821) (leaf 0x5d03a)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xbcd722e2)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x20230458841)) (.fork (leaf 0x1d21e438869) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d45a875)) (.fork (leaf 0x13225444819) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1c228430821)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1ba3346284d)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1822844e821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1d638c51863)) (.fork (leaf 0x15e2444780f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb7d68236)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19231c62889)) (.fork (leaf 0xfe1c43784f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1ba2744d895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13222442809) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1822c4568a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xfe1ec3583b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1201c02803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11862926c))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xc2d7e23c)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1822fc588a1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc76871)) (.fork (leaf 0x13225c4a889) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x16e25c1b817)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1da334658c5)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1822844f899) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x20238468861)) (.fork (leaf 0x15a27446885) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xb4d622c2)) (leaf 0x1ea2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae32463847)) (.fork (leaf 0xfe1c43786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x18e25c47887) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x13a25446885)) (.fork (leaf 0x17e2c45788f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1e2384688cd)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x12a824))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7c078)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xbfd7823a)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 1 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1aa334648c5)) (.fork (leaf 0xf61ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x112a23)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1f636c698cb)) (.fork (leaf 0x12621441803) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1131ab) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc33857) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023f4708c1)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1a626c4a893) (leaf 0x10f617268))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11c888)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xe21bc36869) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1ba2744681d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x19226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023fc788ef)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c711620))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1ec3a83d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x9a11406805)) (.fork (leaf 0x16e2a453827) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xc6585308)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 6 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219431825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b46686d)) (.fork (leaf 0x16e2644b887) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x11e22c0780b)) (.fork (leaf 0x1ce2a453827) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x360680c918c31044048)) (.fork (leaf 0xe21bc34831) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x116a2b)) (.fork (leaf 0x19623c4688b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x119882)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x19a32462845)) (.fork (leaf 0xe21b43584d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x110a1f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe21a428849)) (.fork (leaf 0x1622b45582d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc2b837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x4c018)) (.fork (leaf 0x1c629c528a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a625c49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xbb56f2dc)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 3 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2023045f8a1)) (.fork (leaf 0xf21a433849) (leaf 0xced96242))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1422644b819) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646b899)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x19a32c4684d)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x19a2b446885) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xb65652c8)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x19231c43847)) (.fork (leaf 0x1de1c43786b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023f47d87d)) (.fork (leaf 0x1422744d895) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3744e85d)) (.fork (leaf 0x13222443885) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1b23244c889)) (.fork (leaf 0x17e2bc5588f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1e2384688c9)) (.fork (leaf 0xfe1f43d85b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x16a2a452885) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13225442815) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xc157b2f4)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 1 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xee1bc33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x16e25c49817) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1a624c29813)) (.fork (leaf 0x1622a453889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1d63346588b)) (.fork (leaf 0x1e21c434851) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc6f87f)) (.fork (leaf 0x17e27c4d88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1c237468861)) (.fork (leaf 0x19a2744688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11a804)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21b42682d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x12e23c44887) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ce38c33863)) (.fork (leaf 0x1da2b45282d) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21dc3a869) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xc3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1d2394648a9)) (.fork (leaf 0x13a25449885) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11d80a)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x400608be1782c050040)) (.fork (leaf 0xda1ac3182b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1762ac5188b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19a3144684d)) (.fork (leaf 0x10a175) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1c230450899) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1da394718a5)) (.fork (leaf 0x19e23c4380f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb8d6a2d2)) (leaf 0x17e2dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1d2344648c5)) (.fork (leaf 0x1de1c43784f) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023f47a87d)) (.fork (leaf 0x1ba2844e895) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c237c6b85f)) (.fork (leaf 0x15226448889) (leaf 0x104e02262))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023fc608bf)) (.fork (leaf 0x1e2304588ad) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1b635469853)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x3205404805)) (.fork (leaf 0x15229c51827) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x114195) (leaf 0x1378be))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 2 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3045f8af)) (.fork (leaf 0xca18c22825) (leaf 0xc958b240))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e2644b817) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x15e23c1780f)) (.fork (leaf 0x1131a7) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b428831) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x2023846f861)) (.fork (leaf 0x1962ac4788b) (leaf 0x108609264))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xb1d5c2b6)) (.fork (leaf 0x16a2cc49833) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1ca33462885)) (.fork (leaf 0xe21b43284d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13a26c4981b) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3105209411821441004) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1da2c45688d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c6388f)) (.fork (leaf 0x105177) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x5b036)) (.fork (leaf 0x1c629c51883) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a62cc49883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 112 [111, 128, 48] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 89 [90, 73, 25] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x1822c450841)) (.fork (leaf 0xf21c434849) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422644a819) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c236464899)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1da3446684d)) (.fork (leaf 0xf21d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1c23045089d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1ce38c51863)) (.fork (leaf 0x11718d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xb7567236)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d2324638c5)) (.fork (leaf 0x1de1c437867) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1c237c6d85f)) (.fork (leaf 0x19226444885) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1622b4548a5)) (.fork (leaf 0x1822c4578a9) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e238468851)) (.fork (leaf 0xfe1ec3585b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13422805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16a2b452885) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13a25442815) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xc257d23c)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 2 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 5 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x118a2f)) (.fork (leaf 0xee19c31827) (leaf 0xccd92242))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x114a27)) (.fork (leaf 0x1422644b895) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13225c0c817)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1da344668cb)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c22844f89d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1c236450861)) (.fork (leaf 0x19a2744888d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb45612c0)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1ae32463887)) (.fork (leaf 0xfa1b42682d) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1141fb)) (.fork (leaf 0x17626c4981b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0x14e25c47887) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe218428811) (leaf 0x19231444885)) (.fork (leaf 0x1622bc5388f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf3)) (.fork (leaf 0x16a29451885) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16a2744c895) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0xbf57723a)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 1 2 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xf61ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1101f7)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be36c6989b)) (.fork (leaf 0x11621441803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x820fc1e83b)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x2023f4788c1)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a625c4a893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10915d) (leaf 0x11c808)) (leaf 0x1ee2dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x108a0f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023f4788ed)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1b634c49853)) (.fork (leaf 0x10c17b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x5a09406805)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fa3c47686d)) (.fork (leaf 0x13225c49817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xc5d84306)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(pinD h 3 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 6 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xea19431845) (leaf 0x120810))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x13225c43817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1ea35469895)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1921a428849) (leaf 0x12223c0880f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b434851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1c237c688a1)) (.fork (leaf 0x15623c45883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1762d459833) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ca32462885)) (.fork (leaf 0xfa1b43582d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3ec758db)) (.fork (leaf 0x13a26c4988b) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23746d89d)) (.fork (leaf 0x115183) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc21742884d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1be33c6588f)) (.fork (leaf 0xee19c2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x54028)) (.fork (leaf 0x1c62ac538a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a626c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03404805) (leaf 0x2023045f841)) (.fork (leaf 0xe21a432849) (leaf 0x122814))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422644a889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x820f41081d)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1e43a855) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ca38c51863)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x11b806)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ce31c43847)) (.fork (leaf 0xe21bc3384f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1922a444887) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1c234464851)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16a2a452825) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2744a885) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1c218428821) (leaf 0x11e88c)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 66] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 99 [115, 67, 35] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xde19c31827) (leaf 0x121812))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x16e25c43817) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1322540c815)) (.fork (leaf 0x1622a452889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x19a32c4584b)) (.fork (leaf 0x1e21c428831) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x14227c4e899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1c236468861)) (.fork (leaf 0x13a24446885) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb3d60234)) (leaf 0x1141b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x19e32463847)) (.fork (leaf 0xfa1b43282d) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x10f1fb)) (.fork (leaf 0x1b62744d81b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3846e89d)) (.fork (leaf 0x12e23c43883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe218428849) (leaf 0xf21d434865)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x6604c)) (.fork (leaf 0x15229451885) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1e23a454869)) (.fork (leaf 0x16a25449885) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xbe57523a)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 1 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 4 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x400608be1782e058040)) (.fork (leaf 0xde1ac3184b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be36c698cb)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe21b41882d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1e43b857) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc708c1)) (.fork (leaf 0x1c230450891) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1622844888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x10215d) (leaf 0xb9d6c2d6)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d2364688c9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f46e87d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1922a448889) (leaf 0x105603404))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1e2304588a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1b635c69853)) (.fork (leaf 0x102a03) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x107145) (leaf 0x11221404805)) (.fork (leaf 0x15e2a453827) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x13225c49887) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 2 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xde1a433863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16e27c4b893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x3205c0a813)) (.fork (leaf 0x15229c52889) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b63346588b)) (.fork (leaf 0x1e21c436831) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4b88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1c23746c8a1)) (.fork (leaf 0x19a23445885) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1762dc59893) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xfa1c43684d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x3105208c11021441004) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1b634c2d853)) (.fork (leaf 0x1da2c45682d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x108177) (leaf 0x1298a2))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x60040)) (.fork (leaf 0x1c62ac51883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239c648a9)) (.fork (leaf 0x13a2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbd5732e4)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x20230450841)) (.fork (leaf 0xde1b435863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14226444819) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1111d9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1c628c31823)) (.fork (leaf 0x1762b45582b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1da3346288d)) (.fork (leaf 0x105175) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1c22844e821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19e23c4580f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1b2344648c7)) (.fork (leaf 0xfe1c43782f) (leaf 0xd9dac356))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1922a444885) (leaf 0x131832))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2023c4608b1)) (.fork (leaf 0x1622b454891) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1131d1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12b826))) (.fork (.fork (leaf 0xca15422805) (leaf 0x2a04c02803)) (.fork (leaf 0x16a29442825) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44a885) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 100 [99, 104, 108] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 82 [90, 66, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x2023045f8b1)) (.fork (leaf 0xf21c434867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23bc748d1)) (.fork (leaf 0x13225c4a819) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1dc3785f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x14226410819)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1c23045089f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c234450861)) (.fork (leaf 0x19a27446885) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xb55632c4)) (leaf 0x1ea2d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1ce32463887)) (.fork (leaf 0xe21bc3584f) (leaf 0xd7da834e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17626c4581b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fa3746689d)) (.fork (leaf 0x18e29c47887) (leaf 0x130830))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x19a31446885)) (.fork (leaf 0x1de2c45788f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466851)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x7f07e)) (.fork (leaf 0x15a2a452885) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13a2644a815) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0xc057923a)) (leaf 0x1f62fc5d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 1 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1ca334648c5)) (.fork (leaf 0xd618c2582b) (leaf 0x123896))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x13e2744d893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b634c6589b)) (.fork (leaf 0x3043085109211421841802) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xa213424845)) (.fork (leaf 0x1622b45588d) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21dc33837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023c4708c1)) (.fork (leaf 0x1121a1) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de39c718c7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xbad6e238)) (leaf 0x17e2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21bc36851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1922a444809) (leaf 0x106605408))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x16e2d459893) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1fa1f43d875) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xce12423807) (leaf 0x11e21c07807)) (.fork (leaf 0x1ce2a453887) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xc6d8630a)) (leaf 0x1fe3045f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 3 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 6 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ec106c6651589008e0ea8023804632ca0eacca503ab0754653402380460836105820d805a0836650820d99460836645820d991a0836106821998620866628821984220866641821598e208565918c7284233164634420d991a0836645820d984e083658c8c28805b082c016c02d186d082e105820d84263082105c20b041b083c608420b827e082e1068c00804703f4011413f81fa04fe1058bee81fb03f409fc21717b503f607e813f804e04fe0fe813f978a04fe5e3813f977604fe5de813f975a04fe5cc813f972604fe57b8b948047008c09fc20b027f083409fc02d027f084c09fc20f027f322409fcc59027f31a409fcc87027f31cc09fcc71027f2fbc09fcc01027f304409fcc21027f30dc09fcc51027f30c409fcc33027f309c09fcc29027f307c09fcc0f027f2ffc09fcbed027f2f9409fcbe7027f04fc108c66b158900b601682118426308a016c02d0423083c609402d841a00b60168c02841b082c106c21517e5082e105820d842e2f72105c0fd041708445e540fd804e03f61068bae804f2e9c013c1c31751008e011802798da3162011c023004f0854013c02d004f084c013c20f004f085c013c20d004f314c013cc55004f30f4013cc3f004f082c013cbdd004f2fcc013cc03004f304c013cc23004f30d4013cc37004f309c013cc21004f3044013cc01004f2fbc013cbdb004f009c07ecbaf01fb2f1407ecbbb01fb03f45614027974e009e0138ba884170844105c20d04172f24105cbcb04172ef4105cbaf0417038c5d440238416008e1098023841e008e0168023842a008e10b80238422008e106802383fa008e61c80239876008e61380239846008e60980239806008e5f8802397e6008e5f2802397ba008e5e480239796008e5dd80239762008e011821997262e6210ac217042b08545ef421797a6085e0e48bd48417084c105c20b1849084e60b821380063062105c20f0417082c60a420f980e083e0e98c08841700b4105c20b180900b610c802d842a00b65fa802d97ee00b65f2802d97be00b65e9802d805a2f52105c20b041f08645fc420b841e082e1058be2841f084c107c20f17a1084e10b821384262ee210bc227042f085c5d242279f22089e7c78b908433082c10cc21517c1082e107820b84162f3a107c213041f083c5db4213842e084e1098ba2842f3e3c10bcf8d171d0856105821584222f32105c20f0417082c5da420f8426083e1078ba084273e34109cf8b171908461058211841a2eca105c20f0417082c5cf420f9f16083e7c48b8a841b082c106c1fd1739082e7c4820b9f0e2e220fecf8703fb3e145c341fb9e9a07ee56c8f488017002c71341f9801638920f7c00b1c4507b60058e2083d7002c70f41e79c3a002e5688e1a80130024005cb550015079600481e596a6002a003c009000f2d440054005800a001e5a7800683c700140f1cb4d000d077e00281df9696001a0edc00903b72cbc0054003800a000e589800680030004001cb0d0005076600081d99616000a0eac00103ab2c2400141d38002074e5838002839300040e4cb030005070e00081c395fe000a0e0cadb03832b4c57541bd95b206f65688ae8836f2b4c0dbcadb15cd06d656881b595b22b920d7c9e70015069e4f1800a834b278400541a393b6002a0d0c9c70015067e4e2800a833b2704005419b937a002a0ccc9bb0015065e4d9800a832b002c0cac9ad0011064e0058193935600220c7c00b031f269c00441878016061e4d2800882ff25040034177927e001a0b8c93d000d05b649d800682d724e40034169926e001a0b3c935000d0596498800682c724740034161922e001a0afc915000d054e4898006829f2444003414d921e001a0a5c90d000d05264858006828f241c003414591fa001a0a1c007028723ec0024141800e050647c8004827b001c09ec8f7000904c6003813191ea0012097c007025f23cc002412d800e04b647880048257233400141258da2002a091c6cf0015047e365800a82371b2400541178d8e002a08ac6c50015044e361800a820f172c00341058b92001a081c5c5000d03fe2e0800681f316fc00340f78b7a001a07ac5bb000d03ce2c0800281e3155400140e38aa6000a070c43d0011035e21c800881ab10dc00440bf886a002205ec433001102ee20d80088173105c00440b78826002205ac411001102ce20780088163102400440af88060022056c3ff001102ae00480ab87f6002a054c00901530fe400540a7871a0012052c38b0009028e1c3800481430e14002409f8702001204ec37d0009026e1bd800481330de4002409786de001204ac36d0009024e002809386d2001a048c00501230d9c0034081800a02061b2800680f3001403cc363000d01ce002807386c2001a038c00500e30d7c003406f867e0002036c33b000101ae19c800080d308640004067842e0002032c2150001018e108800080b7066c0044059832e0022029c1950011013e0b480008093059c000404782be0002022c0b70009010e0578004808302ac000403f8152000201ec0a7000100ee000803b813e000a01cc001007302740014037800200de04d8002806b000401ac093000500c600080318122000a017c06f000100b60338000804f011c0004021808a000200dc043000100660208000802b00ec000401380720002006c0370001) (q (ReplayFast.packedGroup 6 0x22c1fdc08d07e90c1e5558ade844b0894183c307159d08a611483fb88a2080a1fccad707f32d7c46043f795be0fde55283f796e22aaa1fac8bb15ad0fc65528ade87a30abc1e8433395ae0cce197833395fa0cca1f6cafb04050d8e371836287bf02141efc1a903fd060e41b81839076060e0c182d887bb0f6456143db95860f6e0c583d987760f66075810a87af04741ebc12703690eee56183bb874e0eee1be83bb961e0eea1eac22f0f590f4e44483d391262b8a1e8c809159505460468150879f04cc1e7c13703690f2e116825287931ffc41a43ad875a0f2651a8aca84a32b2c128c22f04a10cae1958ad6878b08e456441bb837606f21e0c68915890d4e0458353810a0d4e044835386a62b5a1dec0c50777033c0da43b9948a2b7a1dbc4a709a90ed651f83b593d62a221d9c6ab07dd0cb61968ad6875b131456e415b82b62b121d3cac3074f042c1d3caf3021d093e1278aca871f201c1c7cacb071f08bc127438d93ae0e2e26b8adc87131ddc563438785be0caa1c2cad7070b0cb41c2cb4706610e0e4938383924206da1c0c15115890dfe22981fe8187032c061c0c30369061e0c98187830e0dfe1b78ade86fb0424561437b95be0dee521837b8ffe0dee5598aa886170c2c56a4379958a0de6342837996ce1a221bbca0906ef281c0e0437389521e8a1b8c0cd04790dbe507836f94260702169c6f105a50db659a82d086d72b041b5c59f06d721042a44369869a12621b3c6e7158d0d96111836588a212621b1c5e70f450b7656582dd85ba1f321b0c5e706c31b8c3d6435f851a0d7e111835f88a207fa1aac95f06190d4e562835392aa0d4e355867e867f0cfc767433d867a3c6a1a3c33f1da10d1619f8ed286870cf478e433f9d960cfe0f18ecc867b3c5c19ec1e51e310cee190833b836e0cee3bf87ac86330c64770433986323b8a19bc3191dc9051e56281478cfe051e3418147828e0cde07b81b6864f088c16b4325800e1032191c7ff106d0c862ea83218bda06da129c25315950c7e0ef831f894e0dd218ec807106d06ce37e81b383662b2a18ccedd0633001476f43138dae1c8a188ca2d15910c3e4a9830d94022a02184c94b0613256c0db43078ef22b1a182caa715bd0c0e56483018ef61eaa17ec0851581010e02182fd85e60bf604b83e885f72b7c17dcaa305f705ac55440b9817206f217cc59f116d0bde1d382f787462a0217ac05705eb15c456042f387d60bce1f482f381360bce04f81b485e30d5c178c49905e30fa4178c50b05e32a04177ca0305df115456b40bd817a0bbe06b849e85d70fbc175cb4707d503d607a81b685cb2b2c172c7cd05cb1f1c172c77f05cb05840db42e392ce06da16ec2bb05a71bec0e042cb85260b2e157824a858b0b44162cb3b059d0b0e46a8ad6835b06b40ff40878d56021e5618087958a021e04382c381920542160c207057f071415fc1cd03790af60468ad685772b2c15dc6f105771df43e6424d959e09361268830830b06040c2c185057320c456742b79f063e4a000c0011d510ad60008ea68567000475242b180023a8a105c20b1ab90ab61058d5a8553082c6ac42a78416355a152c20b1aa90a861058d528047008c67640fb81f6336214fc0fb19ad0a7607d8cd4853303ec669428f81f633420eac1d519610a260ea8cae84eb0754656427183aa32aa137c1d5195100b60168c9e84db00b464e413b82763202135c13b18fd04e609c8c4884d304e462340d181a230b2133c0d11855084e1098c1c84cb084c60d420f841e3032130c20f181503f607e8bfc811f023c5f5425f811e2fa210bc21717b1097610b8bd6804f009c5d6425b804e2eaa0fec1fd173509660fe8b9884af3e145c2425595b21322126c17d1585092e41b8ace84931dec124c787048709445654241885608da11ecac904731b743d1423786ae08de22882378446126211ac6f3046b1c0c0e0423395aa08ce16f823386960c2a118c2df0615089e5218a848433004c570421188c6084623581bc80033a7c000c0011d41082e6a7820b83b23542016c13b005b3214016c02d042104fe076813f81de04fe565813f836a04fe30c813f83be06da09dc139027704fc09d402d827e00b60168c508273034409cc139185d04fe09c813f841630ca068cc2701a330a4066c0cd01a32b14068c5eb01a32b0c068c0d1158103360668ac28277313409dcc6518b104e609c813b8426307a09cc1390277083c607413981fa04e609f8bfe81fb023c07ec0fd17d9023e5f2808f97ce022e047808b958a022e2d0808b81162b02011c0fb0047008c66d40fb999a03ee0ed8cce8047008c07dc02d01f7082c07dccc901f732d407dcc5901f704e407dcc6901f7313c07dcc5101f730f407dcc3101f7309c07dc0fb158504e60ea8139804604e607e8139827e04e61078139841604e61098139999204e662c8139999604e66588139841a04e664e8139990604e609d813997da04e65ff8139827208666078219983e30ca106ccb7041b32d4106cc8b041b2cac646413981fa04e609f8139841e04e61098139996e04e665a8139990604e6642813998e204e6639813998ca04e66268139827604e65f6813997fe04e66078139983e04e66178139984e04e66148139827208363318ac4827731cc09dcc71027732dc09dccb502772f9409dcbe70277) (ReplayFast.packedGroup 6 0x11241a242ad855a0d1a154c2a9067d112675f84b4855b3af425b42a99d7611220f3ce0503cd0a9e25e84a2854b130425c42a1898a12ea14dc4e109ad0a3e271829a84df134c137cdcd09b1099e6d284e48417082c2544265855a1332130c2a909a1097e15384ec84bb0a94277425b88aa096e69c82a0842732e414740fd991e09ba068c0fd01a1083e107826681fb03f4109420f84b6099207ec0fd041d096e130825b97f6096e12f825b977e097212bc25b04af095c5cb45518afe153e066837c8307060c16b433b86762b2220cc5a508310d7e36e835e891b27e4246454d87922b3a1b1c36315910e3e1e8838e86c30d8456440878d72021a26ac4d515b90a8e52282a28a9720dc5674391800a0e42060c0030181152641a8ace8a8f20e4567454590662b3a198c33115ad150e26a8adc8a832a8c56f453f8d0a2b12019c033158114ee3e38aca8a731f3c56545378f9a2b2a29ac7c9159514ce3d58ac88a631ea4564452f8d022b1212ac43504a914b600289428a5722e456b413f81ba04fa294c1e51391149e0f1891e8a4b21fc56a41c383861582291c8bd15ad001e00389b6821f043c56142d185a22b3a16bc2d7159d14863908ac689bb137456e44db89b62b72167c2cf159d0b5616a8ace8a3f1c74563451d8e462b1a28dc71b158d146638f8ac68a2f1a0c56245158cfe2b12289c5511581143e2a78ac082ab0554562410b82162b0a088c111158504360868ac28a1b1e8c564415782ae2b120acc15915890cbe1978ad686eb077c1ba41d383a616e2285c87d15a9140e4408ad4878321ec56a41a5834a0f02280cac50a03255c27ec6ab0d0902be10180af83fe02be0e680af838a02be05781bc89f72b3c27dc6ab106913e61a7849889ef22dc56b410980aa042227ac9d309eb273c0e0446b81b611ae07581b488c7077c484423195aa08c61a6823180aa08c21e0c19d08c5086e563821b85a61c820b3c67f02cf0f040b3c14502cf059c23541d983b2086a279c3a309e30d3c1f44027804e2f0222ac4551ac513be22a8d6489db11546b344eb9b7636fa273cdbb1b8113966dd8dbc89c7378c6f344e19bc637a226ccde31bc90a6e14d8df689af0a6c6fc44d3853637d2224c4491d890eae1d58eea88831104789443f887e3c8a21ec43d1e55134622a8d68899b11546b544cb9b76370a264cdbb1b89131e6dd8dc6898b378c6f544c19bc637b225ecde31bdd12ee14d8dfa89730a6c6fe44b788923b1a25ac4491d9112ce1d58eec89630eac77744af88823c52256c43f1e4912ae21e8f2c895311546b644a3853637fa21dc43b1ed900b60168cea887310e47aa4437886e3d72011c0231a050af64fe82bc891f2b24247c46f091f1e8c247c5ef036d0276561809d813a043a189c05506270174189c313158112364fd848d93ee123615e81fe890b1b8c242c6dd090b2b04242c085035905363718ac082932b7c0a4c149029b0534553448389b22b721afc6e706bf1b8c1afc2fd06bd11fe561847f8ade11fe2bf847f958211fe064837c82272b1c089c71d0227044c38d447d89aa2b72238c7770e3511be564846f8f5611be07c87a282e7257c0b9446d833a11b608f81c088d704140db44658cfe1196341846582da0c820b9c9f71519013e561804f82e6013e087804f809e0b62231c117038111764fb8ad688b3062c1f442018dc6080636e82018dce08065608201810a080222bc2d30e450eb651487a286372b2418dc3770637085c18bc77d0f5908e611c8ac885470eb4555426d8ef61eb212cc64904b3194c0db42178dca085e36a837683fb153456041d58546075640a8aca8203254c080cab1150903ee18b80fb86362b82047cc5918c1008e011802d81f600b6561802d83aa00b609c802d81a200b6109802d841e00b607e802d811e00b610b802d804e00b65e0802d977600b60168101998a040665a810184d204060808c3c83ab07540fec13b03fb316463041d5805a075666381d58512075666281d5841a3262013c02703ab07f40eac25703ab2e0c0eacb8103ab09640eacb9303ab2bc45ca402d83aa00b6016826d84d609b6639826d98e209b613684579916115e5918c8c88ab357c22ac2251ac10a6e22a829b959e0a6e6f9829b853637c222acdf308ab0f446f844499d8211260ef8ec2875711241d5cac507573ba41d5c3ab1dcd1126774844992c63b9a220cf0f0883001c788443f9e4210fe2068f1e887b3c9c21ec0091e5110ee7b4843b87723d9a21ccf4f08730c447a844379eae10de7ac8435875a2b7a219c3a908670eac54244318ade10c6371871a885f38a4217c8431c5510b6721842d9c8a10b6431842d90ae2b8a214c0df0853039457044238dba1c6a210c7cb159510762b78ac08837121c20dc491040510665628419811610662d18419870210660648ac0863f0e7c18fc0cf063d08be3c0822f845e2b2a20bc7ad159106460c884178d5a2b3a20ac95f1509104e26084008823115c0de40b3893a02ce0598498881f33bc207c6fd19e10fb61f6820687fb02341fe440d885a2b72205cad7081722ec205cb75117110261cb8409874206d2203c5491581101656f8405875a1002201c217011d10065548ade87ff38a41ffc84d1c550ff656b83fd81160ff604283fd917a0ff64208ac087f30fe41fa42098402082659b820887f7))) (q (q (ReplayFast.packedGroup 6 0x2b5c16dc32f05b70cac16dc2db01f516e65218a868b6f06840e040fb81ca03ee06f80fb81f611aa2dac5e7158116ce4a98ad68b6303242d8c14d0a1916be56785af84460b3a233c4670b5f117c0de45ad8cae16b632581b68b57071413d45a993d616a64fa82d28b3318fc2cc45a78a76169e08185368b4713bc21d45a19c5216861708e2a8b3b347c2cec1cf1a3916663238ae28b2f2b242cbc77d0b2f1b542994595855e09422c8cac50b230f5c0ab436786ce2b22161c2c315a90e3e1c78ade859b0b3415c458f9ade163e1178d7085c73acc171ce8105c71364171ceb105c70b8c2c7c3190b1f139c2c7cf030b1f13b42c7cef10b1f2604779458b9e72162e1088f368b1339dc2c4ce750b1316142c4c88b15c50b8e75a82e39d620b8e18c82e389ce0b8e78182e389da0b8e15682e39de20b8e77982e39d5e0b8e4bf82e389ae0b8e57182e38b0a39ea0ddc96f05c506ce0d981ba88ef2b7c23bc1bd08ef11dc2c3c1db06dd0e1e56b838781120e1a094cc73025304a463845859cee161644b8e748177093c05dc0bb04a50e1e1c38ad686ef0ddc20241fd958207f60fe858596be144a2c1c2d30a3d059604581648ad315a41254581883e160621281bc8afb3bc42bec5711de515ee79c857b86de3cda2bcc08b0af302342bcc0850af3101c2bcc84115ad15d6183857192fa15c22b9c8d715ad012602483ee8ae325e40db43cd814a06d21e3c3c7079b0f34570456d9cee15b64488e748ad7395c2b5ce530ad7157c2b5ce6d0ad739a42b5ce830ad739fc2b5c4e10ac713642b1ceb30ac73ac42b1c5630ad713b42b5cf0309cd15a64038ade82cb1d440ff414586ae0fa2069c4f701a7148c069c14501a705940db40c7818e034e06981b48acb130c24144af95ae12be4a984af91be13da255c59b15c512a67308e7c8947398473c428f9c5e392207ec0fd1c9d09be7178e4e83db09bc0f641e7851e079a23dc26f03cd10f66c684ae84cf3634133425d84ba35d212dc25b1ae910e66858d22886f342c694440399c633d2109cce319f5083e1078212853312ac07ec0fd03d707ac147c28f04e312a4138c4a304e311ec12ec25d04e310f4138c43901a310dc068c40301a30a64068c13904e1009e01380d084d3009c134408f804e023a269c0270ad112ae01384d281fb009c07e41eb804e07aa147c027051d12a601384aa8947009c254447b804e128a12ec02704b910f6013843c8873009c21c4437804e10da201c02708050a66013829884e3009c1384343804e0d0a09cc027027111e6013856480c311ec030413b88f611e2047c08f027515a60478c7a8acb023c2b4426984d215921a1c34318ed03460688c768ad30d0c63e456581a231f209cc0d1027110ee21d8f7283f73cfc0fd44ef9e7a07ea19cc3391e69139e2738f3486330c6427744e589ca13ba2b1c3191df515862728efa80033a2400044e39d12138a2afce8709c5157672d8e708ab7396473845599cb639ca005c00b1c8113460058e3e8977134471f42a789760a9a263c4bb098d12e625c84c68aaf36146ce44559b0a367a105cd3304150d1e69a820a851334d422a40238046346a135c26b051104ee09d834686870d0c62e40d181a231722aacf771ef5095e5c982568aa72e5412b433d97260cf2275cb9506790cde19b8f32855b0ab427544ef855a3bf2276c2ad1ded0aa61548ef489d70aa477c40d181a2310a047c0d1011d0d0e068834288773d8c21d41fb9e8a07ea19ccf090671139e783833886333ae418c44e59d6e0c62000ce9d0001138e74d8000856b3a6415a44e19d2e0ad2159ce950565136674982b285633a4415844d79d1e0ac2269c4d31c9503f607e8e3089a703f4716400b9c32002a268ce17001507e670a81f8899b384c0fc41ef9c2207ba265ce0f03dd07b670681ec8993382c0f641eb899207aa0f3ce0703d503f607e81e6899303f470442a79bc20a9a263cddf054d0a966ee82a4898b376c15242a19bb20a82260cdd705410a6e6ea829a897b374c14d428f897a0a3a137cdcf051d03f607e826e897b03f46e844bb9b72131a25ccdb7098d12de6da84c8896b36cc26444b39b62132a258cdaf099512be6d684e6895b36ac27344ab895613aa133cda709d503f607e8266895736a407ec0fd1b1512a66c780fd81fa35ca251c0fd1aed082e6a5820a88ab353410542659a920992224cd4704c909866a282608883350c130425f9a82097a21fcd3f04bd097621f825c84b734ec12e40fd81fa096a21fcd3d01fb03f4690443d9a4a03f607e8d088873343407ec0fd19e510de67b80fd81fa3382201c0fd19c90a7e661829e8757330414f429d997e0a7214cc3ab0531084e65d829881fb03f410943ab81fa32f2144cc9b05110d1e64c828884eb325c13a4345992a09d2138c34504e1083e648827081fb083c07e43459926083e1078c748273083c63c408f8272023a134c269011d083e62d820f841e31021a1c20f1889009e0138402856f3dfc15b433f9f020ada12bcb8104ad0cf65c1825683f710dc0fdc1fb08710ce619c84aa866f0cdc21e4339867212b219bc337087d0ce619c8342866f0cdc19e43399e1a12ba19bcf0b08810c6618c84b0855b0ab425942a985520eaa18cc33f066d0ab6156833885530aa418c433f867e3b6a156c2ad1db10aa61548ed6867f) (ReplayFast.packedGroup 6 0xca30dc61b06f91a0e28f868396d61462340c8611c8519fe565867f84e619fe05183dc8cfb06d4307c39d07d1168630785a18b422b0233dcf0309cd19e66be8679899619e66ca86798962130233bc5090cef0c44543466f8502199a29ac7830a65136e56584db8a72136e5b88534889f107c227c4bf09b50cde46a844e83f73c0c0fdc1fb066f3c0419b43d38dea0f4e37c83d387a60b4a003c9d3000f28a4003466d9c8a19b642e8e428cd72b2c335c77b0a7119a65428669950219a62ee86699452191a333c29305b119965008ad68af302142bccac10af31b8c2bc46598cb2056a330ca6f0cc30b6c32fc11b0a65197655a8ade8cb70b4c28c465987420f5a227c44f15ad195e4c983e8888f1ffc56f4411888e1042225c44b0caf109424c463786fe18de101863780a6178a05cc2ef0931016e02d80b88bf7113c27c457f958615fe02a83dc8ad723a42b5c8e307d1158e3b68ac68a7b3b5429ec5fb0c6d017602e853c88f317ec23cced50ac50b8e2fd82e39daa15aa156c5fb055b3b5417142999daa0ab2138c57f04e3017414c41eb8afe07ae02e81ea841715fc105c05d04e103462bf80d180ba0342011c02304150d1e01183468513008c144402780ba009a134c05d04d10d0e02e83428273017409c43ab80ba11e2109c57f0425023e04783aa89a7017426944e59daa139207ec57f01fb017407e43199daa0c6219cc5fb0671100e2bf840289cf17ec27343378bf60cda2b0ced50ac113b676a84ec85533b5415441e780ba079e2bf81e684bb017412ec57f04b919562bf8ce68c9b15fc674402d805a3402324c4950c9312240d6464785a6191e1498aca8c8b2b24322c77b06c1178e2f1849885eb0bd456342cb95be0b2e40382cb95960b2a320c42b08f9189e56a86279082189a31fcac50c7f096429f463d95ae18f61a7832a81af075406bc777107502e606b80b88a57069c29544a38116128e2d281fe88c739dc231c8951ce90a7e41e846284d7171c251421580a606f2106c08f041b0a7c106c3ab041b08341a24023805a008e6828022811f0174047c08f042b323410acc8b042b085413545c79d16171e2e38e8c8bf73cc42fdc2ef1e5d00b6016857f99ba15fe1b38cde80bb2ef402ec05d0aff2b542bfcac70aff15fc5dd405d977a0176561805d80ba2eea135c4d304d516862d085fb8bf62b52246cac7091b123431ec5a90c7b0d9c28c463b842e2b7a31cc39915ad18de1568637867218de78186379e0a18de77f86378b860aa2173ce2905cf0b9c715463581aa06f2319c2d30c6706cc121447998b211e207dcac301f703ec0874631874a13c2317c42b0c5b0d5c24c462b893a18ae5a1849e8c4310ac3104629813a0e2a2fac9ff0beb27c42fac2930be9189e2b783c085c30b8456a439b8736189e1d8846a8c4b17cc56a45f78dfe2b8a221cacf08872b0c221c18b0bed070e2b381c38dfe070e42f81c285cb126c172c49d05cb107c221416b82d60b9654a82e595360b922f9cac70be717cc29040f78a2a03de07b85168bc702cc2f1c49d0bc710942f146238ef60b72193c327159d16ae11685aa8c430d34310c45309310da621583688437086c563461f9e72187e2c38f3681b303640da421b8dba086a30ecead0c3b0d74755461b8086042a118cad5046310ac11845878b0e084230bca29043517461ce85d08c2b073413d46139c8a184e5a08e428c1f38a4307c2ed1c55183614982d48c173994305ceb10c173a0426c453d89a614f6639853d98e214f632b853c8c1331cc304c65518e1181e6bc8d908c0b33c4302c1b319dd115e56384578dc6115a301c5cf0c07255c1f440ed987a03b60768c3e8a7b316429ec2690a7b14f461e460180a21806073810a8b8f39dc2e3cb451ce9169e29d85a78b4e171a2ffc6e30a3114f662c853d958614f6134853d89a614f661f853d98e214f609b813e80f7072c03dc07b04050cf619e853d8a7a095a2feca07080917ee71485fb909238aa0cdc3f10337066c182445788ae2b1a127c4c3049d17e64e685f993a2070211accf1046b08d467745e5811617962e785e48bef2b3c2fbc223059d17d61698aca84372b1c10dc21b0beb0b4c2f9cb650a3917c625e85f19d6217c626485f189b217c671985f19d0217ae7268e64827f184c09f45e58cfa0e022f1c0d70379178656385e18a3a178628d85e193a20b4a2efc0770bbf04840ad41518b9e05464a9815192ae05460a88ad6875f2b0c1d7c2f506f90e661cc83af875e06d22eeca3f15bd176e37285db8daa07022e6c8d70b990536563814d85ea053602a814d829a146a2ecc46b021d174e61e85d38c2630fa04ac09507ad172632b85c88ba30e4c0da45bd95ae16f646a85bc8b9f258c2e7c9610b9f2b142e6c3a515ad06ce11a81b3801206ca2b1c26f0ac739ac2b1ce850ac713842b1c28f0ac7399c2b1ce810ac5172e3758ac08b930f3c2e4c64b0b93078c0db45c78c3206da2e2c84508c5020e03d808381062b822e1cef10b8725d47794443888606f22e0c1bb06090cb61a78ad685b727c416dc9ff038107560ea8ade81f72b5c07dc0fb05b70b6c196cb3f0659053e520814f947e053e169814f8a6e053e29d814f8206053e0a781b68b7f3bc42dfcef30b7f0efc2dfc3c3036916f642084f68b77257c56b45af959e16be0c585ae85b7)) (q (ReplayFast.packedGroup 6 0x142e28586bd95c21af62b386bd83922b8a0b0c77b02c328cc0b0c2d302c30c140b0c1610fa10dc633683718b1e0dc665a8371811e0dc63268371805a0dc668b83719a5e0dc622483719b020dc66cc837195ae0dc61b5837194520dc631783719cba0dc65618371885e0dc662c83718afa0dc67b7837180460dc62ab83719d160dc66e58371850a0dc6263837199160dc625d83718ab60dc633b8371881e0dc602e837199fa0dc61a283719a260dc614e83719a560dc632a837188820dc667c83719afa0dc668783719b2a0dc66938371896e0dc621f8371898a0dc66bc8371899a0dc66c883719c760dc625983719caa0dc626083719cda0dc6265837189c60dc671b83719ca20dc61b886799c6619e62648679897a19e625686799b4219e635c8679848e0e9a33bc42f0cef163c33bc08f0cef193433bc02d0cef345c33bcd2f0cef112433bcd810cef366433bc0230cef155c33bc4c70cef12ec33bcacb0cef368c33bc0ed0cef181433bc4b50cef09a433bccfd0cef131433bc3450cef344c33bc4cd0cef0a7433bcd2b0cef38ec33bc6550cef110433bc6790d790f8e56483e39b120f8e0fa83e39a6e0f8e0f083e39a3a0f8e0f483e383e60f8e1b383e395ae0f8e65b83e387c619de77f867795be19de13f8677959e19de70086778cee1b066e586c1850e1b0614286c199161b064af86c195661b0635a86c1867e1b0656086c18aaa1b060d586c183521b0656386c19a0a1b0635b86c18a921b0640386c18b161b0656586c19b461b062c786c1811e1b0632686c1805a1b0668b86c19a5e1b0622486c19b021b066cc86c1896a1b0626286c180461b062ab86c189721b0626686c180161b0656186c198b21b0607686c184d21b061a286c1853a1b0632a86c199fe1b0668986c19a561b0622086c19afa1b066ca86c189621b0626086c189961b0671e86c18d7a1b0656a86c18c5e2b7235ecf410d7b3dbc35ec57d0d7b163c35ece8b0d7b2b5c35ec42f0d7b001c35ec61d0d7b38dc35ec6050d7b395c35eccf90d7b156435ecd0f0d7b349c35ec43f0d7b35e435ecd910d7b12b435ec4bd0d7b132435ece330d7b394c35ece6f0d7b138c35ec3710d7b06dc35ecadd0d7b3d7c35ec62f0d7b10ec35ece5d0d7b1af427743718c3a0dc633683719c9a0dc673583719d0a0dc627083719e820dc656e83719ebe0dc6317837188760dc672e837186e213ba35fc4350a8119de13f86778cee2b7a35ec56d05c517c626985f1868a17c614e85f18caa17c656585f19b4617c607685f1896217c601385f1898217c610785f1899617c610985f18d0e17c671b85f19a4e17c672885f1887e17c673485f19af217c674285f19b2217c627085f1895a17c62f8867a8d7727dc35dcaaf1509052e281814b82960f02311c62315951ae618884828cef2b3c33bcab30a990dae560836b8bce0dae2b7836a87c70f8c33bcabd0cef2b3c13f43e3958e0f8e1f186778d6e09fa1f1c6b907c72b5c1f1c6bb07c706dc1f1c95507c700141f1cadf07c729041f1c67707c72b7c1f1cac307c725541f1cac907c707a41f1c1f307c709fc1f1c28507c72b3c1f1c4fb07c71ad41f1c80707c72b041f1cacb07c706ac1f1c1a907c7120c1f1c43507c70c1c1f1c21107c712741f1c3e707c70f8c35ec3dd0d7b0e9c35ec0290d7b2bcc35ec37508d51aee56b86bb92aa1aee0f486bb83e61aee09e86bb8d761af656a86bd8c5e2b7235dc8d50d770e0c4d146b983762b7a35bc6b7159d001e4fe8007907e001a35bc77705711ad62f386b38b3e14521bccac906f317541bcc41706f304141bcc28506f11ac665b86b18d5a32d2217c5a1085f10bc56b45b3817216ca357c083040916ce24c85b3862216ce28285b388a616ce2d98a808d4f2b3c353c7f90a911a961548f048d470ee454346a18f060702187c30f15ad1a7e044820481eb058c07ac0f50a71172e56485cb819a172e06485cb8b9614320acc15915891a7672e869d8c260a3a34dc5250d372dd4285469794020e464a48a84817f02fc1c8c0d507211a5615a86958cf61a56758869589b21a5615986958b8e39ea349c2d30a7505660ac869396420e02348cb330ead1a361e1868c8d1f046c0e0468d877e1a362b8868d800606d2345c2db0d170704345ca3f15110be656b82f990820be22e6c5cd0ad5011602281b48d130d5c1f446418c822b72343cd051a1d058e29b816382c614e229ecac50a7b1aac29e43b1958a0ec61c083b182b60ec61d883d68d0b2b0c342c2f502150d361a686858856128229ec9570a290c667578319863214f2330cc730cc331c41e7413798e604de09b8c708c170a7432a43718c1619ea115c9f904572804115ca0504572b1c115ca6f04572b5c115c37104572b24115c23904571b74115c0cd04571984115c40d04570d3c115c499045708ac342c51d0d0b2b0c342c18b0d0b0bd41be466183321982341c4f50d07046c2f9437186e21a0e5588ade85db0bb4560467b9d6619ee18c867b89da19ea340c6811c890dc65618371958e0dc6537837183160dc634283718d060dc617a837186e20df2342cac30d0b2804342cad70d0b062c342c6310d0b2b14342c34f0d0b1164342c39d0d0b0e4c342c9f10d0b27fc342cac70d0b29bc342c2d30d0b2b2c342c3630d0b11ac342c3a71581003e026800f801e) (ReplayFast.packedGroup 6 0x40e0828103820e040e08181619b9605866398161987e058613f8161850e05861428161897205862698161959e058670081619ede05866458161841a05861a281618d6205864af8161945205863268161853a058662c81618a5e058601681618caa058601381618b3e058667f8161841e0586560816189d6058668c81618426058634381618356058606881619a5e058668a81619a5a05866938161958e058668281618872058622481618882058621f81618c0a058612d81619b0205866be81619af205860f581619b3205866ca81619b22058625a81618962058621e8161898a05862608161897a058626681618996058626481618016058671e81619c72058671a81619cae0586729816181fa05862ac81619cde0586735816189c60586742816189c205860b0819195be064674581918b1e06462698191841a06463268191805a06461a28191853a064632a819199fe064668c81919a5e064622481919b0206466cc8191896a06462628191899a06460138191841e064610981919a2a064634381919a5a064622081919afa06466ca81918962064626081918996064671e819181a2064621c819184b606466938191887e06466bc81919b22064621e8191897a064626481919c72064672b819183d6064671a81919ca60646737819181fa064673581919d0a06462708191804606462ab81918972064600581918ab20646271819195ba06467af8191945206467b7819195ae064655981918af6064635d8191867e064654281919e8206463178191915e064645081919152064672e81919c56064673b81919d5a0646732819184e2064673f81919d6606462aa81918952064626c81918876064626b81919d62064618c84ee82c329740b0c33f02c30ee40b0cac702c32b2c0b0cacf02c32b0c0b0cadd02c31aac0b0c6ad02c30e9c0b0cf5f02c33bfc0b0c31102c328a40b0c6a902c31ae40b0c54302c32b7c0b0c55502c308fc0b0c40d02c315ec0b0ca3f02c310ec0b0c27302c307040b0c161032320740c8c51b03230bd40c8c3dd032319fc0c8c0a707dd058656781619d16058656b81618496058609581618ed605867a081618c5e0586277816195aa058672e81618c3a0586732816183860ab20a9ce6502a7399c0a9c69d1cbd015e02b828682930e540a4c39f08d504ae567812b8eee04ae55a854a80af2b7c02bc27f00af2b5c02bc95f00af0f8c02bc19100af2b3c02bc6ab00af2acc02bc057025727dc095c6bb025728fc095c12b0293235c0a4cac7029327540a4c7770293289c0a4ca970a9504ae1b3812b825605265648149958205262f38149882e052656381499586052656081498bce052656a8149959e05263bb814986ae05260a981498292042a0a9c2f502a705340a9c1fd02a704942fc414980860df2095cad502572b0c095c05502570d5c095c3a70257010c1be405783d2015e0f9805780ae04ae56a812b8c5e2b7202bcad700af2b2402bc36700af015c095c36b158d015e0d580578352015e2c58057959e015e5598057867e015e2aa805787c6015e35580579dfe015e62c80579586015e700805795ae015e4af80578322015e65a805783ea015e69b805783c2015e68e80579b12015e564805783d2015e0f9805786ce015e02b812b8b7204ae543812b950204ae6e5812b947e04ae4fe812b850a04ae645812b958e04ae682812b8cee04ae286812b85a604ae2cb812b89ea04ae2a8851880af2b1c02bcac900af28a402bcf4100af162c02bcacf00af2acc02bc33f00af155402bcf6f00af3d7c02bc43b00af13bc02bc1f300af07a402bcadd00af18bc02bce5d00af0f8c02bcac300af187402bc42f00af1aac02bceff00af316402bc69900af1aa402bce0100af15f402bcad700af257c02bc19100af32d402bc08f00af193402bc02d00af163c02bcd8900af07d402bcd3700af078402bcd1d00af008c02bc55700af0d9c02bce8b00af0dac02bcd0500af345c02bcd2f00af112402bcd8100af366402bc12b00af06dc02bca4100af2a1402bc9ef00af08d402bccfd00af344c02bcd2b00af110402bcd7d00af365402bc4b700af0a9c02bc4bb00af015c0a4cdcb02930a140a4c4c50293322c0a4c4cd029319dc0a4ce3b029301740a4c55d02930d140a4c29d029319540a4ccf90293343c0a4cd27029310fc0a4cd79029336440a4c4b3029313040a4c4cb029338dc0a4c56d029319e417140579482015e002805786d6015e56780578622015e51480579566015e4af80578ffe015e12c80578496015e3b5805780ae052656581498c4605263bd814985a6052621a8149946205263fb814989ba05260e081498e66052620681498a3205262b3814995c605264bb8149910e14b202bc31100af28a402bcac300af135402bc6b900af0f7402bc40d00af101402bc057029314640a4c1a5029306740a4c6a10fed04ae56b812b86d604ae567812b862204ae514812b958604ae56e812b8c5e04ae2c5812b956604ae19f812b8aaa04ae700812b92be04ae68e812b86e204ae3ff812b948604ae113812b849604ae0a4812b93de04ae3b5812b82c204ae565812b89aa04ae35c812b874e04ae206812b886a04ae202812b81ca04ae11f812b848a04ae06f812b860a04ae108812b8256054e0a9850b893a142e0ec850b91b6142e1a4850b86b6)))) (q (q (ReplayFast.packedGroup 6 0xb8e73782e39d060b8e27082e380020b8e33d82e385c6162e758858b853a162a238c471158d196e0768ac28caf30f432bcb1d187d1956726864d9cca168611985a08c6f1aac31bcabf107518761ae861d8b9e195a309c08f0c2717d4309c42f0c270b9c309c2330c2733f4309cd130c2734ac309c4410c2735f4309cd950c2712c4309c2690c270d14309c60b0c2733e4309cd0f0c27349c309c43f0c2735e4309cd910c2712b4309c2a10c27132c309ce370c27372c309c1290c2712f4309c0270c271324309c20f0c2738cc309c4030c27394c309c4390c2739a4309c25b0c273a14309c2670c270004309c47b0c2709bc309ce650b433a0434a428983d20a262ce828883d3023c0f4cd0503d1163e2078d06885f163c56442e7885e0b9e56a82e78b420b9e1738ad6851334bc14443c987922b3a1a8cabb06a31ddc0c2434186820d461a88ae08c0f0d9c303c69f0c0f0224303cb310359023e04785f5996e17d60be8cb487ff08cc1ffcac907ff163c1ffcd8907ff349c1ffc26107ff35f41ffcd9507ff12c41ffc4c107ff132c1ffce3707ff0b8c1ffce3307ff13241ffc4bd07ff10e41ffc4ad07ff097c30342e787fe0b9e1738ac0865b257c196c32d0c0516a65248a848ac702242b1431795920c5e36a83168ac7114c2b1c34f0c6d0dae560836b8dc60daa00ec553003b0074275448d958e123627a865a88b71674693438d9cae0e36736838d9cde0e3672e838d8c26394219bcd9509610bde56382f78b520bde24682f7844a147a176c84101a508e642482ec84673ab4119c35d1d55088642c852881af2b7c06bcac901af262406bc99d01af062c06bc0d704430c44110ca2904432b74110c54304431ae4110c4350443088c110c22104671504119c1d5046709fc16c42218856088656a822191c60886212822186ba08862c382218586127210ec521043b046c20b40d784fe035a07dc2cf01f70b6407dc76d066d035e11c80d7933a035e4c980d781ae03ee1ae80fb844603ee1b285f481af08e406bcac701af267406bc99f01af062c06bc8e301af237406bcad701af03ec06bc23301af089406b40fb91c603ee56a80fb91ba03ee56b80fb847203ee56380fb95be03ee56480fb931203ee4ce80fb933e03ee4c980fb831603ee4e680fb93a203ee51180fb943e03ee56e80fb8a8603ee1c680fb886a03ee18380fb8a8203ee51f80fb83aa03ee0e080fb85aa03ee36a80fb805a03ee40380fb8a1a03ee54080fb85ee03ee56580fb819a03ee22d80fb894e03ee06b80fb843a03ee11080fa84672b54119cac704672b24119c18b04670534119c2330ac72b042b1c6e30ac71874286423995ba08e611c856388562b5206bc2cf01af035c16c433783aa20ea11cc99d0473264c11cc18b04730d7411cc8d50473238c11ccad70473088c11cc56304730cdc11cc2390505158e11185639502158e177856384fe08e616782398472158a31fc43507151876066837c8c1b11ac1d3456395ba158e31b8563958e158e04685638112158e562856386c62b0211cc40d04732b1c11ccac9047308e42b1c6dd0ac7158c306c5510a3517d605c8a80858710ac161c453058517c63bb883a8b3f2a042cfc1a3150d1656543859596ee2a222b5c8d70ad715ac2cac3a315ad164e17a8ac28b1739342c5c4d90b1739ac73f452d881a150a285cacf0a172acc2a641d7893e075e24c81d780da075e05b81d795c2075e0eb81bc895718345674407957a2a0214fc309053d0f8e0be83e383160ae21e6c357079b0ea41f44045814e011604d8044859b05f4166c22505990e961a583e8868f20ec1a3c549068f089416c42af855e0d1e5658347902a2b7a165c5cf05970e94165c3a905970c3456b424d82f20932163c2c705970894165c2cb04950b260be82c985921522016c08b005b0234016c089005b2b14016c5b50a79002e6d1800b811e002e67e800b805a002e689800b9a62002e224800b9b02002e6cc800b896a002e262800b868e002e2ab800b8972002e266800b80160f3671d83cd89a60f361a283cd8c160f3667c83cd9a1e0f3669683cd88820f366be83cd9b2a0f3625883cd89820f3626583cd9c6e0f3672b83cd8ab20f3601383cd841e0f3620183cd886e0f3621f83cd9af20f366c883cd895a0f3625e83cd89920f3671983cd9ca60f3673783cd89c617c21bfcabd06ff254c54243798d362b521b8c59309550cfe111837e86330c44286409981320f32172c94d0c7d0ab613e82ad81c209e214ece5f053b184c72e426d874e09b61238482841b08ec1d341fd8aca2b720bec17d158507d60d7840a83e70df40f5c2f50a3500b60168d1883d300b468b408f811e19320c6c96d031b25c4571417d82fa0636562818d8d5a06360c68ace83c31a0c56341c388960b92024c5f5158d011e023804882cf059c56241a584da2b220cec6b51589003e0078ac083231ed42ca40078dca001a0b2c36702c90586117827a82072b04081c59f080d015e4fb8a808047008c02bcac900af17b402bc36700af28ac28640239592008e2c780239b12008e0fa80239a6e008e0f080239a3a008e01180578aae015e0f4805783e6015e1b380579d16015e56b805780ae040e0a081038286040e2ea810386f2040e23781038676040e20b81039596040e6d181038f0a040e3c581038f12) (q (ReplayFast.packedGroup 6 0xc4a385c40d08f91b9e56186e78dce2b22384c6ab13451c1e56387078dc61c1e2b7869c8e0b173c382c1510d111c061c0870192be1c065408701951a1c06228870187721442189c31315851b9e0a6837c8d631dec29846ad8b9e1ab62838a808c8f2b1c323c2d90c8f11fc323c6470a310bb604282ed883a0bb656482ed81160bb604282ed8af20bb61768ac08d4b0214352cac10d4b022c352c1510b790266241809981320fba18ecab306391a7634e8ac68d43143c350c1a10d43047c37b469d93aa11c205ac543016b02d424140d395aa034e56b80d39082034e2b780d38c4e034e0a580d28d3710ec15b469593de1a564fe848c8c9b2b54326c38d0c9b0004326ce5d0c9b394c326c2e30c9b39a4326c5850c9b3a14326467f86ce0b02054c0a90cfd1a1e2508ade8d071814341c61f0d0709c4341c26f09dd15563138ad6856f155415b467f888a0b0227bc84309ed128652184a18ffe0c1224dc4a109372cdc24d45a993de16a217ccad705f3257c17c43a187421a322fec3d10a8103f613880fd81fa17f673385fd9d0209ba2c1cd2b04c9112667c808e84fb012c570426f895209f20bcc2b902f320ec0bcc1d502f1054e137815287af10ac2a142af855e2b1a158c40d0a8505e60bc82d8855f17e42c142ad855e0ab62ee82ad8bfa2b7a10acacb042b0854121427d856609f6224827d9e0609f614c826b884209ae13582b0842b130c10ac4bf042b0f5c10ac2ad042b085413e4557948e06da06bc0d7134511a6177846988a611a61bf8ad6812b056c04ac09502b1119e233846995c211a6234870089cf0afc10444e58d4a139a19cc4e50671139e2ab83388893139427342b185621ab2132c6a104c907a60f484488cf71a84224408f811e34522b0c08f1a25084e33d8d12841f083c10941ed83da1ac215ac2b50cfd0ace159868283f307e434341ef83de1a52132c2650d351126224869a84c3098434e444188821a7213ac2750ac1075e05e81d6868f1b9c56242d5868e0b5214fc12d053d046608c8ac48a6b14d4564452d862214b2164c3d1059117662ec8ac280af257c02b46fb9b221bee68786fa8e073bc4381c68d1de51c0623081bc8dfb39b437ec38d1cbd11b6532846d93de11b623684008c33079437b439194820e42231c57b08c70704231c46309dd1386270867e899b133434345479cca151a19ec33d1581171e368843886870d0c62c424f81d6093a2e2c9270b89138e15584288003138c000c0010b8f171c74146158afa18522e9c5d30c3306dc30ccc3d0c33186461f431d863a2b3a37dcd27087d1be618e8ace8b8b253c2e241f785de07de0fb86f988660e02376c6ed0979118e23182e28def27bc37bc9fd03811bd603884ec8de72b3c379c76d04951bbe3b6824c82df0a140b7c12102df072c13e411982de046213bc04504ed0c4e36a83138a660c4e1be831382360c4a373c6e715011b3604f86cd814e055a1a2c3450ac11b1e3668ad688071b1c20146ed895a19de6938677887e364230ac5a10c2b19dc0db44e989d21852374c17d0dd305e42a446e78b9e1b9e4a986e782b21b9e0468ad68dc32b7c370c1bb07e11b7e56786df900e15221f8cadf07e30fc436fc5410dbf290436fca33036d0ede56e83b7876e0f5a176cad705db175c17646d9845e14ca0fac1f50ead132604284c885cf13d417346d788f61b5e2fa82668da7182401344d989b21a0a368c20f08051b3e56386cf939e1b3e23f851a89db1764561432394822a1a154cacf05532acc19141fb89da07ee15481fa8d6b089415c44c9835213260e28208879b13241e6c6b1079b394c335425f8d6a097e12f83cd8b3a10e200bc17b07990046560801189d600462a980118022005e00b8ae08cd709bc335ce6b0cd7054c2a3ce850a8d007600e8ac08a8f00042d044d796e6151a210c4d70d59067e210819f833e19aa32ac45309f1132e26586948c9b2b54326ce5d0c9b10b4326ce690ca911e623c864d84de193614e864d9cd61932366c953080d1b2e3f485328d930d3c225443f887e1ad235dc4cb0d77132435dc6950d751b1e013820e8a6b1b5429a46c595661b1652185948d87132435843df87da0f7e1ef86c381c21602360c2bf0d831af4360c1a904111af615f86bd837a1af622282028d771ac417141198232056a21bc4370d7710fc35dc6b50d77364435dc4ad0d770a8435dc4cb0d771a5435dc2e30d771ac435dc4c90c170a6c305c2670c1716742fac43904b510be16980f487ff1f5c29942e785a61c92119c2e707fd002e119800b885e002e2fa800b85ce002a0a9c2e702a515862fa860a88f30b9c23cc23308f109c621782718bea09c61738270841710bc105c5f5041503462fa80d0841f17d410744d185ce1342147c2e7051d139611984e481fb10bc07ec5f501f909be173826e8aaf08cc2b041e7885e079e2fa81e689770b9c25d425d8bea0976217825c84b710bc12d42898512155e217855688ab10bc22ac28908a91ad62178d788d630b9c71946ad84663aba0f4c1e91a5d023e0478cfe8d4307a4698469d885e35f234dc42f1b011a561738e368d0f0b9c71d468384663ac233fc2331d6519ee0478cfc8cf30c44299464d9d0a193233bc66d0bd5196632c83808847108c563458b80a6162e02c827a8ad315a456742e384660b8e72b82e39ca6) (ReplayFast.packedGroup 6 0xadc13ac61f04eb10ec13ac4ef04eb030c13ac57904eb021413ac0cd04eb2b0413ac36b04eb316413ac10f04eb175c13acc8d04eb091c13ac57d04eb368c13a40c3850a030e0bd80c39592030e06182f18d820daa165c0c70597107c165c42505970b9c165cac3059705ec165c63105972b5c165c2cb05e31b2c2ca42e7850a0b9e56482e786ce0b9e37182e785fa139a165cac9059728ac165c41f05971094165c2bf05970a14165c42b05972b54165c17b059718c4165cad70597001c165c40d059711fc165c6b905972b7c165c4350597111c165c4a105970b2c173c35d05cf1244173c41b05cf121c173c08b05cf15e4173c08505cf1214173cac105cf1464173c84105cf175c173c0d305cf11b428742cb87d20b2e1d083ea855712b4155c43d0557368c155c25b0557103c2e341579592055e0ae815782ae0aae042836a818f031c155cab315bd09d614482759b9609d625c8275825209d62698275804e09d613a82ab8ac20aae33d82ab9b320aae25a82ab898a0aae26882ab899a0aae2ae82ab841e0aae68782ab9a5a0aae22082ab9b2a0aae25882ab89820aae26582ab871a184a077c285024d031e56180c782f6031e31880c795ae031e06380ef85ee03be2ca80ef81de0aae16582ab8d120aae56a82ab84460aae33782ab95960aae2ee82ab958e0aae56482ab8dba0aae3b682ab8b2e0aae00382ab88fe0b9a077c08701df1774077cac701df05ec077c22301df19bc077cacb01df0a04077cac901df0bdc077c63101df2b5c077c59701df18a4077c50d01df0334077c2f101df0df4077cad501df0bd4077c0070919031e56180c782f6031e31880c795ae031e2fc80c785ee031e2ca80c78772031e06380ef940203be18680ef958e03be56480ef8dba03be37980ef8eda03be2e580ef8a6603be14280ef87a203be2f280ef8d220582063cac7018f2b24063cac3018f05ec063c631018f2b5c063c5f9018f0bdc063c595018f0ee4063cadf018f03bc063c225018f0c74063cacb018f031c155cac105571b8c155c50d055714cc155c0cd0241031e56580c78572031e0bd80c78556031e29880c78cea031e1d380c781d6031a155c0c905572b2c09040ef959203be04380ef958603be0bd80ef8c6203be56b80ef8bf203be17b80ef8b2a03be56f80ef947e03be14280ef877203be31480ef8a1a03be29980ef819a03be17880ef95aa03be00380ef824203be56580ef8b2e03be36f80ef900e03be16980ef838203be33a80ef946203be29d80ef959203be56b80ef800e03be14280ef82f603be24680ef8a4603be17a80ef958203be08880ef81de031a090c285024305ec090cac902430df4090c10f0243004c090c0df024303ac090c0db02431024090c3e902430484155c35b05570d24155cae1055706fc155c2ab02c118a61428629959218a636a86298dc618a2178c17b05e31c14178452395ae148e2ca85239082148e2b78523891a148e34a85238b3e148e0d385238c3a148e2f285228a6f1e7429bc70d0a6d18a63728629890a18a65608629838218a62268629810a18a60f286c0818f0a14063c085018d17e656185f982f617e631885f985ee17e656b85f98d8a2b7a2e6c06d0851171654d8ade86a317bc2e24087958e021e1a880868b231df42c8c6db082d049e0ff8127889a139a043c127010f0a140434479835211e60d581bc878f1e741e3c7b10a41087636a821c876f0d9c28643978e0e2b021a3cef1068f0f1c7794121850a048603b812182420572127c57d08f1049e0938adc830b093c56541278ee6049e55d8127830a049a0aac2b902ab1aac0aac15702ab0edc1a34127824e055656181558b9605561be8155824e05565648155958605562e58155958e055636e8155850a05564fc81558ee6055617a81558846055634e81558b222b52093c773024f2aec093c18502a9030e09380c3818619620aac31102ab05541cbcad5072f10ac26a41559592055656381558dba055623f869c818f031c093c397024f049c0aa40c7810a031e063865887ff0ffc1254557947e2b7a19fc1e30aad0bde1888542810f2b24043cadd010f2b0c043c08705ef0bdc19fc0cd067f032419fc70b15810bde04382f785ee0cfe20686e685ef2b1c17bcac905ef2b0c17bc33f05ef033417bc0c905ef2b0417bc2f708f90cfe56e833f810e0cfe2fc833f8dce0cfe2968590810f2b0c043cac9010f2b54043c5cd010f021c19fc0c9067f1c1c56042f78dc60c62043cad5010f021c17bc9d5158d021e56a8087958e021e56480879576021e3bb8087810e0bde51382f795860bde1be82f783d618ea043c777010f2b24043cac3010f27dc043cad7010f0234043c707010f2b04043c2f7010f2b2c043c37d010f021c19fc64903d50bde23f82f6810f2b24043c707010f2b04043c9f7010f2b5c043c08d010f1ddc043cac3010f2aec043c37d010f043c043c629010f07ac043c0db010f0d9c043c399010f0cfc043c631010f021c35b470b958e1c2e371870b86321c2e21584d48b232b0c2c8c5910e172b04385c05506f9164656385919576164620685918c52164615885918e0a1646356859195021646253859186c61642373cac70dcf1ddc373cac90dcf2b0c373c14d06f917e656485f9958e17e63bb85f993d617e637385f98bf21c2e385870f8622))) (q (q (ReplayFast.packedGroup 6 0x11442344171949205c6525842e81df005c077cabd01df2b24077cac301df030c077c6e901df031c077c42b01df2b54077c42501df107c077c40d01df28a4077c04701df03bc0b8c54902e320ec0b8c28b02e30b9c0b8c2bf02e302bc0b8c22902e32b7c0b8c46902e328fc323415787f2055e0b8838281df031c077c01701df10ac077cad501df011c077c99b0241030e06380c3884a030e20f80c38856030e20680c39592030e51480c39586030e00b80c387a2030e0ab80c38f42030e08f80c381de030e1e880c2823f2b5408fc08b023f023408fc085023f2b5c08fcac1023f254c08fc8d5023f15bc08fc841023f16f408fc519023f143c08fc503023f27bc08fc11f0b6d030e14280c39596030e21580c395aa030e21280c3883e030e05780c38d7a030e22980c3845a030e56b80c3830a030a0aec40d02bb2b0c0aec17d02bb20740aec51b02bb0bd41be415787a2055e06381578856055e56a8157884a055e20f8157802e055e023815782ae057656580ef8ff203be14280ef815e03be077815d8d7a0576177815d88a20576229815d8b16057656b815d87720dfa0abc0c702af10ac0abcad502af011c0abc42502af107c0abcac302af1ae40abc4c302af0a140abc0af02af114c0abc0c315ad04862128121883e04862158121881a04861428121815e0486360812188a6048616181218aaa2b02070c3c701c30b9c20b40c983561b02063c3110a85011e5648047810a011e20e8578808b0484022c59f0c51005e56e8017802e01165598ade802f032400bcac3002f05ec00bc0c7002f0ea400bc3e9002f011400bc491002f089400bc3ef002f005c023cad5008f011c070cac901c3088c070c5f301c30ae4070c24b01c31354070c37301c3129c070c67901c30334070c67501c31ec4070c6cd01c313b456540c98522031a022cac3008b0384022c15d008b0c44022c5cb008b031c022c4a7008b05ec022c631008b2b5c022c3a9008b0324022c3ef008b005c022cad5008b2b1c022c157008b0114087415d95860576070815d95920576023815d818e05761d4815d82f60576318815d95ae0576064815d883205760d7815d8b960576500815d87d205761ae815d802e057656a815d958e05763b6815d800e05762f9815d8d9e05763ab815d8e02057608b815d82ba0ff20d7c0c7035f05ec0d7c631035f2b5c0d7ca01035f005c0d7cad5035f2b240d7ca29035f29f40d7c40b035f2b1c0d7c76d035f17cc0d7c6cf035f1d5c0d7c11702bb06bc0e040e1958e038656480e1808e038606380e181c205761b9815d819a0576253815d81920576561815d82f60576318815d95ae05761d4815d87de057600b815d95aa05760ab815d808a043a070c15d01c3031c070c45101c30324070cac301c305ec070c3a901c30fa4070c35d01c318c4070cad701c3005c070cad501c3011c070cac901c31444070c4d501c31034070c3df01c32b1c070cac101c303840fbc50d03ef0dac0fbc56f03ef21040fbc0cd03ef0e040fbc51903ef140c0fbc08b0d410576063815d88a20576064815d958605760bd815d875205761f4815d86ba0576318815d802e0576188815d94f60576288815d958e057626a80e195ae038656a80e1881a03861ef80e19582038642080e18c4e03862b780e18296038617680e1840603860ff80e181c20576029858081930a4406340479586011e563804782f6011e06380478752011e1f480478692011e1ad804788a2011e14880479592011e3718047890a011e10080479582011e10f804783ba011e064804782ba011e02381f7805e07de13e837c82431144090c29102432b24090c35f02431ad424240d3808a043a063cac7018f2b74063c0d3018f1db4063cac9018f031c090c40d024310ac090cad50243108c090cac3024305ec23f40d395ba034e069812195662b7a069c08701a7031c069c41f01a71094069c2e701a70afc069c28501a72b24069c42b01a72b54069cac301a705ec069c63101a72b5c069c00701a71034069ce5d01a73d04069c2cb01a70484069cacb01a7034c0fbc59503ef14340fbc53303ef165c0fbc3b903ef03340fbc22f03ef09ec0fbc52303ef0b1c0fbcac103ef021436040d3883e034e21280d385ce034e56480d38856034e56a80d382f6034e31880d395ae034e00380d3881a034e51580d384ea034e56080d386d6034e2b780d39082034e28d80d38a32034e11280d385a6034e37880d393de034e0fe80d3819a034e2eb80d383ee034e04580d381a60bc630e82f18a562a120fbc2bf03ef0a140fbc17b03ef08240fbc20303ef030c0fbc33f03ed09d61428275885609d656a8275884a09d620f8275959209d60428275899209d636082758b0209d611282758012185a0fec41f03fb10940fec2e703fb0afc0fec28503fb2b240fec42b03fb2b540fec17b03fb18c40fecad703fb001c0fec57903fb1a540fec48d03fb106c0fec3e903fb155c219412185ce04866c4812182f60486318812195ae048668281219ede048623f81218a360486112812183fa04862ca81218a1a0486299812187720486066812083fb05ec0fec28503fb199c0fece0103fb11fc0fecac903fb18c40fecad703fb001c0fec60503fb03b40fec59d03fb34dc0feceff03fb0c440feca2b03fb1ae40fec1fd04eb3d7c13acadf04eb) (ReplayFast.packedGroup 6 0x19bc05ec1cb017b13ec05ec15b017b098c05ec37d017b0384087402f810e00be00b802f818600be023802f893e00be101802f80ca00be24c802f80da00be561802f957a00be022802f8dd200be065802f817a00be56a802f821e00be1ac802f821200be214802f958200be017811d86c6056a05ec087017b005c05ec0c3017b011c05ec203017b02f408ec1ff023b2af408ecac3023b011408ec6e9023b032c08ec151023b127c08ecadf023b290c08eca8d023b047408fc65515ad047600b811d95920476003811d8a6a047656f811d9486047655e811d8dee04761b7811d83ca04760cd811d86f6047623c811d82be04764b3811d891e2b02077cac901df005c077c0c301df011c077c4850509031e0e880c7838e160204acac9012b021404acac1012b1b8c04ac08d012b055456b4045808a02564038ade808b011404ac095018f07c4063cac3018f005c063cabd018f0114063c6ef018f1db4063cac9018f030c063c0cb018f0df4063c2f5018f031c077c04501df0254077c44701df1db407740c7881a108a04acac3012b005c04acabd012b011404ac6ef012b1db404acacb012b030c04ac0cb012b0254063c10f018f031c08ec159023b1aac08ec2230571031e07580c781b6031e1cd80c787320c3a04acac3012b005c04acabd012b011404ac6ef012b1db404acacb012b030c04ac0cb012b031c04ac285012b056404ac151012b056c04ac10f012b0e6c04ac30d012b047404ac0eb0c7101165618045959601161e880459592011606180458196011600b8045957a01160238045808a02561128095859a025604a811f83ba047e582811f811a047e0a8811f8402047e56b811f875e047e28e811f8a36047e0cc811f888e047e087811f823e053611d814d84f605361dc814d951a053632f86f6823f10341c54095802e02560228095844a025655e8095859a02560618095958602560658095812a047e206811f883e047e212811f86fa047e17a811f8a360b9a04ac017012b011404ac225012b2af404ac223012b0ae404ac6ab012b0b3404ac0c3012b2b0c04acacb012b032c04ac285012b043c04ac0eb012b025426a404785de011e229804788a21b1a022cac3008b05ec022c14d008b2074022cac3008b030c022c0cb008b005c022cabd008b0a14022c151008b0114023c047023f103408fc42b023f2b5408fc121023f023408fc11f02af0af4352412182421432023c087008f005c023cabd008f030c023c447008f2b0c023c0cb008f2b2c023c10f008f0394023c0df008f055c023c077008f011c0aecad502bb13540aec3570b65041e56081078bae041e3d78107820e144a0abc08702af005c0abc0c302af111c0abcac302af032c0abc28502af05440abcacb02af043c0abc37d02af0f440abc38b02af12fc0abc23b02af049c0abc16f02af03240abc0e102af0d8c5604155881a0556215815595aa0556003811e829b2b0c0a6cacb029b0f440a6cac9029b030c0a6c0cb029b005c0a6cabd029b021c0a6c24d029b031c0a6c447029b0a140a6c151029b177c0a6c37d029b043c0a6c2f5029b03840a6c085029b2b040a6c6e3029b03bc0a6c40d0a3503be56480ef810a03be56080ef8dc603be04680ef95ae03be56180ef959603be00b80ef957a03be12680ef818603be06580ef818e03be14280ef821e03be07280ef81be03be07580ef86fa03be17a80ef8bbe03be33780ef808e03be56a80ef829a03be28e80ef833203be2a180ef862603be37b80ef8d5a0552023cac9008f0214023cac1008f1b8c023c07f008f0234023c285008f0f44023cac3008f032c023c017008f2af4023c087008f011c077c6a501df0d44077c5d701df0bbc077c0b901df127c077c06d01df2b84077c1bf01df019c077c47501df2b7c077c6d901df06ec077c27b01df0a8c12140e181d6038655e80e18762038654380e1880e03861dc80e185de03862d580e1840603860e680e1837e03862f180e18b02038601f80e18b9a127a065cac9019703342d840c79586031e00b80c7957a031e35580c78572031e14581788187005c061cabd01872b24061c3110187030c063c225018f0b34063c0c701971b74065c64101972b54065c0cb01c31034070c47f0a35032e188847c818f030c063c225018f005c063cabd018f2b24063c223018f0ae4063c24b018f031c065c0cb01c30334070c7a102b9032e06380cb884a032e20f80cb881a032e56480cb8186032e11280cb802e032e55e80cb8446032e12580cb81c2032e06380cb8856032e56a80cb808e032e06180cb884a032e20f80cb881a032e11280cb9592032e00b80cb957a032e11180cb8496032e15c80cb858e032e51480cb9586032e56580cb888e032e14280cb89ce032e17380cb82ba032e29080cb87aa032e06580ef83660852063c31109a9030e56480c38186031e56180c7802e031e55e80c78dde031e3b680c78622031e1eb80c795aa031e06380ef881a03be23f8422818f0c4426a40c39592030e51480c39586030e00b80c3957a030e06380c3881a030e21580c3818603be37480ef81de055e3d08157823e048606681218856048656a8121884a048620f8121802e04865648121850a048605781218242055e360815782a2055e177815788a2055e22981578586055e560815788d2055e2eb8156830b)) (q (ReplayFast.packedGroup 6 0x5be0b78c72805f00bc56441f595ae07d64f981f4845b0294116c0a107dd08a663982298b5a31c210cc95f043327f45404215929a0c8a0eec15303bb0a3c0ee42039de61712100c26904030d14100ccf90403343c100cd270b3907f615081fd895a07f62ce867683ef39540fbce4d03ef39b42a341f1842607c613481f1868a07c667c81f19a1e07c669681f184ca07c66cc81f1896a07c613081f19b2a07c625881f1854a07c626681f1887e07c66c881f1895a07c615081f182ae1aea07ec21301fb09a407ec34501fb33e407ecd0f01fb34b407ec26501fb366407ec4b501fb349c07ec26101fb365407ec4b101fb0a9407ec4cd01fb10fc07ecd9101fb12b407ec2a101fb132c07ec0f301fb394c07ec1d101fb3a1407ec4e101fb0a2407ec2a701fb12ec07ec55d01fb000407ec33d01fb03f40f8cc7103e3079c0f8c27103e3054c0eece8102b1075e17481d7819e0dd20e9cb310409074673581d19cd2074614e8e4c838f05f41d941b3850e13a20d7c70315bd06862888286829f159456e405389a6014e1a280538ac2014e69580538882014e67c80539a1e014e6938053887e014e6cb80538962014e25980539b42014e6c9805384b6014e076805281ff053c56540f581f203d60a180f5826203d629c80f581ea03fe07f852e81f303e40d0c1050a5d066e6e5819b8b3a1b5a0c3c311030f13fc351418388f6060e14d83cc817318b405cc0b903071144540417b95ae05ee1a5817a81fb09a407ec34501fb158407ecd2b01fb110407ecd9501fb12c407ec4c101fb132c07eccf901fb343c07ecd2701fb10fc07ecd9101fb12b407ec4bd01fb1b0c07ece5301fb39a407ec1e901fb366407ec4b501fb131407ec4cd01fb0a2407ec4b901fb12ec07ece5701fb156407ec0f301fb000407ec33d01fb192c07ecc7301f905ee56b817b87460e1a0bcc12f05c905be2e48c7082d7114431740a9884a02a6054858082c30bbc0b0c451082903be3bb80ee82bf0ac4238415d82fa05760c5854882b7021c199415989b20566254815984de056621081599dfe056614c81598b8613920abc4bd02af182c0abcdcb02af1b4c3684155958a05564af86b282a32b5c0a8c95f0a2905362e7814d92ae05364af814d89e22b5a090c18b05b1047e4ab811f831613c2083c017020f2b14083c95f020f2b5c083c34f020d04760c4811d82ea2b8208cc235158d041e00b8107958a041e0be860281a7034c1f741018eea04062bb810191b204062cd81d281e7395c37e40ef95760ae2065c53d019703cc28040c39592030e37283ac81632b1c058c777016302c4061cac9017b2b1c05ec6d5017b1b9415740b1958e02c63bb85e0812b2b3c04ac699012b20342a2408d84f202365988272810f02cc043c635093902162b8808583760fba03fc1a10a0501de1a4842880db0bd41be405980b2094a033c3110a19019626b82b880a7100c21c40478af6011e2778047871a011e72980479cd2011e74280478002011e2318047808e1682024c4bf057d011e34085ea802f005c56e4045947e01164f78100802f005c563403f82d61502017c77f005f175c20b4017802e00be55e802f808a00be017803f844a00fe111824a805f030c017c045005f00bc01fc03f008f2c14023c08b008f005c023cabd008f2b24023cac3008f1ba4023c0cb008f021c023c04700930214024c09500930544024c48500930ebc024c10700930234024c49900930214024cac10093014c024c49f00930d74024cac90093165c024c50d00930124032c5ef00cb061c370405395ae014e0458053857a014e42584ae80930234024cad700931bdc024c1c100930fec024c1a7151900fe00b803f957a00fe564803f958600fe022803f8dd200fe061803f819600fe01f80498dba01263b680498de6012641d80498d5601261408049830601261c0804986fa012617a80498846012628e8049881a012602480538d5a150a01fc017007f2af401fcac3007f011401fc6e9007f030c01fc0cb007f021c01fc047007f019401fc285007f07fc01fc203007f014c01fc5e3007f048401fc1bf007f072c01fc49f007f01b401fc067007f1aac01fc4fb007f0b5401fc297007f0df401fc10f007f11f401fc38b007f00fc03bc01300ef02c40eb40678232019e1be8067821e019e01f821880cb2b24032c01700cb030c032c04700cb1214142402f802e00be55e802f808a00be0178065844a0196111824a805f00bc032cac300cb2b2c032c01700cb2af4032cac900cb0114032c6e900cb030c032c0cb00cb021c032c04700cb2c14032c08d00cb01dc032c07f00cb0254032c49900cb127c032c48500cb2b5c032c06d00cb043c032c42900cb01a4032c06500cf019c05ec475017b02f4077c0e101df0ee4077c59501df1014077c4ff09bd03860b08532817b0dec05ec435017b0924299402f802e00be55e802f808a00be01780bd844a02f6111824a805f2b2c017c017005f2af4017c045005f00bc05ec76d017b1bcc05ec0bd01c3060c14940bd802e02f655e80bd808a02f601780bd85161bca017cac3005f005c017cabd005f0114017c6e9005f030c017c0ef005f0484017c0ef005f021c017c017005f030c017c047005f2b0c017cacb005f2af4017c045005f1ba4017c0cb005f0a14017c151005f080c017c02f017b) (ReplayFast.packedGroup 6 0xc0206bc33f01af255c06b413b8526047e13f805e8223005c088c53102231434088c16702231d440304109802e042619f810981160426044815080c3022c030c36700c3074c0b24009958e00265648008809f0c44027c435090500261118009851a0026004804f88a2013e0278061849a0186415806180c2042653e810995ba04262128109883e027600b809d867e0276057809d85820276045809d95f602762da851480c30024030c061013b109456e4061867e01860278061849a01862288061851a0186111806180c202761f6809d86c62b02030c00900c30afc030c41f15b9013e146804f8212013e0be804f85b2013e149804f867e013e004804f80c2013e027809d89060276084809d82fa0276561809d905e0276564809d813a044656f8111886a0446565811185760446088811f8302047e514811f93ea047e08f8a8c82231774088c4930161027619f809d9592027656e809d851a0276084809d82fa027616c809d809e027604e81118906044605a811188a204460048111844604461208111884a0446279811195aa044656b811186d604461d38111847e044619f81119596044656b811186d604460838111800e044615f811187da044636e8111843604462d281f482130184084c83b02132acc56f40dd802e037628a80dd82ca143205ec1b5017b0ef405ec0dd0221013e564804e815b019c056c1eb0a9d013e004804f815a013e228804f851a013e111804f95ba013e20f804f809e02f606680bd958602f60c580bd83e602f61b380bd8dba0b0204ec33f013b018404ec6ab013b2af441d406983162b0a030cac300c30a34030c1d500bd013e188804f894a013e18c804f878a19fa004c04f00130a34004c00900c31ddc030c06100d30bc4561406183aa0b2a004c01700130cfc004c04f00132b74004c00900c3150c030c06700c30a34030c22300c317ec030c45100c32b5c030c16500c3257c28a405f83160b62027c33f009f2b0c027c543009f2b74027c28d009f0e2c027c17d009f0c44027c363009f2b04027cadf009f2b24027c4a5009f2094027c82f009f20ac027c223009f1144027c04f00bf0afc02fc3ed00bf08f402fc6dd00bf033402fc67300bf19c402fc53300bf0acc02fc06d00bf2b5402fc42300bf1a7402fc1e100bf19540fa404f851a013e178804f82fa013e1d3804f847e013e565804f83ca013e05b804f86be013e027805f819a017e033805f855a176a027c17d009f01b4027c109009f02f4027cad5009f281c027c56b009f2754027c413009f068c5134009851a0026561800985e200260ea80098012013e2f8804f956a2b7a004c28d00132b0c004c18b00130b0c004c38b00130bc4004c23f00130334004c37d0013004c004c2f500130274004c2230013013c004c35f00130d94004c23700131144004c35b001301a4004c0b700130d24004cad500130954004cae10013133c004c13b00130184004c1cb0013017c004c24d0013150c004c31100131294004cac900131b74004c423001314cc004c1e10013274c004c00908ed017e1f6805e86bf114424f4359867e0d660a0835982860cea1a8c01719150cfe00b8ac483e710340f9433388622b1a172cacf05cb093412542cf85ea0b9215ec29305b10a2e066810e83032abc1bb40b18eee02c6058818185ea0af200bc01703032b3c0c0c2230303005c0c0cacf03030a2c0c0c181059f005c167432399e20c8e0dc8cee863b2b7c18ecab10b810c4e22d8260861f2b74187c42b05ed082e0c5814c823f2b0c08fc5cf023f257c08fc11f15ad060e0e981fe81a307a4068c4d301a30d14068c02701a3083c068c08f01a334ac068c44101a3366c068c0d1030734440c1cd27030710fc0c1cd97030712dc0c1c4c5030713340c1c4550307131c0c1c4bb030710e40c1c25b0307364c0c1c4b3030713040c1c4cb0307395c0c1c559030703cc0c1c2730307060c105c0d1041710e4105c25b0417099c105c20b061f103c6d141e78272079e36881e78872079e12d81e784ce079a16cc22305b10c36206851886030bbc180c453060316ec54042fd959e0bf655b854c85e3088c09042b386220ace18c82b386c60ace06682b285db124c30d42e7869e186a172c51b05cb1474172c1990d1d0b5628682d5819a0422165c65d10750b0e066810e857b005c15ecac5057b18dc30d42b382122b020e8ce5303a10ac63588ac8825304bc09442af87722a1a151c01705472b14151c95709f90a861778a8480bf164c02f41f1840207c20b8c171159502f605e85e0824f0f6456140c98192049a14fc3d715b909e64fc827885370c7456742918b222b22098c131053d0406354810080db05f4036406580ca2b3a040c0810de90a161808ac88197005c0654281802e14f2094c13d025103c62b080f18b1e1122071c0e301e303c4293427d958609f6028827d81ca042a13dc28f02b104562868115822a14c2094c12904f708a4562427985de09e64fb82798c0e2b5a13ac601158504260848ac284e7083c139c6fb055509c66d182719b4209c632b813884d7187c2d140ef81de2b3a0fdc4a903f70acc0fdc26b03f509be36e8ac684c70c44131c3c5158d09363b68ac681a7129c06941e788f6079e0f3824d8c12372a124cab70dbd090e1ae8243869e090e33282f8846b05b411ac17f0609))))) (q (q (q (ReplayFast.packedGroup 6 0x14cc05dc22f0177143405dc25501772b0405dc0e10177002405dcadf01771b7c05dcacb0177152405dc3d1017706cc05dc2b901770ddc05dc2870177010405dc17301772b5c05dc38101772a3405dc3b90177023405dc5ab017702ec08bc4510a2102ee56580bb873e02ee0a480bb876602ee05d811783c2045e045811682e72b240b9c0ab02e714340b9c25502e72b040b9c09b02d701040b5c3890ac5045e23c81178822060a070cab315bd02160048085810a03862858ade810b02ac042c08501c31434070c30101c32b7c070cab3022d0216055808580120216564808594e6021653e808594d202165158085958602160b98085959602160c38085882e02163c28085834202160be808581c202160b580858d72021656f8085886a02161828085813202162158085810a069656b81a5958e069656a81a5829206961d3836a834315240d0c7d50735061e53981878012061e0c381a18a9a2b7a0c3cac9030f0acc0c3c0cd030f29cc0c3cac3030f28ac0c3ca69030f05f40c3c483030f043c0c3cadf030f10d40c3c447030f05240c3c085060905ce534817394e605ce0558173813605ce0048173808205ce56481738ff205ce3bd8173834a05ce353817384aa05ce1158173958205ce3fb8173850e05ce0e7817388a20fb20b5c2f702d72b7c08bca43151903863ff8ade8157026c055c04101572b24055c11701571414055c0ab01c3181c070cac101c31b8c56340ab959202ae02080ab813602ae07080ab850e02ae08b80ab862202ae25280ab8a0a02ae1b380ab858202ae055816b83ca05ae56b816b82e605ae563816b8bb605ae51f8ade815702ac0b5c1e502d70d9c0b5c20702d7178c0b5c34f02d72b5c0b5cadf02d70e040b5ca8d02d728fc0b5c5db158d045e143811786ce045e04d81178082045e2288117840e045e0e281178152150a070cab315bd037606680dc815b13dc192409b9592026e04d80ad8dba2b1a04dc24d0137026c056cad5015b0384056c16b015b2b5c056c381015b0e1c056c757015b07d4056c451015b2b24056c009015b0934056cac3015b0ae4056c373015b05f4056cac7015b17cc056c36b015b001c056c117015b0b4c056c4f5015b2b2c056c1eb015b0f74056c0ad030f08b40c3c395034105ae070816b801205ae126816b81320ae2070cab315bd026e020809b8136038655d816a8137093404dc00901370ae404dc17d01370dcc04dc42b0137051404dc5070a8502660be809986e613ca020c28700830e8c020cac90083101c020c40900830b34020cac300830fa4020c0410133088c04cc22501330ae404cc1c7013301ac04cc2c70133041c04cc145013313cc04cc4910133122c04cc21f01332b5404ccad701332b1c04cc36b01332b7c04cc6f901330aa404ccacb01330e9c04cc09b013310a404cc1cb0133038404cc51101330ee404cc22d01330ef404cc2f7013313cc04ccad701332a3404cca010131038627f80e1894e09da04cc28701332b0c04cc6f901330aa404ccacb01330df404cc3a70133036c04cc4290133072c04cc0750133082404cc367013300a404cc0e101330c7c04cc187013108f611e8ac688132acc56f43a395be0e8e1d1840995ae102628384098446102611284099566102637c8409859a10265618409959610260a48409874e1026563829f95920a7e1b5829f853e2b52203c373080f2af41b1440394962a1a1feca9b07fb2a141fec2ef03050fee112849c86c708941b1c223057105960638165958e05960b283638d5e0aae1b58ad683870d3c0e1418d95aa0636080818d91aa0636490818d86c606360c683de84e33414138cac704e312b4138c27105550fe67a083f989de1a6a1b1cad506c7159c1b1c85b06f10d465678351849a0ae219fc08b067f074c19fc20b1585079e1a881e783ce0cfa196c363067d09ce196833e8417082c19f414d829a0cfa068c35101a1090e1a8827282df05bc19f40f584860cfa00bc01701e903e600b80f88433086419f410182020cfa04ac095067d055600b815481fb0d4407ec0fd067d05860b0833e83e30cfc0f8c35103e1055e19f815786a2055a029c35100a508061a88200845308a419f41c7838e0cfa10ac215067d0aae1a882aa87df0d4434143df8e120cfa17cc2f9067d015e02b833e87b30d44368420f86a2083a1a2c35106890d561aa833e86d70dac19f43d78c6e0cfa098c131067d002e1a8800a86e30dc419f402380460cfa081c103067d067600b819c879b128c19f43c78c8a0cfa02ec05d067d0f16304833e81ef005c07b43b38b920cfa1d8c599067d09761a8825c875f13ec19f43ad882a0cfa0b9c173067d096612c833e87530d8c19f436186c20cfa19dc33b067d051e00b814686430c8419f43a18b1a0cfa1cdc0170a7d0e66321833e86130c2419f438d802e14ba1c3c5a5067d0e0e4a6833e8703257c19f437f92ae0cfa1bbc5ed067d0dce355833e86cb19c419f43018ce60cfa165c6a9067d0aee34c833e8567175419f42ad8bd20cfa12ac5e7067d0906327833e846f194419f422b8cc60cfa10dc653067d078600b851683a7005c28a4179867e05e600b8179827a05e20dac33f036b08ac0dac20b036b2a0c0dacb7f15bd068e105833e8303005c0c0c465067d059e2b882ea82cb01d40b2c0c70409054619f815188a2) (q (ReplayFast.packedGroup 6 0xac042c087070901ae1b0806b823601ae21a806b959201ae1d4806b945601ae72e806b95aa01ae3b5806b8eea01ae2a4806b875e01ae202806b8a8201ae17d806b82fa01ae15d806b820e01ae77f806b947e01ae30a806b87d601ae0e0806b81f201ae4bf806b8dfe01ae1d08ae280cf0dbc033c80700cf1234033ca3f0809018e5648063958e018e1f68063840e018e560806386d6018e1b3806384aa018e1d480638ade018e148806395ae018e06180638d72018e1a78063891a018e21a8063893a018e51f8063941e100202dce7b00b7108402dc29900b73c0c02dc33900b713bc02dc43b056d0106215804195aa010606f804181ca0106020805b8106016e03e82aa8083037c020c0e5008310ac020cad500830594214402586de0fda003c009000f001c012ca75004b0094020ca0100830d44020c09915ad00961438025800e009653d8025804a0106560804187522b1a012cac7004b0094020c4a5008310942a1402580820096003802585de00961f6802595920096012805b835a016e36a805b8112016e56b805b8dee016e0f282be804b2b24012c007004b29ec012c533004b08bc012c50d004b0104012c2ef004b0fb4012ca75004b2b0c012c009004b01ac012cad5004b016c012c02500c72b5c031c16b00c7158c031c24b00c70f8c031c9eb00c727d4031c56900c7019c565402580b60096003802594ea0096561802594f60096299802580820096177802587da0096004802593ee0096012806382fa018e16480638a92018e04280639596018e0248063871e018e26f8063838a018e128806381ca018e06380638bc6018e031809b86920472042c009010b001c042ca7501090096003802593fa00964f7802580b60096020802580d6009656a802594ea009653d80259592009628680258a660096117802585de00961f6802580120096012809b8a92026e033809b9596021636f8ade80cf0f44033c04900cf1544033c4df00cf18cc186402580b6009600380259586009653d80258a1a0096066802580820096177802587da00961b9802580ce00965658025817600961be8025845a00962768025863e00960148025804a07fa033c59700cf186415f405b800e016e564805b94f6016e299805b845e016e02d806680d70bbc035c62f00d727dc0bd405b8082016e003805b85de016e1f6805b94ea016e561805b94fe016e004805b9592016e0be805b8312016e164805b82ea016e35b805b838a016e0e5805b81c2016e56f805b86be016e36f805b80b601ae233806b959601ae072825280cf141c033c00700cf29d4033cac300cf29ec033c50d00cf0104033c2ef00cf0fb4033c00900cf019c035c1c700d70fcc035c2b900d705ac035cad700d70d6c035c34900d727bc035c9fd01a5019e003806794ea019e561806794f6019e28680678082019e177806787da019e004806780ce01ae15c806b8d6e01ae0b5806b95ae01ae4f7806b93fa01ae0e2806b8bc601ae035808586b6034a033c00700cf141c033c04100cf0bbc033c3ed00cf0dcc033c3e900cf01ac033c067010b026456b40678a0e019e00380679586019e1b9806787d2019e53d80678a1a019e4f7806793fa019e1ad80d2800f0104003cac9000f026c003c0ab000f0214003c311000f1294003c509000f141c003c505000f019c003c255000f2b04003c3ed000f02b4003c17d000f0dcc003c301000f0d94003cac7000f071c003c3e9000f0d74003c0b7000f18bc003c563000f0d6c003cad5000f2b5c003c3f5000f001c08bc11702572a34095cab315bd045e03581179586045e0d380d3837e034e0e580d3857e034e0f280d38382034e2cb80d39596034e21482c2816f02b405bc085016f141c05bcac9016f02ac05bc311016f0dcc05bc067016f2b1c05bc301016f05f405bc679016f08bc05bc0cd016f13fc05bc009016f2aec05bc777016f2a3405bc24b016f0ffc05bc3d1016f034c04640ad801202b605680b781de2b1a056c09b015b0104056c085015b1414056c509015b2b24056c0ab015b019c056c255015b2b04056c3ed015b19e4056c4a5015b0024056c1c5015b0734056c2bf015b1604056c35f015b016c056c0b7015b2b7c056cab3015b1b7c056c549015b06445654085813602160208085810a02b653e80ad815a045e5648117850e045e228811789aa038620f80e1884a0272056c085015b2b24056ca7d015b0a1c056c09b015b0104056c0e1015b1144056c099015b18bc056cad7015b2b1c056cad5015b0dac056c3ed015b0714056c1cd015b178c056c581015b0d74056c35f015b1374056c0b7015b11e4056c2bf015b0f3405640e18156038656180e186e603860be80e18a8603860af80e185ea0bb2042cadf010b0214070cac901c302ac070c50d01c32b1c070c30101c30d94070c2cb01c30aec070c25501c32b04070cac301c314cc070c28701c3026c070c00901c30104070cab301c32a34070c3b901c328fc070ca4101c30c84070c0bb01c32b2c070c77d01c3201c070c6f901c328cc070c12b01c305ac070cad701c31144070c3ed01c318bc070c1c501c30734070cad501c31604070c4f501c3102c070c00701c30d7c070c3d301c30704070c36f044102ee0be80bb858602ee0a480bb88a21442042cac9010b02ac042cac3010b026c042c0850177) (ReplayFast.packedGroup 6 0x4e13080139b2a004e25b8013854e004e7a08013801e004e72e801395aa004e01d8013806e004e01880138072004e07280138042004e009801b81d2006e6d0801b9c86006e173801b8c36006e258801b95ae006e745801b854a006e1b5801b8172006e268801b8776006e6e5801b8ab6006e09b801b81ba006e2ce801b8982006e013801b83f2006e1ec801b84be006e6c8801b895a006e25e801b83de006e023801b83da006e133801b803603d612e80f59a6e03d607a801080d72b7c035c80700d72b0c035c15d00d701ac04bc0cd012f0a2c04bc01306f901ae563806b95be01ae403806b801e01ae56a806b95ba01ae1b9806b907601ae564806b875e01ae04d806b880e01ae140806b867e01ae04b806b881a01ae20f806b80fe01ae560806b8ade01ae371806b80d6146205cc22701731dec05cc19f0ded01ae38a806b86fe01ae203806b86e601ae564806b854601ae140806b882e01ae286806b812e01ae3d8806b945601ae212806b8a9201ae13f806b80d6027204bc543012f0bdc04bc319012f098c04bc15100c102165648085800e02161588085810a0c82028cadf00a32b24028c00f00a32b54028cac300a3014404bc17d012f0dcc04bc0970173039405cc01301732b2c05ccac701732ad405cc37d0173033405cc7770173275405cc0c301730c6c05cc61b01730d7405cc34f017311745134097801e025e56a8097874e0e5a028cab500a3014404bc6b7158d014655a80519586014656380518eee014641d805187a2014613f82f0807f2b7401fc42b007f0d5c01fc49b007f2b7c01fcacb007f201c01fc6f9007f089401fc62f007f02e401fc161007f113401fc311007f28a401fca2b007f28fc01fc587007f137401fc2d3007f10d401f400f9586003e563800f80a2003e007809795ae025e04b811786fa045e13e81178216045e06681179596045e074811795be045e403811795ba045e00381179566045e1c081178186045e56581178856045e17b81178c7e045e2cf8692820f001c7b740dd9de603761df8ef0815715f456f401b81ca006e00d80ab9b4202ae67780aa81ab30f406ac0e9187d025e04b80d481b3001c56e40d595662b7a04bc17d012f0b3404bc18b012f2b7404bcac7012f03bc04bc42b012f0bdc04bc1510c5d00660be837c801f0064007c00f15b9013606e810c80670224064400f958e003e019800f8eee003e561800f87c6003a019c453006718bc019c2cd0067101c019400f958e003e026800f8726003a026cac3009b0144026cac7009b0df4026c04d012f025c007404d95860136028804d84ea013606c810a80672b0c019c05105cd00665598ade801f003c00cc01900672af40a24019801e00665618019874a00661b9801986c60066229801995ba00661b480198eee0066077801987ae00661e8801985e209fa007c17d001f114c007c357001f041c007cac1001f0b7c007c089001f0cd4007c019001f0b34007c069001f1adc007c0b3001f18ac007c62d001f0354007c427001f003c0de401995820066229801986ae0066044801985be006619a801995ba0066560801981120066026801985be0066229801986ae00662158019862a006617f8019803200ce019811788f2045e06a811795760d32083c3a9020f0c44083cadd020f10ac2a1400f88f2003a07ec00901fb16e407ec5cf01fb0dfc07ec34f01fb116456140df8dfe037e2b3851e81a727dc1d640cb8402032e10980cb84d2032e1a280cb99f2032e68780cb9a5a032e13080cb9b2a032e25880cb83fa032e26580cb887e032e6c880cb895a032e0ab80cb8d86032e72980cb84ca032e6cc80cb896a032e15280cb899a032e07980cb8512032e15380cb8976032e72b80cb8ab2032e00080cb9b96032e0cd80cb8b3a032e07e824e818f181456540bb9b4602ee3dc8da080e31764038c0710cf902de56480b78dd602de12a850c815b001c56e405595aa015616f805580aa02b61a5830a8157099c055c3d90be9026e126809b86e620ea04cc22501330b3404cc1950133064c04cc18f01332b0c04ccac90133045404cc5db0133033404cc53301330b3c1be4077821601de03b861a810b0e0c201407f84fe0322035c45300d72b5c035c18500d705fc035c38100d71dac035cabd00d70a8c035c0cb00d70414035c18d036d00ae563802b8eee00ae112802b8c5e00ae56a802b956600ae564802b875200ae371802b86c200ae2b7802b8d7200ae17b802b8a5a00ae28c802b823600ae015806b893a01ae1ae806b869e01ae56b806b85f201ae420806b80fe1bda015cac700570934015c0070057030c015c77700571094015c61f00570d84015c11b005710d4015cf5f00570894015c62f00572b54015c56f00572b24015c6e300573804015ce5d00572b0c015cf6f00573164015cd89005734dc015c59d005707a4015cd9900570a24015cf4100573414015c48100570dbc015c2b700570dec015c43b0057372c015c4ef0057131c015c4bb0057019c015cacb0057368c015c605005703b4015c4b50057084c015c20100571314015cd2b005710fc015c26100571334015cd9100573654015c55d005712cc015c4ad00571304015c4bd0057132c015c6c3005703cc015c1d100570004015ce85005701ac015c81d00570424015c1550057060c015c1a90057))) (q (q (ReplayFast.packedGroup 6 0x354008cc5900230144008cf410023003c008cad5002300dc008c2b7002310ec008c02b00231094008cac700233414008c09700230c44008ca290023053c008c59d0023187c008c4ef00230054008c36b00230094008c19d0023012c008c18b0023004402cc10d00b3380402cc35100b30f2402cc0cf00b334dc02ccdcb00b31984068401595ba0056561801580260056565801580a200565648015805600565638015812e0056514801580d600562128015880e00561b9801595be005601a801580720056018801580760056214801595ae00560168015869e005624e80158b0e005600a8059859201660c5805987ca01661a88059865e01660c18059810e01660d88058802b2b0c00ac013002b2b2c00acac9002b2b1c00ac097002b1ae400ac435002b28ac00acadf002b00d400ac039002b00c400ac03b002b10a400ac10b002b0e9c00ac28b002b0054033cac100cf0a8c033c6e300cf0d84033c10500cf0f54033c1bb00cf17f4129400d801a00ae17b802b812e2b1a006cadd001b041c006cf5f001b0adc006c43b001b0144006cac3001b2b7c006cd89001b2b24006c013001b2b2c006c323001b00d4006c039001b00c4006c03b001b10a4006cda3001b0354006cc59001b3d04006c00f001b3974006cad5001b1034006c425001b2b1c006cd05001b025c006ca29001b1ae4006ca2b001b187c006c435001b13bc006c06b001b00ac006c17d001b042c006c3a7001b0094006c00d00cf2b04033cad700cf3a34033c25700cf0ccc033c06700ef0d8403bc34f00ef04e403bc22500ef093403bc82b00ef046c03bc49d00ef0f6403bcd3700ef380403bc36f00ef0dec065406b95ba01ae564806b958601ae009806b959601ae01a806b807201ae018806b807601ae214806b801e01ae56a806b88a601ae222806b95ae01ae2c0806b804a01ae0d8806b85920f2a015cac30057004c015cacb00572b24015cac7005700d4015c039005700c4015c03b005710a4015c02b00d70054035c04b00d72b04035c36100d708bc035c25300d70f44035c2930a9100ae62c802b802600ae565802b864600ae561802b81aa00ae682802b840200ae563802b881a00ae56f802b9b1200ae564802b806a00ae01c802b806200ae01d802b885200ae6d1802b801e00ae56a802b80ee00ae086802b859200ae0c5802b87c600ae066802b9c0200ae1a8802b879200ae69b802b9b9600ae21f802b9b2200ae256802b897a00ae361802b805601ae560806b8dc601ae033806b87aa01ae0dc825280573804015cc5900572b0c015c0d5005709a4015c3450057004c015cacb00570c8c015c44900570144015cadd00573414015cd890057368c015c0210057132c015ce53005733e4015cd0f005734b4015c26500573664015c4b500570804015c26100573654015c4b100570a94015c4cd005703cc015c00f00573974015c28900570a9c015c4d100571574015c035005700e4015c031005700ec015c42900570434015c0cd00573d04015c10700573d7c015c2b7005710ec015c42500572b7c015cac900572b1c015c097005728a4015c61f005713bc015c59d005700dc015c06b005700ac05cc66b017300440f340979586025e00980979596025e01a80978072025e01880978076025e214809782a2025e1d480979582025e0258097874e025e086809782ba025e1f18097819a025e11e8097876e025e40e8097844a025e084818280d70374035cef300d73bc4035cac300d70434035c3c30779019e56380678ade17fa026c43b056d00be10e8ac68027004c56e4025874e00961b58ac6804309a4010c345004333e4010c2010043343c010cd2d004307f4010c261066d006e0fb801b89de006e7af843a80270144009c02100270094009c3af0027152c009c22500271524009c17d00272b0c009c0130037039c00dc00f00372b5400dc3a70037006c563402595860096009802581ce00960288025801e009656a8025844600965638025804a00be0be802f86e600be1d3801b80362b7a012cac7004b2b0c012c007004b0144012c20b004b088c012c021004b2b24012c013004b078c012c00f004b2b54012c83b004b0934012c025005f0c44017ca2b005f1ae4017c2f7005f02d4017c14f005f10d4017c425005f14dc017cadf005f0afc017c27f005f0cec017c063005f29041504025958e0096561802584160096111802580260096073802582a2009619680259582009613f802580960132010c80715bd006e564801b9582006e1b5801b8752006e2b7801b84aa006e371801b8522006e56b801b9452006e515801b805e006e246801b88a6006e1a7801b85d6006e51f801b893a006e2b8802480272b1c009cac900272b0c009c0510027003c009cad500272b7c009c80700270574009c0970027030c009c3170027004c00dc68500370e9c00dcac100370dac00dc3a900371b8c00dcad7003714b400dc6b90037019c00dc45300370d3c00dc3fb0665004e563801395ba004e56480139586004e035801395be004e403801382ba004e04b8013862e004e00380138186004e0288013829a004e77f8013820e004e7af8013856e004e21d80139b12004e62c801381aa004e1348013868a004e0788013881e004e67c80139a0a004e68780139a5a004e13280139b32004e14480138402) (ReplayFast.packedGroup 6 0x124025cad700971b1456f404995be012607e850a807b0a0401ec0610a1900c60cb817080570124015cac700572b0c015c02b0063062c018cac900631b74018c03d00631434018c2c500630334018c24d00630df4018c1eb00630bd4018c0310a3901265618049805601260c580499596012613f82bc80572b3c015c24d00570094015c351005705f4015cac900572b0c015c35500572b5c015c26f00572b1c015c02b009307ac173403d8446002a01dc5d30077196c565403984720b82005c00b15b900de1b983ea80172b3c005c00b006f2acc56f4035826a023200dc3ab00370d1400dccf90037343c00dce01003704a400dc56d00370d0c00dc3d9086d002e563800b959e002e005801b844a006e166801b9586006e56f801b8df2006e565801b803600d601a8037958200de5798126806b2b2401ac225006b0cb401ac52d006b0ccc01ac30f15a9006e561801b844a006e564801b8572006e563801b80da006e00d8035865a00d637180358a5a146a00dce0100372b3c00dcac90037089400dcadf00370aa400dcdcb00371be400dcda30037362400dc59d0037316400dcac300372b2c00dc0ed003709a400dc34500372b1c00dc2cd00370df400dcd050037158400dc5830037366400dc4b50037131400dc4cd003700f400dc00b003713b400dc07900370ae400dc06d0037020400dc289003712e400dc4bb0037092c00dc80b00370adc00dc2cb00370aec00dc40700373bfc00dc0070037041c00dc00d00372b0400dc57f0037397400dc55d0037087c00dc2730037006c01aca29006b0bdc01ac52d006b3d7c01ac491006b109401ac495006b147c01ac113006b108c01ac43b006b0fac01ac67d006b187c01ac605006b3d0401acd37006b2b5c01ace8b006b080401ac021006b13bc01ac43f006b132c01acd91006b12b401ac4bd006b1b0c01ac64d006b3bcc01ac203006b0d1c01ac97f006b2a1401ac1c9006b17dc37b401b9c02006e567801b9592006e112801b95be006e154801b9b96006e37c801b9b46006e6c4801b9586006e565801b8572006e036801b958e006e166801b8016006e560801b8afe006e56a801b8132006e003801b8b3e006e27a801b8846006e69b801b81da006e682801b98b2006e28d801b8dca006e08c801b8402006e21f801b9b22006e256801b897a006e361801b9cba006e2ce801b84d2006e1a2801b8ac2006e2c1801b9b32006e25a801b898a006e266801b8bb6006e340801b8042006e265801b9ca2006e734801b8102006e125801b950e006e54b801b9e72006e203801b8406006e144801b8972006e25d801b8aba006e276801b80f2006e15b801b9dfe006e083801b803600d67a08035892e00d602b80358cfa2b5a005c00b006b028401ac0a5006b2b3c01ac1c7006b089401ac06515bd002e01b800b959e002e112800b9592002e0058035813e00d6053803595be00d60328035956600d637c8035855200d60be8035858e00d65658035811a00d6117803587d200d601a8039807200ee560803b86c22b1a01acac9006b05f401ac22f006b14c401ac28b006b08ec01ac4910715002e567800b801600d65598ade80173414005cac700172b3c005cd89001700dc005ceff001700d4005cf6f00170374005c13700173804005c2250017092c005c2b900170b34005cac300173164005c1c700170fac005c2eb0017173c005cad700173a2c005c03b00170264005c05700170d54005c59f00170864005c1c1001734dc005c11900172b7c005c35700170a6c005c7ff001715ec005cad500173974005cacb0017372c005c681001703b4005c59d0017002c024cf5f07f100ee567803b959200ee166803b844a00ee15c803b838e00ee051803b858e00ee125803b958e00ee223803b811a00ee117803b86c200ee560803b807200ee565803b900e2b7a01cc20d0d7100de2038ace806b0364567402b959e00ae564802b8dba00ae1a8802b82fa00ae126802b802a00ae0158035806a00de16a8624806b103417b402b958200ae196802b862200ae2068542804b2b3c012c3730571005600a8025833200963888025881a009601a80258236009616d802589aa00961888025816e009656180259582009656f8025804a00ae56b802b80aa00ae4e9802b8d1600ae559802b80562b3a012c381004b00941aa40358a6600d618884d480631c54018c031006b0a6c56f4031958600c60cc8031802a00c6378803185b600c62968031836a00c60d18a80805714b40da402596fe2a0a00acac3002b2b7400ac007002b2b3c00ac28d0b5d004e20780c68023021c198400d801a00465598ade801f0f64119400d80a20036007800d95aa003601d800d806a0036018800d80720036561800d80260036565800d8852003656e800d95920036563800d801a004677f80118056004600a8011812e00461b98011880e004635c8011884a004620f801180d60046012801186d600465158011898600460c5801187ca00461f3801187c20046025801186a200460248011893a00460868011819a00460678011877a0046151801186a600461d98011817e004623c8204801b2b7c006c00d0023170c008cadd00230dfc008c37300233624008cac900232b0c008c01300232b2c008c10700233d7c008c035002300e4008c031002300ec008c4290023)) (q (ReplayFast.packedGroup 6 0x7e25e801f8d86007e023801f88760ada008c04b00232b3c008cadd00233624008c02b002334dc008cd0500230034008cad700230e04008c59f00230864008c11900233164008c21500233dbc008c03100230544008cac700233a2c008c05700231654008c2af00230064008c03b00230804008c43f00233644008ce010023372c008c59d002307a4008c45500233664008c4c7002312ec008c213002334ac008c44100233654008c4b700231314008c4cd00230124008cac300230144008c4c10023132c008c00b002318bc008ce5d00232b54008cf4100232b24008c32d00232b04008c50d00230454008c531002300f4008c3670023176c008c061002313d4008c22f00233bfc008c18300230e34008c0f90023074c008c075002301f4008c1b7002302ac008c17d002328bc008c859002300a4008c011003f01cc00fc3dd003f007c01ac553006b09c401acf5f006b12f401ac6c3006b011c01ac43b056d00a65678029959600a614d8029900e00a638b802981fe0de200cce010033372c00ccd370033167400cc1e900332b3c00ccd890033366400cc1190033084c00ccd2b0033110400ccd95003312dc00cc4c50033133400ccac30033316400cc0510033130400cc4cb0033115400cc4c7003312ec00cc0490033002c00cc62f00332b5400cce5d00330e0400ccac900330cb400ccac1003304b400cc1df00330ddc00cc1310033143400cc115003314c400cc03d0033044400cc3670033176c00cc061003308bc00ccf5f003305f400cc18300330e3400cc075003301f400cc01100332b2c00ccda10033017400cc80700330b4c00cca3100330d1400cc53b003333e400ccd0f0033349c00cc43f0033364400cc4ad003312f400cc6c300330064014c029006b024401ac093006b031401ac133006b02f401ac01f018100a677f80299e8200a62df8029808e00a621d82b680333bfc00ccf41003304fc00cc0dd0033011c0264011958600461d3801181b60046075801185e600461e7801186920046271808c801b012c006cac9001b2b1c006c32d001b2b04006c151001b00ac006c00b001b0034008c60700230ddc286400d80560036025800d959e003656e800d95920036563800d865a0036560800d8112003610a800d95860036006801182a200460188011801600460c180118c0e00460d580118352004628680118a6600462378011819a00461908011845e004600c8011959600460088029870200a602b8029855e00a6540802989f200a63178029838600a645a8029915600a645880298b0200a6118802988c200a6206802988be00a60a580298aa200a60368029859200a608e8029806a078200cc00b00332b3c00cc29b0033201c00cc7770033057400cc3af0033070c00cc2eb0033084400cc97d07e100461a78011958600460258011805600460a88011958e004619680119582004600580118c0e00462868011819a00460448011830600460d480118356004600c8011873a00461c9801188d600462768011821a00460be8011805200460778010803300ac00cc04b00332b1c00cc32d00332b0400cc1510033002c00cc183003306a400cc1ab0033056c00cc32b003303bc00cc029003101560db80558c2a015642c80558d8601562948055897a015605d84ac807b101c01e40518962014625980519b4201466c8805181da0146100843e809709fc025c4430097012c028c22300a30034028cac300a3062c028c02b00a309fc028c2d900a32b7c028c29500a30a5c028c1d500a304ec028cacb00a30544028c05100ab0d2402ac35700ab0d6c02acae100ab2b5402ac1cb00c50146561805183160146015805184fe014616c805180960146028805595ae015610c8055844601560a8805584e601562cf80558276015656580558166015624c8055815e0156045805580b201560e980558502015641580558c36015617a805580aa0196564806588ae2b0202cc05500b32b0402cc25515910156111805580560156025805582a20156059805584fe015624c8055815e01561f6805595f601560e2805581522b72028cac300a3062c028c22300a30544028c27300a30034028c29500a30a5c028c1d500a300ac028c13b00a32b2c028c27f00a30d3c028c0b300a31264028c49d00a300cc028c0af00a32b04028c08b00a3020c028c06f00a311cc028c3eb00a30dcc028c28100a303dc028c2ad0dc1012e111804b801a012e561804b8316012e015804b84fe012e16c804b95be012e14a804b852e012e0ea804b8276012e565804b82a2012e02b804b876a012e56b804b80f6012e1a0804b81622b1a024c55900931574024c29d1ca900c65618031809600c60248031959e00c65638031959200c60c5803185a200c60ea803180a200c6298803186ee00c602a8031950e00c65408031852600c6565803180620c0a02ac04900ab082c5674051809201465678051809601460c5805185a2014656480518ef60146565829280970124025c223159d012656e80498092012e564804b8096014656580518ef601461428051856201463fc8051810a0146180805182c6014654080518b3e01465638051832e0b4a025cac300970124025c373009705f4025c04b00a32b1c028c3a900a32b04028c3a700a303ac028c0db00a31744278404b95ae012e3628ade8093) (ReplayFast.packedGroup 6 0x12e2a1804b8856012e0a7804b8d72012e563804b9a0a012e56a804b888e012e21b804b86d6012e0ae804b9b46012e1de804b848e043a023cabb01a500f6567803d9dfe00f61b9803d85fa2b7a01dcacf0077003401dcab315bd00d65678035806a00ee5598ade806b380401ac21b006b372c01ac01f006b167401ac1e9006b115401acd89006b366401ac4c7006b12ec01ac241006b0e6401ac17f006b2b3c01ace8b006b15b401ac129006b134c01ac345006b0eb401ac00d006b2b0c01acc59006b27f401ac9ef006b0c4401ac0ed006b046401acadd006b009c01ac449006b33e401ac031006b0f6401acd2b006b0c4c01acd27006b365401ac43f006b12dc01acd91006b131401ac4b3006b133401ac4c1006b012401ac4cb006b157c01ac0f3006b3a0c01ac4e1006b150c01ac42b006b1ae401acac7006b341401acad5006b397401ac435006b2b7c01ac243006b040401ac235006b12f401ac807006b202c01ac6c3006b368c01ac42d006b074401ace4d006b066c01ace7f006b399413d402b857e00ae1f6829e805300a4015c035005700ac5674035805200d60bb803582fe00d61c38035827a00d60a18035861200d601a803b940200ee205803b950600ee56a803b862200ee56e803b8856135201ac293006b0a0c01ac05f158500c66828d0e80532b24014c387005304f4014c14300530c24014c1e100530e34014c17d00530334014cac300530df4014c2f5005300a400acac7002b1b7400ac24d0029007e09e801f8286007e184801f9a6e007e1c3801f9592007e014801f849a007e561801f8056007e0f0801f871a007e0be801f819a007e563801f8dba007e1be801f85ea007e00f81ea805705fc015c02b00631a5c018cab315bd00ae0038adc80532b3c014c27f00532b0c014c18b0955005628e8015802a108a00fc0150a3900666878d2c8023060c008c0230191003656f800d9ede0036015800d806200360a8800d8096003656e800d958e0036682800d842a0036006801195ae0046745801180ae004610c80118702004615780118b3e004600c8011959e004656480118022007e159801f8156007e01d801f9c02007e6e5801f9a6e007e2ce801f83d2007e22a801f9b12007e6cc801f898e007e25d801f8232007e109801f9a56007e220801f9b2a007e25b801f898a007e266801f8092007e005801f8c5e007e56a801f8202007e62c801f8052007e2bd801f8382007e27a801f803e00d601280358a9600d604a80358df200d606f80359dfe00d640580359b4600d62c4803583e200d67af83f880532b0c014cadd00530034014ce8b0053012c014ce01005300c4014cdcb005300ac014cd3700531674014c1e900533624014cd9900533414014cad700530e04014c59f00530864014c1190053084c014cd2b00531104014cd95005312dc014c4c500531334014cc5900530144014c4c10053132c014c0f30053015c014c1510053002c014c62f00533974014cad500532b24014c21500530044014c321005319b4014ce51005339a4014ce8500531384014cf6f00532b1c014c2af00530064014c2b3005302ac014c03b00530804014c43f00533644014c4550053131c014c4bb00530124014c00100533d04014c32d0053165c014c6d50053368c014c533005312b4014c125005312f4014c4eb00531b0c014c1e700530a3c014c15300533a04014c159005300a401ac3af006b3bfc01ac1fb006b3d7c34d402995ba00a6006802995ae00a602b802982a200a60258029801600a631780299cba00a674580299c0200a601880299b9600a601580299a6e00a62ce802983d200a66c480299b3200a66828029870200a62cf8029843200a608c8029842600a66958029888200a66ca8029896e00a62628029899a00a6561802998b200a60288029898200a6265802981e600a656a8029959200a610a8029802200a619080298cda00a672880299cd200a6742802989c200a622a8029898e00a625d8029809200a600080299ede00a656380298b2a00a61578029803200a601d8029840200a621f80299b2200a62cb80299b4600a62568029897a00a63618029865a00a636a80298a6600a6092802989d600a60f3802982a600a614780299d0200a60ac8029952e00a679c80299ebe0fe200fcac7003f012c00fcac3003f2b7400fce01003f00c400fcdcb003f00ac00fcd37003f167400fc1e9003f362400fcd99003f341400fc00d003f2b5c00fc381003f167c00fc219003f046400fc213003f34ac00fc441003f365400fc4b7003f131400fc4cd003f316400fc051003f130400fc4cb003f03cc00fc057003f054400fc00b003f18bc00fce5d003f2b5400fcac9003f085400fc011003f0c8400fc66d003f394400fce69003f3a1400fcf6f003f3a2c00fc595003f0abc00fc019003f0acc00fc0ab003f00ec00fc201003f10fc00fcd91003f115400fc4c7003f12ec00fc049003f000400fc57b003f070400fc4f5003f28bc00fc859003f007c014ca97005314a4014c70d00531c4c014c53300530de4014c92100533bfc014cf5f005301541fc401f95aa007e72e801f98b2007e134801f868a007e700801f83d2007e22a801f9b32007e263801f8976007e024801f9e82007e2a4801f875e007e115801f9dfe007e639801f804e007e7af801f8486)))) (q (q (ReplayFast.packedGroup 6 0x662b080198cf600666cc8019896a006625b80199b4600666ca8019881e0066220801999f20062005c223001500265678009849a0092002cadd000b0014004c00700132b3c004c28d00130a4c1934005806600165678005800a00265598ade800b007c002cad7000b0024002c03d000b114c002c033000b3804002c0050063372c018cd3700631674018c1e900631154018cadd00632b3c018cd8900633664018c4c7006312ec018c1290063134c018c34500633164018cac3006303b4018c0270063083c018c08f006300c401acd2d006b0c4c01acd95006b12dc01ac4c5006b133401ac049006b2b2401ac00d006b28a401ac311006b3a3401ac143006b04bc01ac0ab006b150c01ac34f006b2b1c01acd05006b013401acadf006b002c01ac6b9006b109401ac49d006b290401ac435006b004c01ac587006b0c1c01ac2fb006b05a401ac967006b201c01ace77006b3bfc01a403d806600f6567803d801a00f61c1803d803e00f656b803d828600f6097803d95be00f6520803d950a00f601e804782fa011e1b98047943a011e35c804785d6011e21a8574807b0e0c01ec033007b2b7c01eca41007b2a1401eca25057100ce13f8033857a01a2002c00500672b3c019c033007b00f41494005800a011e00680479496011e09780478286011e56f80478ffe011e023804b809e0c72023c005008f050c023c12f008f007c023cad7008f2b7c023c7ff008f2b0c023c00d008f1ae4023c435008f0574023c1670d0d0016002804795662b7a002c005008f05f4023cacf008f00f41494005803e001656b8005800a011e0bc8047819a011e023804b959e012e019804b89da012e56f804b873a012e55884f0808f2acc56f40159586005617a83dc80132b74004c0470013012c004c05500130a4c004c009002b09fc16b400980aa00260048015959200561c18015803e005656b8015800a005602880158c4200565638015802a015e56a80578ade015e2c9805787b62b0202acacf00ab015402bcab315bd01565678055849a01565648055803e015656b8055804a01561a88055958601560be805585ce015617a801480a32aec028c9f91509012e111800a808f290456f40098012011e149804785060b5a014c04d1591007e564801f8096007e014801f959e007e00f8047809a011e023805194822b7a026cf6f009b3d04026c04d00a30034028c31100a328a4028cadd00a33d7c028cadf00a31354028c2b700a31094135404d95662b7a025c02900972b3c025c00715b900de5678037869200de56f8037893a00de2a6803780de00da019c18b1585007e00f8033809a00ce1498033959e00ce0038adc803f012c00fc01f00670134019c2930065012e026804b8096014656782928097012c028c39115bd013600f804d809a01460288055959e01560198055809601561c88ade80672b3c019c00b0067015c019cac9006727dc019c2ef00670d3c019c0b300672804019c13d0067050c019c30900670154019c17d00670674019c0331581015e4fb805785de015e0058057869e015e24e8057916a015e5008057959e015e09e80578286015e184805780ae01660be805983c201660bf805982da01665988059959201660ce80599582016634f8059835601660d4805995be01661088059956601661838059801a016621a86b880af2b3c02bc00b00af2b2402ac9f700ab0bbc02ac34f00ab126402ac40d00ab22c402ac8ab00ab280402acac300ab04f402ac14300ab0c2402ac00500ab015402bcac100af067402bc25500af0dcc02bc3e900af186c02bc32900af0bd402bc18300af0d9c0814055958601560938055874e01562bf805585ea0156579805581b60156075805588d601561e0805580e201562e8805585d201564cc805586ea0156188800c80a32b0c028c05f04fd0136026805195ba01460038ace809b2b0c026c05f050500f6567803d86da0b6201dc08b0301007e56e801f803e00ee01d803d851a00f60038ace8077007c01dcac3007716bc01dc00715b900d66d181f0803f007c014c27f00530a4c014c2f11585007e564801f9c02007e01d801f9b12007e00f8029825200a62698029868a00a65678029806a00a662c8029958600a60768029804e00a61078029811e00a601880299a5a00a622080299b2a00a6014803d8b3a00f6693803d887e00f66c8803d896600f6025803d807a01366e5804d89820136265804d95ba013633d804d9b36013622a804d896e0136153804d89760136152804d899a0136024804d86220136745804d8ada013609e804d82860136184804d825e0136055804d95be01361c8804d85de01362a1804d884a013620f804d80160136563804d9a0a013615f804d80560136121804d8046013625e804d840a0136361804d81160136171804d83c201361b98efe80972acc56f403d959e00f6561803d807600f601e804b9c02012e00f804b8252012e269804b868a012e62c804b81da012e013804b841e012e047804b8cf6012e018804b9a5a012e220804b9b36012e22a804b9b12012e6ca804b896e012e153804b8976012e2ce804b9a4e012e21f804b9b22012e259804b854a012e266804b8092012e56e804b9452012e188804b9d16012e2b6804b827a012e0a1804b8612012e097804b8156012e002804b8b52012e08c804b87b2) (q (ReplayFast.packedGroup 6 0x84011c20100471314011c1f90047132c011c43f00470124011c0f300473644011c001004712b4011c4bd00471b0c011c1d100471934011ce8500473bc4011cef300471384011c97d004708a4011c02700470f64011c4390047096c011c267004711ec011c15300473a04011c15900471364011c28f0047016c011c5850859005e565801786b2005e3868016803f0e0400fcac9003f2b1c01f4015958e0056006801586220a7a007cad7001f0024007c01d001f3804007c025001f002c007ceff001f001c007c381001f0034007cac9001f28a4007ce8b001f2b1c007cd89001f0c44007cac3001f2034007c807001f1ffc007c80b001f2b2c007cda3001f372c007c04d001f1354007c44f001f1674007c30f001f14b4007c425001f2b54007ce5d001f004c007c101001f0dac007c015001f008c007c1a9001f2bec007c6bd001f0934007ca01001f0f8c007c035001f2a14007c02f001d005656b80158012005600e80159c02005600680159b1200561448015900e00566d180158ffe00566e580158972005625d80158b3a00565648015945200560128015958e0056003801586220056565801589aa005621280158026005662c801595860056076801584d200561a28015889200562c180159b32005625a8015898a005626680158092005669580159a0a0056100801584c200566ca801589620056260801589960056187801595aa00560808015809a00564058015901a005600580159dfe00561c08015945600567458015802a007e126801f903a007e69b801f887e007e6c8801f895a007e25e801f8d86007e326801f9de6007e055801f87fa007e04580f6802b2b2400acad7002b009400acac7002b002400ac00d002b001c00acac3002b201c00acacb002b0c3c00acad5002b040400aca29002b0c4400ac4d5002b109400ac013002b397400ac52d002b1ffc00ac59d002b013400acdcb002b368c00ac80b002b203400ac01d002b380400aceff002b3a2c00acd89002b0f8c00ac035002b00bc00ac00f002b0eb400ac161003d003e144800f8972003e25d800f98b2003e561800f81da003e134800f868a003e224800f8b06003e6cc800f896a003e262800f899a003e024800f9592003e1b5800f9a0a003e51f800f8406003e0e0800f81be003e2c4800f83e2003e00780159a6e005600a8422803f009400fc009003f2b5c00fc007003f003400fcac3003f201c00fcacb003f14b400fcac9003f0f8c00fcac7003f0c3c00fcad5003f00d400fc02f003f007400fce01003f362400fc289003f368c00fc7ff003f372c00fc4b9003f12ec00fc59d003f28a400fc311003f135400fc425003f004c00fcc59003f03b400fc269003f0d1400fc449003f160c00fcd99003f12d400fc4c5003f133400fc049003f040400fc04d003f202c00fc80d003f002c00fceff003f0e0400fca2b003f341400fce8b003f280400fc6f7003f34dc00fc183003f037c00fc08b003f162400fc38d003f07c400fcef1003f3bcc00fc0ab003f25fc1d8401d9586007600e801f87a2007e178827e803b01a400ecac3003b001c00ec00d003b2b2400ecac7003b0c4400ec641003b2b5400ec36b003b0e9c00ec483003b10d400ec543003b109400ec0b5003b002c00eca2b003b09fc00ec121003b199c00ec01d003f0bbc00fca01005500761c0801d87220076334801e80132b5c004c00700130e04004c00d00132b24004c3110013101c004c37300130114004c19d00132b04004c009003b02d400ec483003b10d400ec01d0063026c018c00d00632b24018ca2900632b1c018c27f006301fc018c33f00631e7c018c0690063199c16e401d958600761e8801d84fe0bc2004cd0500130034004cac9001328a4004c00700132b5c004c04500130464004c21300130e04004c37300130674004c40700133a2c004c02500133624004c28900130c44004cc5900132b0c004ce0100131524004c009003b0bf400ec249003b34dc00ecdcb003b2b2c00ecda3003b19ec00ec59d003b001400ec0ed003b12e400ecd99003b080400ec021003b12ec00ec4b5003b10fc00ec4cb003b131400ecd91003b133400ec4ad003b012400ec0f3003b12f400ec001003b1b0c00ec1d1003b3a1400ec4e1003b0c3c00ec543003b013400ec0b5003b2b5400ece5d003b00c400ec445003b160400ec1db003b0074019c1c10067079c019c68103b900c656b803191aa00c65648031800e00c61c0803186e600c60ce8031958200c6006803181c200c60088031804600c60458031806600c60a380319242268a012c03b004b2b24012c02500632b0c018c031007b05f401ec00b007b003401ec311007b2b1c01ec777007b275401ec707007b2b0401ecadf007b150c01ec3a7007b124c01ec489007b010c01ec1f3007b09bc01ec217007b09e401ec607007b15cc513403b801a00ee56e803b862200ee56a803b8856150a01acac3006b033401ac7a1006b07ac1be4031806200d635b8ac68063002c018cac300632b1c018c777006320ec018c3d1006100ce1b9803387fa00ce4b7803a804b2b0c012cac7004b1ddc012c02500670f5c019c3d1006709fc178403184fe048200fc5a71595003e134800f868a003e67c800f9a1e003e224800f9a56003e09b800f81ba003e013800e801b003400fc00715b9) (ReplayFast.packedGroup 5 0x131c00acda3002b34dc00ace8d002b002400ac4c5002b12ec00ac021002b07bc00ac6c3002b133400ac55b002b03cc00ac1d1002b393400ac001002b3a1400ace65002b138400ace81002b056400ac28f002b066c00ac3d9002b009c00acc73002b31c400ac16f002b08dc00ac39d002b2b8c00ac63d002b038c00ac85b002b00e42924011880e0046564801188a600465638011864200460db801185460046082801186c2004620b8011958200461378606801f09fc007c00d001f2b24007cadd001f001c007c37f001f0dcc007c407001f114c007c311001f038423e400795ba001e0038ade8013372c004c59d0dd9001e56b8007801a001e18880079586001e007800782ba001e00a8007800e00266d1800984da3682003c025000f001c004c02900130094004cad700130024008c01d00232b1c008c00f00231524008cac300230574008c01500230b94008cd370023092c008c76b00230aec008ce010023002c008ceff0023001c008c38100230034008cac9002328ac008ca2900233414008ce8b00233624008c28900230c44008cc590023007c008cdcb00230f14008c5a90023290c008c59d0023134c008c11900230584008c1e900230d14008c053002300dc008cd9900230064008c2a500230a9c008c4d100231334008c0490023005c008c4d5002302d4008c48300230e9c008c40500231094008c2bf0023004400dc245003708fc00dc58700372bec00dc1d90081005e7008017878a005e2698017868a005e00c8017854a005e26680178232005e56480179596005e00b801b8c46006e3bd801b878e006e518801b9466006e2ed801b8382006e12c801b8676006e3fb801b8036008e09184ea803f009400fcad7003f002400fc01d003f2b1c00fc00f003f152400fcac3003f0b9400fcd37003f092c00fc76b003f0b2c00fc2bb003f380400fceff003f0e0400fc00d003f2b2400fca2b003f28a400fc107003f341400fce8b003f3d0400fcd89003f0a2400fcc59003f12e400fc4bb003f008c00fcacb003f007c015c05d0057103c015c3450057084c015ccf900570064015cd0f00571314015cd2d00571334015c44100570124015cd95005712c4015c4c10057132c015c01700571934015c6c3005712f4015c4ad00573644015c43f0057349c2ce40179596005e56480179de2005e77980178156005e4bf801786b2005e3bf8017802e00ae386802b89b600ae308837080473624011c289004712e4011c4bb004728ac011cf5f00470c44011c0ed00471354011c26900470c3c011c42500470d14011cad500473974011c59d0047004c011c61f00471124011c0190047))) (q (q (ReplayFast.packedGroup 4 0x6268800187a200060fc80018092000608f80019c0200061a880018996000669b800181e6000600480018002000e36180039ca6000e0e880039d0a000e30a80038282000e00180178452005e2e88017804e005e1ec80178336005e0a980178cd6005e7408017835e005e15a801787de005e0eb833c802b004400ac80715bd00460128011800e00462298011869e0046564801195ba00460058011893200462258011816600465618011907600462a48011849a0046105801184fe0272007c373001f101c007cac7001f0044007c27f001f003c00ac06901f500460088015959600561b980158dbe2b7a008c00d00233624008cac9002328a4008c4070023001c008c02500232b74008c6c900231674008cd0500232b1c008c0130023084c008c58300233664008cd2b0023114c008c4f900231034008c62f00233974008cad500230d3c008c49d002300b4008c37f00230dcc008ca2b002302b4008c28900233164008cac300230014008c0ed00232b7c008c04d0023004400ac269002b080400ac6b9002b25bc00ac587002b248400ac66d002b0d1400ac261002b10d400ac37b002b150400ac0d7002b0f7c00accf9002b365400acdcb002b201c00ac80b002b203400ace01002b0d4400ac8d5002b239400ac8d3002b343c00ac4b7002b) (ReplayFast.packedGroup 3 0x2b7a001c60d1585000600680019b1200065648001945200060128001800e00060078001869e000656e80018016000622580018b3a00066828001958e00060098001842600062c180019b320006695800188a600061b480019cba000656a8001893a000677f8001815a00067b780019ebe000651580019e82000614480018622000662c80019586000600a8001959600066d18001800a0006076800195be00060268001829e000625a800184d2000610080018d7200062c38001856e00061538001868a00061308001886a000621d800199f200066ca800186f600066878001896200066e58001854a000600880018982)) (q (ReplayFast.packedGroup 2 0x4001c17d00070fac001c60f0007002c001c45300071274001c44b000728ac001ca290007000c002cadf000b1ae4002c587000b1a3435f400382fa000e27880038726000e1a780038c1e000e22980038016000e24c8003881a000e1b4800395aa000e40e80038666000e5608003800600165658005900e) (ReplayFast.packedGroup 1 0xac300030004001c003000b16bc13f4003959e0006000800395662b7a000c00f00032b24000c02500030034000cadd0003001c000c34f0003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000000000000110000000100000140020002010000000910210000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000000000000110000000100000140020002010000000910210000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000000000000110000000100000140020002010000000910210000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [40, 45, 52, 56, 59, 88, 97, 113, 126, 128, 152, 184, 188, 248, 253] 0x2100000000000000110000000100000140020002010000000910210000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 44 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 43) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 43 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 63 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 76 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
