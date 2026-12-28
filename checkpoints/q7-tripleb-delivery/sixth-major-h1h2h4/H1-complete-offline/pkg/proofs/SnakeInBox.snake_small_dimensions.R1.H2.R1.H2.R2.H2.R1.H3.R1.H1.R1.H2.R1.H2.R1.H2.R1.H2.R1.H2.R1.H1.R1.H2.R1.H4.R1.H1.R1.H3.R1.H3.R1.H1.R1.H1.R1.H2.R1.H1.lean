import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021fc3d83f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x12620c09803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc29833) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023846f8dd)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2d44a835) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ca354668c5)) (.fork (leaf 0x10216d) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023c4768b1)) (.fork (leaf 0x14227c4c821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762d4598a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1722644a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xb4561234)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1ac3182b) (leaf 0x121812))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646a899)) (.fork (leaf 0x13623445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d234464889)) (.fork (leaf 0x1021c436851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16629c51883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16224446889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023f44087d)) (.fork (leaf 0x10d1b3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12c828))) (.fork (.fork (leaf 0xb214424809) (leaf 0x4f01e)) (.fork (leaf 0x1622bc5588f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbd5732e4)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4d897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x18628c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c234466851)) (.fork (leaf 0x1e61ec39833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ce394718c3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac2782f) (leaf 0x124898))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021e43a859) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x104147) (leaf 0x2023e460881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb8569236)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x122894))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19a2744688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc48831) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762b45588b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3a4728a5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1378be))) (.fork (.fork (leaf 0x10615d) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a23346588d)) (.fork (leaf 0xea1cc31853) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a625449883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722d44a835) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1021f43d86d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x79072)) (.fork (leaf 0x1de2c45782f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422744d895) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xc157b2f4)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d21c434867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc31833) (leaf 0x12781e))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2744c895) (leaf 0x13583a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2cc53897) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1822844e899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x13e2444788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xde19c27847)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235462895)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023fc778df)) (.fork (leaf 0x17a2b45288d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22e44c889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xb6565234)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19631c61883)) (.fork (leaf 0xf61ac3182b) (leaf 0xce595242))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be3746d89b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb615429843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc54831) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635469853)) (.fork (leaf 0xf21d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b63346588b)) (.fork (leaf 0xf61dc3a873) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a22c448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2d459835) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be3646b897)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x6a054)) (.fork (leaf 0x1de2fc588af) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de39c63867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xbf57723a)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045e8b1)) (.fork (leaf 0xda1ac3182b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239464869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c64859)) (.fork (leaf 0x15226444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a232462889)) (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e638c69873)) (.fork (leaf 0x14e29451883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x85)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a844))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xba56d236)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844f89d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2744888d) (leaf 0x131832))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622b448831) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c69893)) (.fork (leaf 0xf21dc39837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x105145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5582b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1422644b889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb255d2b8)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3746688d)) (.fork (leaf 0xf61dc39833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17a2d44a835) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021f43683d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17a2844e81d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc357f23c)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21a433849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x18620c21803)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61dc39833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722dc59897) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ca33462845)) (.fork (leaf 0xe21bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f891) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622b44682d) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1722844c889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb5563234)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19631461883)) (.fork (leaf 0xf61bc3582b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23646a899)) (.fork (leaf 0x15623c45883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x16e27c4b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021c434831) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba3546685d)) (.fork (leaf 0x16228448889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d459895) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5b036)) (.fork (leaf 0x1622bc5382f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11d80a)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045f8a1)) (.fork (leaf 0xde1b435863) (leaf 0x120890))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23646b859)) (.fork (leaf 0x15224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e234466851)) (.fork (leaf 0x1e61cc31833) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ce39471863)) (.fork (leaf 0x10f195) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844e821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11018f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x20238440861)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e434839) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x20238460881)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b62744d893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb956b236)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de39c5786f)) (.fork (leaf 0x14227c4e891) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be36c6985b)) (.fork (leaf 0x19a2344580d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c4568a9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0x102145) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762bc558a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x110197) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb155b2b4)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e61d439853) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a625c49883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021f43a86d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17a2744d81d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11e88c)) (leaf 0x10e1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf21a433829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c54869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c6a899)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a233464851)) (.fork (leaf 0xf61cc29833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2cc4b837) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac3382f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422744c821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15e27c4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3646a855)) (.fork (leaf 0x108177) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2b44682d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2744d893) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11b806)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c632c61883)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6589b)) (.fork (leaf 0x19a2444688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1422741081d)) (.fork (leaf 0x1822c457831) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d439835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2b45588b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1d239c728e3)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba344668cb)) (.fork (leaf 0xf61d439853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13625449883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2e45a835) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x10317b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x73066)) (.fork (leaf 0x1de2c45788f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xc05792f0)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045c8a1)) (.fork (leaf 0xf61b43582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23646b859)) (.fork (leaf 0x1922a444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a2540e815)) (.fork (leaf 0x1822c4578ad) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2644b893) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d232462889)) (.fork (leaf 0x1021c437831) (leaf 0x12581a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e634c59873)) (.fork (leaf 0x16629451883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a224447889) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x87)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1de39c718c7)) (.fork (leaf 0x1762744d81b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbc5712e0)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1b43582d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844f899) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b634c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105603262))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x109145) (leaf 0x110a1f)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22644b889) (leaf 0x138840))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb355f2bc)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc31853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x104159) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16a2944a835) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2744a81d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xc3d802fe)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x14620c11803)) (.fork (leaf 0x15e29c4782f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61dc39853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722dc598a7) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1aa33462845)) (.fork (leaf 0x10616d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19a2b44680d) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762d459893) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea35469895)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12a824))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2c45682d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22644a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb4d62234)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18e31461883)) (.fork (leaf 0xf61bc3584b) (leaf 0x121892))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235464859)) (.fork (leaf 0x15623445883) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc56831) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762726c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d236464889)) (.fork (leaf 0x1021c434851) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c629c51883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc4087f)) (.fork (leaf 0x10f1b3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c69897)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x5602c)) (.fork (leaf 0x17e2c4578a7) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c71867)) (.fork (leaf 0x17627c4d88b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xbdd742e6)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045f8b9)) (.fork (leaf 0x1d21a433829) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17e2844f897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23646b899)) (.fork (leaf 0x13224444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e234466891)) (.fork (leaf 0x1e61cc31853) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15229c52889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ce394718a3)) (.fork (leaf 0x10e195) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x16e29c4b837) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a232463889)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14227448821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762dc59833) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e434859) (leaf 0x12b826))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c460881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1762744d893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb8d6a236)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa334628c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be36c698cb)) (.fork (leaf 0x19a2b44688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c457831) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d42a835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1762b45582b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10d197) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3346588d)) (.fork (leaf 0x1e61d439863) (leaf 0x12681c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16625c49883) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2d452895) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be35c63897)) (.fork (leaf 0x1021f43d83d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17a2744d895) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11e80c)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a433849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c64869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15222414809)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x12789e))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x202384688a1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ee2dc59897) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844e899) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15e2444788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62d459893) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x106a0b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1da2f45688d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c718c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x139842))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xb6d66234)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a632c61883)) (.fork (leaf 0xf61ac2582b) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c457891) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762bc568ab) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a2334658c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12e25449883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2e45a895) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x102a03) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x72064)) (.fork (leaf 0x17e2c45782f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xbfd782ee)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023045c8b1)) (.fork (leaf 0xf61b43584b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239454869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23646b899)) (.fork (leaf 0x19226444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba1540e815)) (.fork (leaf 0x1622bc568a9) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a452889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e639c718c3)) (.fork (leaf 0x16e2644b893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b232462889)) (.fork (leaf 0x108a0f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e638c59873)) (.fork (leaf 0x15629451883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16224447889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf61cc35863)) (.fork (leaf 0x1762cc51833) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xbbd702de)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21b43582d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2b44888d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x101153) (leaf 0x1622b41882d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e635c69853)) (.fork (leaf 0xf21dc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x107145) (leaf 0x10ea1b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea394628a5)) (.fork (leaf 0x1722644b889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2b452825) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ea2f45a835) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13a2544681d) (leaf 0x13c848))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc357f2fc)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a433829) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x1de2fc5788f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa25449815) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c48821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10f18d) (leaf 0x107607262))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x20230440841)) (.fork (leaf 0x1762d459833) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ee1dc33837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2c45682d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b22844c889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb5d64234)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a631461883)) (.fork (leaf 0xde1ac2582b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b23544c859)) (.fork (leaf 0x19623c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x104151) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635469893)) (.fork (leaf 0xf21d439855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1722dc5a899) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a228448889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc3585b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x6704e)) (.fork (leaf 0x17e2c45788f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x11d88a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045e8b9)) (.fork (leaf 0xf61bc3686b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe214427849) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233448851)) (.fork (leaf 0x1e61cc29833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722a453889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6394718c3)) (.fork (leaf 0x115195) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d232463889)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e821) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12223c46889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e42c839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1762744d88b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb9d6c236)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19a31461845)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4778e9)) (.fork (leaf 0x1822844f89d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be36c6589b)) (.fork (leaf 0x15a2744888d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b454831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21dc39867) (leaf 0x1298a2))) (.fork (.fork (leaf 0x103145) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762bc5588b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13225c4a889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb1d5c2b6)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3346288d)) (.fork (leaf 0xf61dc39853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x16626c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2d452835) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ee35c63897)) (.fork (leaf 0x1021f43685d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc2d7e23c)) (leaf 0x1161bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21e434867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c6a859)) (.fork (leaf 0x18624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234466891)) (.fork (leaf 0x1e61ec39853) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2bc53827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2744a815) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c63847)) (.fork (leaf 0xfe1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15e27c4788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762dc59893) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b23544a855)) (.fork (leaf 0x1021e43b839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2f45682d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17627c4e89b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb7d68236)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x122814))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3345686d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c457891) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1762b4558a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13783e))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da344668cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16625449883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3646b897)) (.fork (leaf 0x104a07) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7506a)) (.fork (leaf 0x1622bc4782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xc0d7a2f2)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x202304588a1)) (.fork (leaf 0xde1ac3184b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c4c859)) (.fork (leaf 0x11e23445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe214427811) (leaf 0xea1541a815)) (.fork (leaf 0x1622bc56891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x128820))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b234464889)) (.fork (leaf 0x1021c436869) (leaf 0x12589a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6685d)) (.fork (leaf 0x14224446889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x4e01c)) (.fork (leaf 0x1622bc558a7) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1de39c71867)) (.fork (leaf 0x17627c4d893) (leaf 0x125643274))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xbcd722e2)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x123816))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844f899) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2d459893) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0xeadce252))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17a2c45688d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422644a889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11a804)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61dc39863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x116a2b)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2d452835) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11620c05803)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744681d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc4581300)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0xc0768ae1012e07640ee8aef15e22b8c56f81cb09ce2d6c3f186ab12ba25dc2ed87cb1292181c3e680a1115e22d444c80a501ca2ba45728ae703aa02bc3ad80b3016203ac36986db145e1ba42578433093a112c261884913d5072e56f895d15c6072c56f87e30d56072436a80b515ce0f042ed8607014a03ac0678af1109206a447d88b51132066c5748ae5095e079424f40cf819e034c43d41eb8e82199a0efc4af093d077601b8039038a2b8a0eccadf15c22b9c1dd83c112ba22c40eb41ab952e06a40d580a701d5075e2ed8948819f029c06741d595c61c6c33486da83a31c743908afc82133dd40848f76839f1d743ac80e4839b2b7c3f185cf0c09072e5138aea828f051c42741c995c61b4c5c586d0819f033c07541c595be1f8c0d741c1908229dc4df419183222ba20ddc8050f9906e645e80e4836f2b9c0da8b49061506d61878ae6836719ec5754097812e2b920d8c49d15e106be56f895d0bb618120d5c8f9019623fa0d4c901174223fa0d3c99b133a03920d0c60915bd067e1ea84c1093106764b6897315f9066e2618ae4832f24240cb419986660cd40704191832223640cbc90d01d506563068ade83271a244ce866683232ba446a80cf11b1063e198832f01c1063644c894883173e5c7d3411f823e375a0c4c11f1ba905ee08f8dd282f3047c6e84177823e373a073c0e719d905d60738cea82e7039c674417181ce339a0b7c0e719c9043e0878cde82db043c66e416b821e336a0b4c10f19b1059e0878cd6822304446604165822232fa0b1c111197905860888cba82b7044465c4159825a31620abc12d18ad05560968c5482a304b4629414d811230da093c127184d052e0938c24825304a460c41318252305a08acc09026204545fd414982622fda0a3cadb059904de56b82b2826b2a5c52f413395d620f44fe89c2825f20f44fe8864825703bc2c288a70af1049607f8ae0824737b44278dee823f372c0008dcc822730bc618808d8b1e02345744111996a03cc65b410f99a63354348410d99862ccc66240e799c203dc671408b9912039c645400b8016326c6448c8b01e2002c090812d1936022c6248c5918d6002c64e8c8118e503c662e8b2b18bd022e6458c89187e2c8c620400b8266022c0968c5b024231340958c3d024e30b4078810f0222044c08f810d00163e947d18bbc8017002c5e5410d821a2f6208fc12317c5044e08f8bf08223044c600410f821e3042078c125183d022e09681210112049c0948c6f18e2317462f8c591892312c61f8c411872309c60c80f1022a04445fc8bfb17ea2fa40458be681e330246018c0501e204ba099cc8518e504c60988be501da2f9a098c11117d104be30c8ae0825b313c07a8c50824302240958c3a811304b40978121022a04446058c0d180a2fe45fd8bf517d202245f3412f8252306a096c127185104ae0958129024a3072095c127185504a660980031829049e61080ef184504960878121181d043e089810f17fd044e08f811317dd047e091811f17c1048e09181251f463e845dd412580162f22091c10d17ad0486087811517f9043e089810f17d9044e08f811317bd047e08f81211f423e7c5dc412180162f1a08fc10d17a90456087811117d5043e089810f17b9044e08981151f3e3e745db411580162f12089c10d17a504460878bdb0222044c7cd8f991765044e0058bc0822304345e7410f821e04447ce8f9b176904460058bc2821f2f44086cadb1799002e56b8bbe801300245b1800a821700245b0800a821300245af800a820f00245ae800a81fb00245aa800a800f00245a3800a800b0014586800681ef0014585800681eb0014584800680070014583800680030004582800281e70004581800281df0004580800281db000457f800281d72b7456c8af881d32b6c56b8af681cb2b6456e8af481c32b5c56d8af281bf2b2c00540dd956a002a06dca45001503664c5800a81af218c00340d590c2001a069c85f000d034642e8006819f216c00340cd90b2001a065c855000d03264298006818f214400340c59056000a061c827000503064128002817f207c00540b98d46001a05bc69f000d02d634d80068167199400140b18cc2000a057c65d000502ae32d80028153196400140a78b86001a052c5bf000d028e2dc8006814315bc001409f8ad6000a04ec569000d026e2b380068133158c00340918abe001a047c55d000d022e29080028113147c0014087800e14740024083800e146c0024081800e1464002407d800e145c002407b800e14540024079800e144c00240778006144400040758006143c000407180061434000406f8006142c000406d80061424000406b8006141c000406989ae0022033c461001101961e6800880c70f240044061878a002202fc2e10009017616b800480af0b54002405585360002028c2990001013e149800880930a3c004404582d20012021c12f000101060968000807f04ac000403d8156001201dc0a7000900d6052800480630284002402f813a0012016c09b000900ae04c8004805301a4002402780be0012012c05d0009008e0158000804300a4000401f804e000200ec0250001006e0028023000d00660028021000d005e002801d000d0056002801b000d004e0028019000d004600080170005003e00080150005003600080130005) (q (ReplayFast.packedGroup 6 0x5a40b581231be505ae1488e0082d30a3c707411f823e05a40d98dba82d3001c6e44161831205840d98db882c3001c6e3415182f605440d98db682a3001c6e2414b82f2052c0d98db48297001c6e14149829205cc0788ccb02d505260c18cf6826304c40b8816902c23322098c18319e9044e0a882850226052c0988149052509de4ca8aea84b33d140968f4684a725f457083c115cd078e077809503c50536402814c841b2b8c38f82768287090c0a18253041908ae12c8af0837327e44fd822b037107660ec8ae0804f2b7c2e9802683ab0754570412f800a04ba0c9c0f30325067e0cf8af0825717ac3a1812a82072b7c3038b6d032903fe07f8102815b03d4056430989422bc2182c49915e10c0e2518af086031b6c57142ff86be2ba217ec001105d0bee0838a4685f3270457542f7800a2192085c10b09f50bce3028ade85e3181c56f42ef91b62ba2176c8d715d10aa600082a8827303cc09c42e986c22ba2173c36715d10b9607b86a680e703bc039403381da00ca0d6c1ad15c50b8e2178aee85c310cc57742df88622bba16ec0f30ccd08de11b8ae4847308e4572423b84762b9216dc30915cd0b6621b8aee85af270c57542d5938a2baa169c6d915c50b463698ae2859b271c57542cb82162b0a161c31115cd0afe1838ae68013002456642bd94be2bc215dc9bd15d50ae65338af0856f298c57842b394c22bc207dc0fb15c10ac624d8af0855f18ac570429d81de15e212ec62f15c1058e3128ae082ab18a4570412995d6289c12e822e81e3058c56f80f1195231cc64f8ca1195618ec6458c8f18f204a462e85dd18bd03c614e8155191632246398c7901e204a210ece93043a3a52156c7cb171e1f3a00fc7e3003d0a9e17482ef01c10a9605e80bb01c1077656f853d03b90a8e4a18ba312910a8669187231a4907060e08aea8203040457042938526301a0aac15519250a261448f6a853f0a247b4429d82aa3252089c11318650a161428c428537210446e428181de0cb414042999d26243c74a429792ba088c4a2886901c90a5611e82eb128907c639881db01d6001407441b39b6220246d741579b06359c6af414d8bce1f220a2c7dd0f9504b62298ae682432b94120823a822307c4578410f8122026c43d410d86e6243c57440e7861a2b9a071c0ed0a51022e0a281b315c5022672083231c85002e086829501ce043c0938cd10222055c0a6800b011204840968cb1193e32cc62e8c730116317c6508c310be22b7a045cc371896022c62f8c5d1942327c61f8c4101c61844570408b98b2311c62b8c6d1902022c64b414d829a319c6398c7c82af31cc0ab8c811932002c6594295830633ea086cd0f1a1a0a5467e810d19fd0a560938ccd02da05d40b2c18319f1049e0b2829502aa3264093815719050a566578155192632246458cad19422cbc64f4155824e31f46394129822a318a093c115029a31a208ac155052a0a5c09381290526045214bc11318690a561428c4485270a4c5708c050aa2300a149cc03006e3012003cdbd000e36fa148cdfb000a37f2147ce09047a382a146cecf12ee3b32145caeb1e7a28a479d428995d63d9c12e8f64850f3e1c0858f8882b33e3c0048f9082af05346368159050a0484624414d82ae0a1c089814c850f0a14623411382262b7a0c1ccef030633bc3598cf083072b8c678818315dd08ce1198ae4850b30fc04b8c408507327c65086530c9a03aa140c07f00e509f6434895d0a6221f213cc95d0a7a219c43e42778a6e1b6a13acaeb13862e7c4e2427391a62ba2138c25d15d509ae24f8af084d32b842f388050c49099636a8ae284c3014c183425d94f612c457840a395c218a4051825b8c6a03aa12cca77131e299a12bc7e704de2b8a12ac60b15bd094e58f820a841b090c0a1820c83c7078c039425187c60f84070424f887610f457d424d95ce0c341888b1512fa2b82125c88d112e03aa11fcae9108225544528a77046108f657782f115cd08d657488d9173e236a051cae10c52028c312423191aa2ba2117c9bf15d508b612280e88457193c3288afc837327fc4fd89f913fa03ac324864b15f9041678f8a011e41016e1788432806f016c57340278b061812010c8bf0371007e35787590f95007601b8adf15c607e401b8ae315be08ac5708027003a007c0928021020907e63f181f88457176c3f186ab10121f32114c86701c9088e45e8222844b1a2407240c38186088e433894484431f8c3e5421d923e246407542199406281c57e421786162b9a10acd291a7d084e6b982491ae908464818b7311f9040e0818ae0841f2bbc1ea844b0405031646e8ae8815f028405780e48187030c062887c840710b457742019e9e041c7a841a992ea06a207fcae1164203fa04bc0970b5a2b820ffce651cf503f676d80fd1db907d67b881f483fb210457541fb96a2128207cc5db0f9d008e57384510615008601b8ae315be0084011897d0b5a03e40ec81f98b9e1aac0dd41d98be617dc0ec81d4821304247bd41f582123de20f9c9fb13f22bf20f8c4a3168212620f7c1d90c55034606880d510f5077656f87e30b9e181a063c0c7019221ea0eccb6b0c5907562f985f70c55072e4228aea816b2b8c36a80b50da5033e05380cf01d500e633a80ea8047008401b8ae315be00e44ae81cc804300dc01c80210046) (ReplayFast.packedGroup 6 0x12bc184830303d2063a0e1c18f03850fbe404823a8377179c0dd43ed865e0d92176cae907b60bb21c9c5db0559062e0c5839286b30fb41ac417987de0fb40bc428583160a1207ec3ed01f90ce612c833882ef0ec40bb416b876205aa144c25902260a246c94171876205c21a1c3b10685049e12c812682b7044c12c815a81e30964078428784b2044c1434007822609641d880071cb905a6089825902d10a2e12c8113051510360898259051236320c1c2590226060a0b7c259022605ba0b3c2590226059a08ac25902260452149c18b052508060c58200866f062c19b428d83160a321aec3ef06b90d6e1f7835a82f70fb40bd418987da3aec0c4440b87de3bca204c3ef1de9101e2e985d701c910164b482ca8807057409c440182be08ea1ffc2131b01028e570807d0a9a028a106cae3041a14dc38f83fe86032b8c18083ff970209920c3caef08a2061c10143fd994218ec64f43fb9e4e04121fcc11304b205bc150821487ef21a44aa894487e738b472883e99c6a0cee70b8e1e8293042419a81f507d5002e12c833b029234441f883e9001505260a4800a87e3071c67e43ef9dd209dc77542599986022c662418b84b22bba089c11315be15040c543ed9d7e3af44b58ade87d73e140ac43e9824e03c21c6c38d15d10f9e1508cfe8097012c00e803287cb38b471a43df81a6032447d43dd8c6e18e457e438f871e2b7a1edcb6d01890f5e06980cd05d90f4e5148aea87a321fc066887c879f0b1c15443cd863203a21e5c71b01d50f267898f22878f39cc7438e9c822b31cc08a43c59c3e38d21e1cf1f14363c820e3cd23038e34921e0c90d0b4223fa1dfc84901d50ef60b281748773348c3988d24814f03140538230876f348c3948d24876337640e58dda875f21044e443ad85ba03921d5ce8b1d410ea604e808f0e310e9e7508eb4874b112c16c42c985920aa21d1c83705f90e7e78283959e2e3c9a086c10d01d10e4e149828d02120cd40b281f502e9038e29680e282ab09745b98154813321f404c8884871f14e431a8254871b065c075883b05dd0abe57086330b420aba1c5c4af05610e265748841150e08c21c3c53d144e21f21c2c5a705390e063f183808137026c04c82f0847308dc59a8238870703941ba80e287031aac3ea437f8d721f221beca7715e209c40f2826a86f71f245c687ce86ef14c407143758d6e1ad4072436f8d720b8a1b6c17f01c10da635886af01c90d9e4c8899301c90d9641a82fc866727f44ff80ea83db05f457186b3044102360468ade83872bc425781ed04d506fe0df81c301d10cc62ef829c865f265c4cc80e486532ba44aa8230864f1adc2f687c8864b3bf478841799dde3b0c0bc43139cde3a0a188ce471cb90c3e70d8e308367386c71b417782ee06ca186cd791b190c2e6bc8d92856b35346b142919a9a35a20c1c1831a7d056e0ad8d1a851f340c68d416982b634520a5cd031a29048e09183331d5d048e09183311d35048e091832f1d09048e09183291ce1048e00383271cbd001e00382911c91001e003828f1c65001e091814b02d2001c6f04123824638720a5c28b02960c946d2428b85120c4c6c74289850e0c446bd4287850e0c3c6b24287850e0c346a7428783060c2c6a0418382de060c695416f82b605bc68b415b82ce056c68241f18e52074c0f841eb8d6a264c07986890ce207aa098c4eb0569045608a8c8f02620a2c6534167822a059c1438c9084030804144433784020cda149c293066d0d8e78e8f2c86c33c74795435f9e363caa1aecef71e150d6e77b8f0886b33ae40c443539d223a9a1a8ce8f1d4d0d3e7488ea4869b3a3c752434b9cca39f21a4ce671cf50d1e71e8e52868b38fc72a434382e6389a08fcd99023d0d066cd811e867f35bc6c2433d9ae2361a005c00b1a6d0cee0058d34822b0cec08a8c648677318463d41599efe05620bacf7d02b105b67bf8f8282cb3df47c140f181e2347a0a4c0f11a39002e078800b1a41049e0a48d0681e30cec0b2817502da03c40938cce867705246854339829234220accf8102b104267b9810885133d8c14443379ec20a2214fcf5f053d0cd67ae829e84033ce410042939e6e0802146cf3305250a16798828483133b2c0c4417b9d9205ea07ecec701fa0a3476a40fd81fa3b8a199ce9706633a04197ce6d0653396c193ce45052338bc147c1231c3105ce6f4817282e3379c0b8416b9bc605aa0d9cddf02d1048e00381b3051e37740918df0851f0a446ff41b3851e383208fcdad023d05866d5816082a3369c0a841779b46052a003c32502ee001c6d081b31b65001e0038dc0864b362c189cd7706233584187cd4b061b34f4185cd270307344c0b7c15b1a01059e652813082b70a2c0c1816f02ce331c651815a8307060c679428b991a0a1e6308c7682272fd4089418b97e6044a0acc18b02b20a1c7c6415982b23e520c5c18b05160a1c7c5428b82b23e4a100c2011e9a0a2c7a1420184023d5a149c2931e960a2c7a0429384023d52142c2851e920a2c79f428584023d4a0c4c189051a3b620c4c0fd1dcd05ee0bd828d1dad05ee07e8ee482f305e41468ed282f303f4770417382e605e40918df882f30a447034173851e38520b8c17102e6048c6fb4173852238120b8c28f1c2505ae0b58171024637d20b8c2911c0505ae1478e1082d3))) (q (ReplayFast.packedGroup 6 0x3442017c2cf05322ba2015c02b005e082211cce9d0127102c75880fc807b00640098ae5034e024c11c403b92aa0a5201ac035007a0822018c03100760822170c71f07950b3e74983791d29045e6508c9f022e2b7c1fe8ae084af2bac77c8f011e320d8c149810907d607d419a83fb0519093e54182ca849b3a2c11dc3a702f508ce72082331c8508de7218e41063a2b9a119c32115cd08b64388e4284570174114c869045108863e48b770fa107de3268ade83df359c6be41c188120e7a0d3c2430459057619584af0949053e5758675045d051e45788b301c905162f38141916225d4151413d83de2b8209dca97045504de12988b1054504c656f895d0a7a0bc2092c1a70821037e2048f0480d3088c4a28869039d005e00b80f309ce2b7c2ed80690eba297414b40c1811a081a035c58901d501a65758adf12ba2b7c0358adf01be01a43ed87e9024a22c4060412581e60c9c0108a9714d1037e5278a7112ba075c03587db12e625b40f940c183ae037c4b681f280d7176c1564017802e01a6575898e807f17b42f580e4802f005c01f4045825a112c54b89f4807f176c56f4017802e139c237848b0922123c0348adf007e04dc092813a807f2b7c07984e700d2008400b846f09161244247806b15be03cc2738069004211bc2458491007e0114575808b144e0b5a022c13f15c500fe09e803f008a03040e7403f8fc600fc09881390d2227bc42581cf055904f6079813d15c605fc09c8a5114962bac3488ae301e629e41518297055a09bc102808d053a23cc572815d13dd04f609e875d052d04f654b8a6880d704dc09e8959128a04ec56f804f00d60ab209ec0f300422b7c173895f128a04ec027806b0559049656f80f3027e2b8c575841903960234174858310720392035ca51039e04940358ae282772a5c0798021027604e434887e3007e27bc42581cf055904ee571813b055a09bc3ef8205011a2b940798021027604e4348815d13de212c072829d11e60a8a09dc0f30eba0a5a09bcadf01e6139c0348021008a1d7414b413194ae0ab2092c14105f103064258867074501ae060804080d303cc273806b00d2293c14b8ade82430da4110406980d201ac07984e714ba0a5c56f406991622a5c534406780b2008a020c04115d501964fa8b8713dd01160bf8ae30fc60ab200bc01715d225545758ae914ee229457488410089013e3f1813f15c501263ef858d05e50116574890f0189010617c8b81059900fe2018ae4802f005c2f680f30bd603942078aeb10ce212c1f640178082108c212812509ce136c270846f091611ec248848f008a053c00b80f3007e081412b82ad0eba297414b8ade802f04e409f8ae3002e01241bd88090241005e09f8ae315d6289c0088ae715d6022c00b84470896263c45881c10546094c4ba8ae1009a019c104806915f6019403181b505fe051c0e582cf026204da022c04f029e0114074837106d62b9c2238afb055a095c104824115c9039e42582fc80cf07dc030404f8e8a011457280e906e20dac573844715f60124120803f040d0106027812509ce136c270846f091611ec24880408087265c021406195ca08ec590823680bf01645704045827a04e402282068083010402f85db15bd017e458823d128a257456f404180822b8c0bf82e080bb176c4ae8944808301042f680f30bd603944588aeb065e212c021c86706c9010603380410e8a0512020c0430fce081402082e080870b841568ae50d561f344048a571162010c02483ef046601a4121809700ba0184073831f15cd0176074805d00be0dcc12688fe80cf1acc170404f824a139c26d84e108de122c23d8491083a106c20b804f0276019c2f685eb01e6039420f8aea80cf04e409e8ae3082a2b8c03387dd0fce0824034824f01cd019e57180e700ca019c57d806907de1aac3e6441f9162219c1f6884a882b01241bd8809024101263a28ae5024209040248208849f01940338afa809f03cc01f814f040e08140348045009e105420785ed0bd603941278aea882b018403380e791620a8c129897515ce085c0738ae1009a107a030cafb00ca01841b588b101d20a8c4ba8ae7042e0134570424f90ce0fb442541db90ce0bf20a7c14f15d504ee57580f311622a5c0ed875d0275076e458813f03b629e4534898e83b7081412b839315bd053e53c874511622a5c534898e824b139c270846f091611ec2488415083a106c20b842701e6053c210808d024a076c09f8138824b2b7c092824e884f2b8c0468418849f03a402e805f1162176c12682a283b703cc01f8adf1162176c3ef87eb052e0a8c10581db04a62b9c0348ae1009a2b9410b82410636093a210c39315bd107e02e80e881cf2b9c07382c3049a2c5415185e715c1105604684e70916124420f80f3029e02340bf813f15be2bac09c8a970bb625744c7869111620a5c151894515ce0a74479841500b5107e571841995be14f40e24415825a112c4f54413931e104654b8a68829f1d7452e813b95be176c14b41258bb604943a28ae5027a090c0a7820b02721ae41f7813a824b049457187e3055904ee12b87cc824b05fc09d8139008a0ab43ef87eb041500b6092802d01f5103e2f680208133221404c80d301d5076e2f0838483a7348c69281d303b603a212dc63304b5070e578840f07c6070c128440f95e2) (q (ReplayFast.packedGroup 6 0x3041794225846a118c2c182248513065c19982f701d5028e0e782f880fb2b8403e80a282a30a240a8404980922b7a245c143095e00aa21cc841066e10e2244c34d1d16121e11b8ea1063a12167868aeb1df204140c54483866e065c0694481921a0bba23ec215052101e60408078877b0a3414283bc88c726b4231413d8b4e04f217bc849107e0bda1d3c3a708891136726844c823b387c23e41199942046464f411b8236047223fc65304a9118607b83be83df07bc0bb430d8506118207dc27f01f5095e0918f1683df0a7c186400598e633fc12b8215000a07ba048c09105e511f671a847288f32b941098d7c878f392c0bd844d078d11de6ca816088eb34b4222425798e62b7c67f8ae3042a060c1db828281270c7474e80df0126095a0f8c1f11a4911ce725844c88e3052c10a41c186f605440e04209840e2cc4104429f842a0ad212cce411c8609644488afc83eb0a7c0fa446d9d3a38d47438e4b089a39ca18cce410632390a118ca77046111ae19989f083a7348c69281d301ea0f2a234c0050505119606f8f5b08c9119e6c8815088cb3c5c7938149851a052208ec11d15f50e5642781b485170a2c0bb418b86be037c1ca818a88c726bc06241fd8a7221fa053c84114ee029a071c54b01c504a60fe812888c3385c003445f897212a4184445d861e0c420d4c83301cd01e603c81970b4206a2123c333048d0026403800884232124108441f883e105222dc25b020511566888454812302440d0445582d2115222cc0a101c90e262c68388877b080414f83bc88af07a409c42f9913a0be222ac21507ce060a229c97b001108c6420823088632bac41f8430887f0cdc176806a87971ca439880ea84bf04fc1e5425d9ae6097c6ba40a384b6028c2a68b7304b904e609f813887172bc4195838a8873065c46f4047803a011a213c5d90a620bca1dec10903ea0ef219ac33503e90de644c897506f1098e13787ca83df10e40f741c184c610fc0e041838872109c0c1411384c6109c21c811284af10fc12b43f98872109c1fc418b887e062a188c26306210a26213843905110d2e131834a83ff098c0ff415b884e056a143c42708720a1a0b4c42702d10a2e2138439051510362138439081904562138114842b10e410a400b8872002c6a38d5a821310fc08441f5887e07d2226c2631cc1112621c8d44888b10e46a1444384c6398a1c4c9630711011e023803286072bc41818b4305610896112841a866f1a0c4ff841a800f10e413184271c5a001a0a4c43f066e0522220c2131ab90c2e1858150883b210420e443f9eda2a9c7b742639cae22d472c406780ce2b9a0cac1a116ce065212fc26304be03a221ccd3903ce34ea1ffcae51abe35ac1ff41e783ce2b9221bce41111a390a21ac44f048110ce06f8f1688632bac4fe82cc86db06041b6442f861a05da10cc0cb10920194481896d043110b62ec895d10d2251a215c0c901aa01920f7c42705422b8c0e981170305035e6a482131aa207ba065c0cb01ae0192214c8fd175223ea0b7c42715c232241fe816e82cf109c0b38ade884f31741678c5e87db354c6b383ec884b0dec71c427395d2258c2c6827283b722bc0ed442390920194041807d06662baa210c8071466002220fc7410e8603920b3c167022a0ff4645441d95d22554062441b93e22e844f943778bb20dda20ac7df055910463a282ac82f305446be8d9082a305e40a8411382f2044a0bbc17902ed05860bc8160868305e41a0411f82f2047a003c179000d103e53583dc881717444ae894e88131ad40a6434995be258c29e82f28383387c71d8403068a398c1a48e77069a3a2c11b8ea106be0c740e0818a880738ec1f942bd95e222c415e43fb8a9e0f5a1f7c19b098227b21f6c2131af90fae4f58bad13d90efe7208e4301120f3217cca770825083e57782f91672083a01fc0690eb200fa035c06b15d1058e2d381628323073c209406b80d60642176cae912120bb2123c3bf13e90906123824115f50f6e720824b1c8505e66cf826f1b3903c60bc80f107b23462078c0f11a610f666918d25167a34421ebc5d706ed0f2e0f083d908050ec6096844b13e5038e43480e2874b2bc40c7838a85f30f541d240ad95d60be45ce82d4806b177c2f180e480632b9c02c83bb057d00ae07481a7010a00c401a802b01590e9e67f828f15c634b469781c71a22052a169cae30e3619d416940378aa200dc57042ed907e0bb21d1c08d04a90d7656f85890c6609521adcd7304be35d219ec33d1ad6357a1acc955114a253a052c2f1014a0bca12cce41112a390a0b9c35902e506260c4817282d706241ad415182a205aa0bcc0f11a6505ce204835c8247102478340fd81fa3a64759411382f20ec40898259024505c60b883b102e638a21cfc1711c490dee0b88e2281fb03f4205417b9d6e05ea137c26f15c61fc456f430795ce27cc4f78a35109e0c1a17ec07b05f90dc603a83ec81a7258c1b840a380f6028a021c8bd008503360668ae901a60f6c1eb428f86720a3a1bcc9590ba2252215cca9705710dce578825105610dc62c6832686d714e4441436584a20aa2193c841150e237a190c0ed01c90c7675a817a85fb2bac199867705f10b9e1dd839a831b25640c642cf8bba2b7a14ac841070d08de1ac835a846708dc1198afa830705bc0c18215038e) (ReplayFast.packedGroup 6 0x33fc639816702962b7c797812d0146027413b80a904ee33fc6888c7302ce052c573844b1d522b7c0968a771eb604cc00288cd1cd205da002ce9514ee3d6c77c8d491c5a3aa467f812701e2002c6888d1918e6059c0a584271aae0cf456f8ae5042639fc6c48d5f090e047c06b8467073e38e41a283f306960d3411b8485063a3a847458449044a10bc15a800506f2322a054c0a915ca043c67f812701e2002c6888d19084e355c19e8d491aa235b40ab8d8908ee047c109827710ce21a44678e690b12362477c8d491c5a3aa414c819112120cdc7ad83cb07b639fc10a83471abe110c15a81ff08ce10bc1a6839f1c42089411b840308920932087c12701e2002c6888d1918e6059c0a584271aae0cf46a48d511ada055c6c48477023e084c77c8e2d10ce21a47548adf0bb6255414c8191121a242421c83371eb60f2c141838f07b639fc10a8c8b068e357c221815105160fea054ccff024e03c46888d19084e355c6a48d511ada055c433886900160cf44aa88411d2a237c2c4858301ca1a245728d8908ee047c244409d99fe049c0788d111a3231cc0b3814b084e355c6a48d511ada055c433886900160cf456f884115c6027416e80a91a9235446b681571e5e16244678e691b1211dc08f8d89020a3c3443388691d520a640c889091eb60f2c73f82151df2385c1f640a9865206441d4818102fe070c1d28b4315c902764338869047a2b7c4aa8841013a08f44aa884114ee362423b811f021e060459c817f06de02a417781c3074a2d0c572410f92aa2b7c2ed823d10d2219c53b8e951c5a3cbc42082e307a610f470b837b1c720d14087823305dd027620e88df095e16242c1837506ce03940798689013a06040c7826687d7065c47688ef07d5098e1318204849b093424244899b12084c77c8d491c5a219c4348ea903220cdc20d8f5b07b627f473f83470796357c10a80d7056a119c21783fb873e38841128403061711241a5848882ef3be467f812701e2344468c8c7302ce052c2138d571a9235446b681571c5a2b7c2ed800b067a255414c890d12120cdc1e580eb05060f6c10a838f0886322c6c48161023e119c0bb8347073e388411281ff08061124739830a8477092c43d42259c42385c143413384ee33fc09380f11a2234642138d571a9235446b6815700160cf443388690b0603944688e6911963a542c48a771eb63be46a48e2d12aa089419b8ae502660f6c10983b9042a3624221847708ce047c6af839f068e0ad471c81ff085e0fcc71084451c6a0d3c23982371ce608ec24243a9847a33fc0938d111a3231cc0b3814b084e3cbc57182e3087a385c67f812701e2355c6a48d511ada055c005833d068621041948e2d10ce21a457182990322121c1bd8e39068a08ca16ece2d1d523cbc53b88cd1eb639a46c484771cfe047c14c890d12120f2c10a844308ce0e7c71c834507e607fc222834d1d163a8418e81890909099e433886903220c0c572409d85c60f4c16683330a7221ec047809d0e2902a6433886915be160c07288d106ce16242ed8955044a02a2119cef91b123d6c7168ae71d522b940f283fb1cfe357c06b84671c3e0fcc71a834b069a08dc242831d1d423a2c224847301120c6411982670915043e56f85890b060dd41b380e501531a2456f8841015204cc4da8539021e0b7443d81030f7e0ea21f5c68307d5126e0a48306893309c453b82b0892f03b4128449582ca05d2246c7450fbe0e4a243cae5042633fc09380f11a9235546af8d6b1b02362423b432195c20cdc4ba841b00fa0abc19941998642066223ccadf12c614c4024446387162d640ef445f96b20ac2226c11502950fde727844480e7025403941df8656077a192cf031e263ca41468201021205640fa82851e4a3be4192406f85f200fc433884b00dd0cfe70b828682e7219c0d440a395de139c2268d5f15ca36247978cff024e03c40058adf18e6176c02e816715ce38b41fb8867051e1144688841f0296352421382131aaa0ffc06b833f08ee119c0b8839f1c720d141f9834b1b122b7c2ed83f700ba219c20f8cff18e6059c147842701ae119c1098d4912aa25247868ea9053225d46458005056a10bc7108e7f069a385c14384491d163a8418e8173014506be04681ae889b2bbc2258ae6888735246a8829108f111067468ea0850f06cc2268e2d061d05de6a48287085e11040bb41f183e2348a1e5cd2307963492049ce7301250d0633b82e482e30d040b8411f823e05c21a1c341068505b608f8342821304240b64165821205921a5c443069511262218e78888b110c73b40f181e211220b0cd9702c1109e697844487db0fb4572419191620642118c23115d1029e0538ae8881b109c56f43fb88be2bc202fcae704a625d402f821686e31adc1fd42fd81020bf209bc3bb026d01be037837087130e245744195832a2b7a1bbc86906ed0fb66af83ff07da07066ca8d9102c20702054c41b015209d2099caeb081a03ac19981330152106a206c9ff0cfe106a160cadf03720ccc2c4819481472bac77c810501be0d7c78b80a285530b0415441e380fe078a185c34f1d1a121a127c967049d05de206817681273a84743809283e738e472741498fd21f6c0f940a3820a028c7938f5b02910bde120820885e735f4185423b9d1a08ea11ace7f1d0d0306245826f1662)))) (q (q (ReplayFast.packedGroup 6 0x2ba4000849109ce00e40468adf0bb6003c028805505562bac4ae8ae700422b8409b88b100ba0a8c01f897312da004402682ad04de122c5724011857e112c03182ad131e2a5c0a488f307620a74090400f89ce00e456f80110002003c2478b5b15d62b9c15383cf0592257403141218d1208a2010c5db12ea0a8c2168a5d08120082031c98f11622b7c2ed808d03ae25cc4b6803f082629c403181b902920682031ca9700c900e6037848f08de124427384db09c22d6c01c820915d2014402a82ab15ce05045708131027604840748137009a0afc0da8447037e2b9201cc2ff05d2018c008800f15ce0a9c15488b115ce08240ed8038829b0dd40a641418bce050209dc24515c904c6104824315c900e65708121026e00e40d38ae480732b9c0268039063e06fc5724039842e111c01c41218bb62b7a088c689013101be57584e7114a01ba081c46f0922005c09f808503d902fe05f8af081f714f451386dc81b73be418540d988760b7a04acae1012a03ea06ac59d0539034657382db169a06d2064caf1152e0af201dc53b0601009e01380c9113200ea064c5db15bd02fe26081b0816b2bc453b80b48173160c1a440b5865e0aca04dc323079901ae10b8057057d019e3f181568083213c15f403984822b92006c00d00220f8c0ac402795d6019c5758a2710822b7c4b1853d10f61f8c01385cf03ba02d40208adf0fc6258c5758a27108214f443d85cf013602940ee824f00d609dc01c818714fe040c108888b019101ae56f837909ce01042e787e308a201ac06a8a5b029d01ae56f837909ce058c2e781730fc6258c5758a27108214f443d809b071601ac1388309033608043e6406b95d60bb405c806a816b2bc453b80d5132e0da409087cd0172294c30b861307be040a033cae102762bac513884115be258c29e887b0fc6114444c80bf077602d403380d104ee092c0c340b595be258c5758a27108214f43f184510776139c033816301a202d40be8202817f2b7c4b187e30a7a009c5758a27049e210411584190bb604c4357866f0b12063406c86dd12e6017c06d80bf04962bf453f80b881a32b7c2ed80a481932a7c1ee404195be258c3f1853d0b9e07741bc8aeb144e210443d8027113a22845d2889b039a2bc41b480b909ce040c06880c9008209dc088819b045e1f320dfc1a7063609020dec17d037e06f2123c66f0451070e1b481c284772bac33a89ff04e9089623982250632022412e842e8467226453f890b08390356575884101a908be30b861311f5089e4b18294842b213c0184211832e084407541cd918623040e6403995d60ccc16a84310071040e56f87e308b5035656f80d50a7a040a05ac0b50475081e10d8227041507d63f181f484032b7c2e787e312c60d240ee88cb0c2e184c47f41f5880e1f2a05cc0b915d504ee578889d027502e633a82bb01721b720f6c245040d053e0f6820281ab14f44b18aeb14ee289c020814f10f6035412d41c1868607020edc9750bce0a8a0e1c66f05a1061e575867513fe0b5a0c2c229070d05de2d388f882eb2b94260840082e707945724165851e0a8423a41638d66080a0acc451030e080c0c280e082af176c3e541519afa0582099cadf0a7218d4178412d95be175c23c4127825a2bba08fcba504e5043e727834a81273be42228e8b06a208dc049410982120562002c00515d501f60f2815c806b201435a8375006a058a03dc07b00f9034e74e817a816f11b40bd400595de00142288ae681530e7c71c40a388c20f6a037c95500dd02661ba83ac809305fc09c400595de028c002809915ca2b7c4aa85db009214e41c4832b150e04b405b80a904ee120a054c4af06061d14209409981462bbc0028ae5016e04b45738447089e2d3404c83e307c209dc57381e515be176c571833701520cac257818103322b84402897500fa06a41578246815309dc19b82991df20f8c71681051e1a33fc09380f11a22346463981670296109c6ab8d491aa235b40ab800b067a3cbc56f8955108239a408f83db02ee0ee410a844302c205c41a381ff1cfe0d346af815102563884112839f080639cc2248e8d1d0e3a8474e816b02f60d7c06f8f171e4e0a34100816502ea07d41428f231e263c0407e83130622385c187409983ca2b7c2ed89551082026419584af0716126454b8413131e034c3ae8423066e099c07580a906ea038c0c8409995be176c4aa8841023e070c53b8413131e107421f8173021e04cc04c417386de038c0b981ce838721044aa8adf023e39a414c8e7f1c5a084c67f812701e2344468c8c7302ce052c2138d571a9235446b6815700160cf47978f5b1abe035c0b081711df2385c1bd8e39068a07fc1a6812b1c3e0fcc71a84451d163a840b5848502f63a747438e7308e6089421b83cb042a0ad46c4842e83532a5c0cd81de83330a94173418187420d5c1ce82f682ef21044aa811f066e10fc19980eb05120e3420d88490856160c0cd868903b606641be41518426344467f816702960ee410a82b51b1210ba099c867039d04ae6c48466816f112c573409987a60b3411780b70131047e2c48480821f0f4c13e400595be001402e40d38b12243446f40a9932206a204ec17f04bd001656f85db12aa2bbc096886910ce2b9c225800501a607ac02480e50a720fac095400595de2b9c227844b1a22) (q (ReplayFast.packedGroup 6 0x68205bc1cd1c2e0dea01fc03f016e39a47548c7302ce0ce4078800b004a355c19e83ff1abe2b943ef80d702c205c43f487db02560e7c0e681ff15d20a647168e3907e6047205bcea915e2139c577403f807e3aa457884e715dd00fe57287df04de31cc0b3833901e2002c0128d57067a0ffc6af80d702c205c43f487db15de04ac1cf81cd1d522bc41958ae503ca050c1c583e307c20a940f1836d04a2011c01f84af0056060c1a58af115ce3be40a28e2d1e5e2b940f28f5b016e2b9c17580d915ca2bc40f2811d06560e2c03783e107c612fc0798198816f2ba473584af028600ac2228e7f077e0d3c7458ea102d6385c2428e1f016d04767348445069e39a45788ae71df22bac0a28e2d1e5e3d6c73f8e8b1d4205ac242817b1d3a3a1c739804d01b6385c12c811c81b7201454f80da81b3111c06c40db9466114a044c4671c3e38d414c8aeb020a3be4786816102e2119c1cf81cd15e207947ad81c101b639a423984af02860222012c0250fc633fa0efc3170155015e434837080631d74198402395ce00c417583bb00b2015c011414d839e0532012c02502ce31ca04ccd110542026200bc01704c9077644c88b515d212bc0d8c26b16b606c2015c013003200aa028c051056907563ed87e915f90436086803e808b011474941cd868a38b471c414b82ce052a04ccd1908e901b6036807100ee1d6404c41bd84ee0f5403240c9931e03220d6c2eb15dd024e6b58d8080ab3be457584451ce6024c02a8152825f1fa420240cb9092032c215812e827f04e409f820682ef22cc0bb41a195e21304031419b85560aa2092c12515c5053e0728229029d065633a80fa8113022418c802a83271c34381841a830f02340ca4055878601520c1cae71c5a0efc0f94181928e2ea44a2415582aa2b82022c0451d2905ce45c838482cb049c094416386c60c920acce73014611ca0abcf0d07e90486449872f0241054e10e8003007d053e0a38040808f0bd402340b595e2229405a414595de0bac107414195e2117c135413b92c62a0c51187e9059501460b3805082630fe40c18ae2820701b408140f386aa0602077c3d501e501f61128ae6806b00d4570404193220102006c00d15dd01be0ef8af080cf118c578406395e207ec182404f847a01ba026c23315d100fe0778e92804b05941d340098586009415f4005800a2bac434886715e2263c0e780c8800b2b941cc806715c62bbc11e8129024e00145748adf12720e5c49e8391059e079403e84af0716066c260848d001221a44338ae7039e0ab413787e90fb604c40278aeb007e122c001804d131e064419b821901d60354031822881ab15ec06a404f817609bc152836d009e081c22b4131855a2b84402814d070a169c0ea400580ce0e64571893d047a0014094caef04062ce416c40ad8cd602b2092c7e30189048651882fa8223263c15c406780ce1062086c0f70439042e538840e80cf042c5788067021a2bba033c10b00ce079c1cb8399056221a443380af020e0e2c0948ae8821b1aac1f183e1054a2b7c57087e30375014622a80508217019c05087590451019e355806715bd041e0598458813319f433580988053038401b802882071a2408889b513e503ce00784c100f903be74a802f021900c657382eb08a200c2016cae10776016401640e789be042a068cae30fc61aac10640c595c61aac169408b86ca0382037c84f057d0176042820880ab3a341a9823706be0a4c0848335051a3c9c78b80df063a08d475140519a222b8c67e82a108e1011648a891d15f9010641a80e6801f003c3ac875d1162139c56f85db052d003e0078ae30d56019c56f403f95ce0aa41558aeb15d20be2014cae708960b1c15f4021853239aa00ec08d0831005e05282e0801f2bac56f84e7007e21a443381cf15ce2e8c11e800f08f6124426d84e10bb6015407788bf03ae094c4c7806f15c2007400c801701c2014c156819112da25cc3ed87e9029229ac57e810700d62a5c57383b1008a1a444278ae500c202ac068401d80de2b844c784e7007e2e8c02a88bf03ae094c00780ef06da01444348867039e2b9c010849112da25cc020839315ca09bc3f181490206122c070804d003a00a2020c03f10d2219c0e7805d09ce00fc5d18055117e075c0378ae1001e03bc1b68051004211bc23d849109b613845ad8ae515ce016c21d8253047a122c0268217057e01040df808a81570c54120408b87ea0182014cae7082e01140d6884f00520342037c4e702890176137839280ab139c028803f0042003c237849109b613845d180551162075a02ac06f149629c45358933045221a419785db10ce073c573823d03b62b8402a805d12e625b4129822910d20cbc43381cf047a0e4c344849a80df24cc4348867039e0492031c689022226d4183404195ce219c5d1823d00b610ec1298ae7057e085c0208057037e018c104405581e6014c02a80e080bb2b9c225825301e6073c1c9837515ca09bc3ed819d020e0174045819280bb2b9c102820b00fe038402982bf042e0b140df405580fe0154088405189ce00fc4348867039e2e8c574823f114a29dc42080c500a20a8c56f8583065e239c5344055811602ac13140518bb62b7a01fc4e71162017456f403982a606f2010caeb0e8a29e4008400f801e1d145758a79002322c4209400f80de) (ReplayFast.packedGroup 6 0x31c114809f11f902265758ae315be1f8c0a8801f15d22bbc7978e6b1cfe043c56f8aeb12ba2b8c3f185db027a2b8c3f18a270a7a049435580d101d60c0419980c70dca1bc44f681df0111043e57581051e1a2b7c4ae8ae30fc6176c09e8ea91c2e31cc0c18d49001603c467e816707fe0d0c6a88a271a220a8409280d1029604541ed821d1c5a0734212810f07ee3be407440cd95be2b8c3f180cd044d0546066822681df04147868f2f088203bc73f8e8681df0c741a7818906be08c2066cae3144e2b7c29e80b9048e072201dc1051e1a0cfc0c581fd01d208dc14c803b03ed02060b581f6807739ac0ac401f95d62b8c5138adf0a7a1f8c00f8ae9113a21044b18a77014e21ec06686ab0075007e577801f15ca03bc0bd8aeb131e2b7c4ae8a9715be2b8c3f18a270a7a1aac04041179e1a04141e4401f803e2b8a040c0cb002d01f61da824c802b38b470b801b1c3e38d46458d4918e601f400a811703b900566a48c7302ce35446b38e1715ce2b7c0a8847303ba005404041519c5a078c1e2807c80373524645801a822b352423e8150803704546a88d6702f2006a005c0f1001501d60558060803f2b7c2ed86ab003e01d412540a98152080c1fb424d873a0e6a125c1bf15bd092605183c6847735246398adf08ba001c00a80f706b60c32117ce1f045d02e656f85d5017108be7168e3504190866215887a8103020405141d39a920cfc2398019002a074a0cec96d12e6176c0ce81d50ff61f32040c0810505001e6a4845d0032004c117825d000d0586639816115bd020e6888c7315c633fc0a58082841b35246398adf08e601f400a80510506045c1264007822e001a0e9c1d303dd058e639820d15bd044e0898162842f0cec0f942039a920064009801504ba074c10c41f79e1a092a041c29f07ce020a0b0cae119120ff4028415182a2080c0b040e19916085c0708ca1193e045c0fb81f08467176c1c0408398e62b7c041829e826b263c09a422595ca084c6af8d4918e62b7c0f7842f01070edc0ee823301060a0a098cef901d1015608c805502190386572822501c20f9c09840df81be0412112c24915c907d60c1822482b339cc18e8e8703e9048e06f8f0103d2048c11d402f9d2600bc0ac424b88660414125423183d208e4118424b86be092a118c2570461093e0fe8e87046e0804127415b822a0fc40ad4259846e093e1af831d08c905661108e1f03fa38d411b835f03d212540f0828d1e4e10cc18e83ab03ea3a54743891f02b103a61a683ab046e03a2125c1e904633c9c118849484773c9c0848231851a078207ece9d01f9048e0918f1881bf037c1b042019d1a3a8a0fece8b06a107d67458ea28017002c19e41e99eb60a4a0f0cf5b0669040e046829c80e301c408141df84ee092a09fc1e1027d072e1008aee836708c457440ab83be02aa0bbc8b102ed04c60d9813081cf10f407340ad815a2baa08ec1e9023906ce0b381ca82b7056c23a408783ea07ea02acca10ca6327a00dcd7500aa35ca00cc01b003208ba00ac083010e0f6a009c013002a08ba0c5ce17067e06cc0fd40e9863a3d6c0c540e188fa0922047c0e1173a023c1b540e1811e07f201cc03901d1025657082a5012a0382100c2eb047502a605482008443387c110424d81ee08ba110c1ed0441092e1ea846b15d507be5728d5f042607ba100c3e904010926109817880772b8c51382d305c200ec075424581fe2b9211dcaef08a204a2006caef05d60032107c945047a083c573416382463c5c0b1423383ba0a7c08b81f08463258c118422f877e2b9a0f9c1f503e508960b3809919fd0176122805c844308040face2d1c6901d603880750eba07d20b3c16708ea109c1ec814a84330a7c179421788fa05e40f182038426080a106cae119120ff40b4420b944e0eba0dfc229034102ae055831f034d02ae05581be840f2b9c153826101c104e626081e50271080e6ae829e83832b946af82131ace054208ac11508ea109c1ec844c823f2ba44208a87023e0e22081c0770205056e0e0815a8403394422241fb9ca211220f9ce51069507b61cf8e3a839b0dec0e641619afe05820f1cd7f08cd03c60788d54801703c4005413182620a420eec1310569072e0988d5282cf059c147418382ce0ce208ac115051d05de0ee8af0815b264c05640d981b22bba08ec17f023904460888af08193032457840bb8176060a036c99900d902f64ba8176808f02f40234147828e076a020c867115e01020e0c1150671024e5728d5f0426024a0d8c4bf048106864ae85db0301060e19681e2812b2b841dd809482f7176c56f417194a2088204acae100b20252079c0f315e104f656f853d014904e625781b1001e0f54252412b8396220a056c9ff0159039e25a826d0742039a08ec3e30271035e09e8ae0816f289c11d4089954e2a5c031405584922b9201fcf2f15de2bc40f28f5b033e1212015ce2d004a31cc0b3833901e2355c1ff8d5f15ca1f7c06b81611c2e0dec71c800b067a05c405b8ae71cfe00fc578826f15de3cbc01583790256139c0a283f31b120222015cf2f15de38b45738af10fbe07947ad826f15d239ac2578143005607fc1df8183023a139c5ad81db1b1222d423380bf1c3e3c3471a847300a904767978aef1c5a2bc40f28f5b1b12119c70f8e3508e6015478680f387aa))) (q (q (ReplayFast.packedGroup 6 0x3ac17981fd037a019c70f884f1c6a0024161810d01560eac104816b010a092401f402d95d601044ba806f154e09dc56f85cf100a032c02b80db002201ec050833301d6064c19b868304d2055401a86f11462169c31c814f015a19ac17280dd03aa06ea011ce870756034c040401195de0bac1f080bb06da036403782eb07c20f8c073832b095e2b7c05d82a50056094403e8053006606c42a081af041100360018021003e2b940028ae915be2bac0d482770196201457782eb0b9e015c4ba80411162036c0c881cf08160dfc06c800d05d60f841f180e7065612bc1dd80bb054a0534128807d02e602f4029808d009e10d4104400d80f60284075833700da28c40a7810b01ad000e5738ae915ca00840ae8aeb0716263c5538aef003e2b7c00285cf05d604a42238067100a032c001807b014203aa001cadf0b9e12bc0ae825b000601240bf813f043609bc0c3820880070bac1c580e715d600341958adf12ba0574257800302660e3c137808d091608240cd81b1073a0662006c0eb0b4225d4458804100ae05340d58030800b2bbc010800505d62b9a002c021003e00145728ae715c209fc577817d03960164006845107c202541528047005a008c01c4005802200147978ae5042639fc77c8c8b15d239a414c8d891abe009670b8c730306352400580f103ea0ffc1a18477039a07fc1a68d5115d6359c0bc8221075605ac0fb80d31d0e08bc739401195d6001456f8ae9113a06cc046896314ee029c4c78e6915c22bbc010801f1c2e2a5c14c80cb1c5a2b946c48e7f00220f8c1f082a5092601040c88073092d004663981831a92002c07881f507fe0d0c23b81cd03fe0d3421283cb15d6263c6a88d11191604147868adf0252019c14183db02d20fdc07083ab1c3e38d42398e731d0e034c0c4835f02d23cbc0828f0d1a9207bc22e831301fa095c79383bd022e3be4780400595c20084577800507160f8c1f082a500de007c073832b095e2b7c57382eb0776176c4ae82e7073a2b9405d84b9097e0dcc1b6805301b203fc01981b1023615041d18208800b00845708ae707760cac56f81ad12ba2bac54b898f019605ec577801f01ce12bc4588041000a0f8c1f08199054a0e7457280bb04a20db4076804700a600cc06c81cf032209142a0839304de122c0358127089e019c038824101ca082406a808d08fe03aa002caeb008222c456f802115c22b9c1dd832b035a257454b898f019605ec577801f01ce04a40b2844f00ce111c0088ae7035a05940ae8aeb008222c457083bb06562b7c4ae8a97131e032c0bd84af10d200140e78191073601c41ce822915ca035412084b901d6082457d8539011a040c13d8255012e194c0804011929e25cc4b68ae5017600ec458894f12da25cc0208539011e00443ac875d07050046008839314d6052401281d4807703ac07a803b0eba073c1ba80ed0a620ddc052803704de05240a189f300ca1a44427811d036a022c04d812a807701044588a97131e05ec008839301aa01c40a4837501ca27cc0b886ff06ed00be7398e870402034c0c4831301fa044a012ca1d024100860108adf0bb6257400f802515d22264107402595de008400f8adf12ba176c01280f315c90096458820e80430094010837915bd00965738e2d1e5e02e46c48ae5042600846af8c7303063524078809308ee39ac73f8adf1df2002c70b816d039a07fc57581051e1a176c4ae8ea9084a00bc0bc8d671aa2059c0128cff026604f435580c3043a0f6c7978ea91cd60fdc73f813080432b941098d89017231cc0c18d4901e200845748e691abe024c23b8aef1d523524639818305322b9c02a8ae718e6060c6a4800b1c2e05b40e681ff19162bbc575822101de39cc00a80cd045d008657282131b1202e47978aef1d52007c63981831a9203c42578e7f1df200ec7358ae71abe024c23b80551c2e38b42128c7303063524005816d039a2b9c6458aeb020a3c3470f82171c6a00840fd820d019a005202ac1790036359c67f8d51004e026201dcc8b15c2084c6c48aeb1a9231cc0c18adf007605e46af801b1ace33fc6a887e3003a02640ad82090232069c35580c308d100ee73f8c8b15c2084c63981831a92002c70b8d8902da2bac0828f0d1d5203c456f8e1f1abe024c23b81cd044207b40ff80e90076015421781dd19fe1f8c00e82090d56030c1218152819b009c67f4021805e0084074402f9c2e088401780e8818b1c6c33a86ab01f5030e38d819481732bac56f80c3131e25742ed8223034222c443481d700d206444b9896d14d60cdc05c82ac81872bac56f8a9712ba176c4588069131e29a453581d712da25cc15680cb03aa052450e8121146203ac03880d5037d02e651881d481432b844ba82ae81132b7c113886912ba14f41ae8841144e04cc05c8333030a0d9c337827480cf049c19b401f95de2bac00f84e715c6289c56f853d12ba176c06187e3027a071406880c501d620f403180a10559018e57187e312ba289c29e81c30309007e00f808900c6019c57480cd15d5022657580cd15d2007c031806f154e0e2c13b8aeb15c61aac56f87e30bb625745718a2715be14f400b883d0431018e56f8ae30fc62bbc00f8aeb12ba176c20c813d019a2ba404484af07aa050403188b5154e257457187e3144e14f409280d10392033c075866f07a2) (ReplayFast.packedGroup 6 0x2457485db047e160c3ac822906b2257445280051082002c02688e50086073c1ba827d143a0672004c0b5056e21a44738358800f2bc43ae87590452263c00585db12ba22c40a78a970222253c29886b706ee29ac0ce8037143a28c44fc887f13ea22541ca4001800e003c57280bb05d62b7c2ed800315e204dc225809d0002002457888b115e204d2004c75d039e0dd4076802906ed000600080090085003e56f800315c2015c57888b112ea102c43381cf029a2bc45708975100a176c0b985a703b203e2003cadf00062bc400585db12ba2b8c068853d0fc6106451380c50d56001c0678301002e20f4063806310f61d7404f88890466201c0e88a8d0851003657888b100d20322005ca71144604ba004c84f040d001e513883504f100165748a770535000e0028007000500160028003025a2b7c004800515d621040018a8715be1f7c4b1858d15de139c08f85db0122002c0018adf000a176c096889b083d002e193819705fa09dc1c540098bb6105420f87430031001e2468ade800b00140018adf0bb62b7c4ae818110d2219c20f400595d62b7c2ed80030fbe10445748aef15ca2b7c00184e70656067c0f585db0fbe257420a8743045201040a783750a620f5c071840d0f9a029437f83330eca1c1c373841b068209dc075830510920fba001cae71cfe001c6af800d00062bbc6c4800509ce2b7c1bc8c8b1c2e2b941098d4918e607d46a88d6702f208bc2ed818d12e6068443388691c5a2bac09d84e109b6007c7398e751cd2002422e842f00a2020c65087e3083206e415688d1015e041c105400798e6060c6a4800b1c2e000c5778d8902da03c40498477039a00142738e2d084a2b941098d5f001a07d46a88d6702f2085c14c8e1f15be0de4645822f010e2bac754800f1e5e0eac18e8e87020a3be4003400d9c2e000c5778d8918e6060c6a480f1012611dc00284e71c5a109456f837915c2068411e85db031a0a64575800b02da07346af8ae51d52138426d800f1e5e1144013805f04fe33fc77c8e7f0156006c00a81751c3e085c0438f0d069a0eac0828258800b31cc0c18d490016385c0018aef1b1205b4078809308ee073457282131abe2b7c27385db1d52138426d800f003e2bac5748e6b03fe39fc0d08e2d047a002421283f703fa004c0fa8d511ace05e470f8e3508e639cc006831d0312004400f8ae500062bbc27084db15d22b7c27385db001e06840048e2d1c2e36241098d5f1a9231cc00981f51aa2359c0bc8e1f1c6a11cc6888183001605b4078809308ee073473581ff1cfe10941fb81fd10d212bc02e8b5b1e5e2bac1fe814703b625d40fc880508121ad445a817719fe02c405980050f9a02fc553814b0642322405087db0fd23c342108225146207c411d801c80232b840088f0d089604e4260809d116a063c151805304a606dc15f80ab02ae0182008cf2f1df2004200ec045005d004e70b800315de362463981831a9203c4049847715be139c572800f15d238b42128e6b003e138426d85db034200241fb823d1cfe002c0b681cd03fe12bc1098d5f1d522d6c7978aeb02fa114402d8ef9002633fc0b38d511ace05e470f8e3508e639cc00e81390982057c45a81db05462b8403a805e803b3c34082824e803301dc451822a802700740d181a50409004621980df03d204240f0828d1e4e3c7c7908a00801b08d41004009895e39047218019002608b4055886d0181001e1a78239046e048a002c02b0f99000e0018021003e0514573400395ce000c14c8e7f1c2e31cc0c18d49001603c45778007004e33fc0b383ff068635440e081cd1abe359c57282130042007c0e58d8902f2387c0f681f3069a3be41758451038e002456f896315d600142e78f2f0276226403c800d000e2b94010801f039600240168004801b39a411083ab02d607dc0698e871ce60a1c0f7816f0056085406d8133058206f4553803d01460f94239400780060a640038e69000a0024797801f15ca084c77c8e7f001a39fc77c8adf15d62b9410982991c2e31cc0c18d49001603c40fa83ff0686354468885cf1b1211dc0e681ff069a357c0158d67011205e467f8e1f0442052c1d5816b03ee034c7438e7303a638b471a400d9912357c6c48024800f2bac010800900de2a9c1c582770196000c14c8ef90656385c63981831a92002c07881f507fe0d0c6a88005100a344456f85cf07fa007c44c8ae512ea084c1e08e7f1abe070400883cb1ace05840e68c8900f60bcc1088e1f01ee02dc0f681f319fe38b41a6828b067e062c1d5816b007e034c7438e751b12001a004c003000a2b7c5758a7700ae01040c8400395ce2b94001801f00422ba4002800d005a385c6a48c7303ea354456f8aeb003e2ba4257802115ca00340028d5f1ace084c001801102c20bcc70f85cf100a0284688816300f639ac0c1800b01e20ffc1a181c1039a07fc73f806f15de0bac1f080e71c5a109400480a907220ecc0fe8e3500460db403f8281043e0822011caef1df212bc79780d903620824042807f01460944239804b1ce6043401140099c2e352463981f51aa2060c07883ff15be2bac00f8ae9095e00841958ae5001a00140e08e2d084a39ac0058343039a07fc6af8d6700de2a9c0018277019620146888e7f097e2bbc17582131df2039c2e7807b02c602840b080a90666)) (q (ReplayFast.packedGroup 1 0xc0008adf0bb62574006400195ce2b7c001800500060324000800f05d62b7c2ed800315e204dc003400595e2257457488a5000a08fc2c18a770bb6) (ReplayFast.packedGroup 0 0x15ca000457581e503ce0322000caef15d6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400048008806000084080000000000000000010004010000420000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400048008806000084080000000000000000010004010000420000010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400048008806000084080000000000000000010004010000420000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 58, 76, 86, 100, 175, 182, 187, 205, 206, 215, 219, 231, 234, 250] 0x400048008806000084080000000000000000010004010000420000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j11.mp hpred)
