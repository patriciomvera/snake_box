import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19a3144684d)) (.fork (leaf 0xd619431823) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3945a8a5)) (leaf 0x1b62744d81b))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f63dc798e3)) (.fork (leaf 0xf21d432855) (leaf 0x14685c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe3dc037e)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61bc3686b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x120890)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x18620c21803)) (.fork (leaf 0x15623c45883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xea15429845) (leaf 0xff5f725e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1a233c48851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb956b236)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0xf61cc3583b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf0dda256)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21bc2782f) (leaf 0x142854))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd85a9248)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1a22c448889) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10a60d418)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 18 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ca1d434865) (leaf 0x138840))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb155b2b4)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xe95cb252)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1b435865) (leaf 0x140850))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xd159b244)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e27c4888f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x131832)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e636c69853)) (.fork (leaf 0xd219c32829) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11e88c)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x87)) (.fork (leaf 0x12622c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf95eb25a)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021c434851) (leaf 0x146685508))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdedb624c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023c440871)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x110619268)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 13 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe61ac31823) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be35c678c7)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc39867) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe6dc6250)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3746689d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xcd593242)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2744888d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1025fd260)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233448851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x128649276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11d80a)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf4de2258)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1bc3382f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdbdb035e)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xde1ac2784b)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10d613424)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ca1b432825) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb5563234)) (leaf 0x14227c4d81f))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021e43a869) (leaf 0x14a864))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xed5d3254)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d2394718c5)) (.fork (leaf 0xda1942682d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd4da2246)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xea1941a825)) (.fork (leaf 0x19e27c4780f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10760740c)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63746d89b)) (.fork (leaf 0x1d21a433849) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x11f88e)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x610a212422843084)) (.fork (leaf 0x19224444809) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x109151) (leaf 0xfc5f13e0)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de33c5786f)) (.fork (leaf 0x1e61dc39853) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe0dba372)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de33c5788f)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x10218428821) (leaf 0x1358ba)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [80, 77, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 24 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 21 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1c61ac33863) (leaf 0x11762726c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b627c4d88b))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfa1d42a835) (leaf 0x15069928c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1288a0)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61b43584b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x19222424809)) (.fork (leaf 0x15a2744688b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1005f93f0)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c234466891)) (.fork (leaf 0xee1a433827) (leaf 0x126645274))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xbc5712e0)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1021f43d86d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12c828)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1de1bc35867) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12581a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xbe15c27847)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10c611266)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 26 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1b432825) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb355f2bc)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x106a0b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xeb5cf252)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1b43584d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xd2d9e33a)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1422741081d)) (.fork (leaf 0x19e27c4788b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x105e04406)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21c434867) (leaf 0x13d84a))) (.fork (.fork (leaf 0x102139) (leaf 0xc3d802fe)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x6a054)) (.fork (leaf 0x18624c41803) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfb5ef25c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1e61dc3a873) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdfdb836e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba3344e88d)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x11161b268)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c6388f)) (.fork (leaf 0xea1b434865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ee3cc6b8d3)) (leaf 0x1422744a81d))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee1cc33857) (leaf 0x148860))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xe7dc8250)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcf597242)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xea1541a815)) (.fork (leaf 0x19a2744680d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1035ff260)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc05792f0)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c460881)) (.fork (leaf 0x2022043f861) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf75e725a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1d239464869)) (.fork (leaf 0xfe1bc2782f) (leaf 0x145683504))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdcdb2362)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd219c32863)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10e615428)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c66891)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x11b806)) (leaf 0x13e26c4b81f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xeedd63aa)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xe21bc35867) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd65a5348)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1622b41882d)) (.fork (leaf 0x14224446889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10960b414)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f636c6589b)) (.fork (leaf 0x1d21a432849) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc758730c)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x11e23445883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12f8ae)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xf21d439855) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe2dbe37a)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba36c4e89b)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11462126a)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 17 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3344684d)) (.fork (leaf 0xd619c31843) (leaf 0x13683c))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1622bc568ab)) (leaf 0x1b627c4d893))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f63dc79873)) (.fork (leaf 0xf21d42a835) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe45c1380)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61b435863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xca58d240)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1322240c809)) (.fork (leaf 0x15a2444688b) (leaf 0x151872))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xffdf825e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e2344668c9)) (.fork (leaf 0xd219c31827) (leaf 0x125643484))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xba56d236)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x102a03) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf1ddc256)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xde1ac3384f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd95ab248)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba15426845)) (.fork (leaf 0x12e25449883) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10ae0e41a)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 11 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 25 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ca1a432845) (leaf 0x11de34270))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xb255d2b8)) (leaf 0x17a2744681d))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x149862))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xea5cd252)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xda1ac3282d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10813f) (leaf 0xd1d9c336)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x105603262)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a433849) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc357f23c)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x5702e)) (.fork (leaf 0x18622c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12e8ac)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3946686d)) (.fork (leaf 0x1021c428831) (leaf 0x1448d8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdf5b736c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023f44087d)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x110e1a268)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ca19431845) (leaf 0x1378be))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ba36c668cb)) (leaf 0x17a2744d81d))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21dc2b837) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xe75c7250)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xce595242)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xba1540e815)) (.fork (leaf 0x19a2b44888d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x102dfe260)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbf57723a)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023fc60881)) (.fork (leaf 0x1021fc2f83f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf5de4258)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1de1bc3384f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x102145) (leaf 0xdc5b1360)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb215c2a853)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10de14426)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ca19422825) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xb6565234)) (leaf 0x1be2844f897))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021e434859) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xee5d5254)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da39471865)) (.fork (leaf 0x10616d) (leaf 0x141852))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd5da4246)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xde19c17827)) (.fork (leaf 0x14224447889) (leaf 0x15787e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x108e0a264)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1d21c434865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc6d8623e)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x640a813024043084)) (.fork (leaf 0x19226444809) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfcdf23e2)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1e61cc31833) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe25bd24e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1be35c4f897)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x113e2026a)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 21 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe619c31823) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc5d8b3)) (leaf 0x17627c4d81b))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ea1d432855) (leaf 0x14785e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe65c5250)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x121812)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x19a2b44688b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1308b0)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e234466891)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13b846))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbd5732e4)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf3de0258)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xde1ac2782f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdb5af24a)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2644a893) (leaf 0x63e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10ce12422)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda19422825) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb4561234)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1021e43b859) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12a8a4)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x123896)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xda19416825)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x106e06262)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf21a433829) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xc4d82302)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x72064)) (.fork (leaf 0x13224444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfbdf025c)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23bc678af)) (.fork (leaf 0x1e61d439863) (leaf 0x14968b514))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe05b9370)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x17e2bc4f88f)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x111e1c268)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 24 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 27 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be3446788f)) (.fork (leaf 0xda1a432825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ea3cc728e3)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xee1cc2b837) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x129822)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21b43584d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x122894)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e2444788b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x103e00260)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21a433865) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc157b2f4)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x85)) (.fork (leaf 0x2022043c841) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf85e925a)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021c436869) (leaf 0x145e84506))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdd5b3364)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xde1ac33863)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1348b8)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 12 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e2344678c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0x13a844))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb8569236)) (leaf 0x1be27c4b88f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3ec798db)) (.fork (leaf 0xfe1ec3983b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12b8a6)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3b472865)) (.fork (leaf 0xe21bc3582f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x124898)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x720dc1a833)) (.fork (leaf 0x16228448889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x109e0c416)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc8589310)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12620c09803)) (.fork (leaf 0x15623445883) (leaf 0x150870))) (.fork (.fork (leaf 0xba15429845) (leaf 0xfedf625e)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc718d3)) (.fork (leaf 0xea1cc32835) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe35bf37c)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f636c5d89b)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x114e2226a)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 28 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3746684d)) (.fork (leaf 0xe61ac33863) (leaf 0x115623444))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x17e2dc578a7)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63dc798d3)) (.fork (leaf 0xf21d432835) (leaf 0x1468dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe45c124e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xde1b43584b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc9d8c240)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x12222408809)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xff5f73ec)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x125643274))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb9d6c236)) (leaf 0x1be27c4781f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1f61ec3583b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xf15db256)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1bc35867) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd8daa248)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x20230440841)) (.fork (leaf 0x340580a012223846010) (leaf 0x2b7))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ae0e264)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 18 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 25 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e32c4784f)) (.fork (leaf 0xd219422825) (leaf 0x1388c0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb1d5c2b6)) (leaf 0x1ba2744a81d))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23d4798b5)) (.fork (leaf 0xee19c2b837) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe9dcc252)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be35c6789f)) (.fork (leaf 0xda1ac3284d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x10113f) (leaf 0xd1d9c244)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x19e27c4888f) (leaf 0x15587a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1318b2)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d21a433865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc2d7e23c)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x5602c)) (.fork (leaf 0x14622c41803) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12e82c)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da394668ad)) (.fork (leaf 0x1021c434831) (leaf 0x144858))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdf5b724c)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023e440879)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x110619430)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(inc h 9 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 13 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xca18c22825) (leaf 0x13783e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1a233c668cb)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21dc33857) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe6dc638a)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xcdd94242)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xde13c1780f)) (.fork (leaf 0x19a2744888d) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1025fd3f8)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b635c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11d88a)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14c868))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf55e3258)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e23a472869)) (.fork (leaf 0xde19c2782f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xdc5b124a)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1a233c2884f)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10de14266)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca1d432825) (leaf 0x12163b272))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xb5d64234)) (leaf 0x14227c4b88f))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021e43a859) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xeddd4254)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239471865)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13be704de))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd55a3246)) (leaf 0x1da2c4568ab))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x7e0dc17827)) (.fork (leaf 0x12223c46889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1328b4)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d21a433829) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc658523e)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2402803004003004)) (.fork (leaf 0x15226444809) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xfcdf225c)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1e61cc31853) (leaf 0x14585a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12781e)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x17e2dc4f897)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11361f26a)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 6 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 28 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe619c31843) (leaf 0x11762744c))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc5b8b3)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63cc718b3)) (.fork (leaf 0xea1942a835) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe5dc4250)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61ac3184b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xcbd9031e)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xba1340e80d)) (.fork (leaf 0x19a2744688b) (leaf 0x152874))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x130830)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c234466851)) (.fork (leaf 0xd219c23827) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbcd722e2)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1021f43a86d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12c8a8)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1bc3582f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12589a)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xde19c27847)) (.fork (leaf 0x13a2644a893) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10ce12266)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 7 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1d436865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11a804)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021e43b869) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12a824)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1b43582d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x123816)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x14227c1081f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x185703604))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x106605262)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21a433849) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc4581300)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x6d05a)) (.fork (leaf 0x18628c41803) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfb5ef3dc)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3345686d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe05b924c)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3345688d)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11161b434)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(filled h 44 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1a432845) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f63cc6d8d3)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xee1cc33837) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xe7dc838e)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21b435865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x122814)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbe15c0f817)) (.fork (leaf 0x19a2b44680d) (leaf 0x154878))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1035ff3fc)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e635c69893)) (.fork (leaf 0xe21a433865) (leaf 0x13c848))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc0d7a2f2)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x5)) (.fork (leaf 0x2022043e841) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf7de825a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d239454869)) (.fork (leaf 0x108a0f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xae12423843) (leaf 0xdd5b324a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xda1ac32863)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x134838)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 12 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c66851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb7d68236)) (leaf 0x17e27c4d81f))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023e47b8e9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x12b826)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xe21bc3584f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x124818)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1a224446889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x109e0c264)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d21a432829) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc7d8830e)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11620c05803)) (.fork (leaf 0x13623445883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xfe5f525e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f63d4798b3)) (.fork (leaf 0xea1cc32855) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe35bf24e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be36c4f89b)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x114621440)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 22 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 28 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xd619c31823) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1722dc5a8b3)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xfa1d432855) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x128820)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xda1ac3184b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcad8e240)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x15222414809)) (.fork (leaf 0x19a2444688b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xffdf83ee)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233464851)) (.fork (leaf 0xde1a433827) (leaf 0x125e44274))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xbbd702de)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1021f43d875) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf25dd256)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xde1ac3382f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd9dac248)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xea1942a845)) (.fork (leaf 0x1a625c49883) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x133836)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 11 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ca1a432825) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb2d5e2ba)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xeadce252)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1da1b435865) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xd259d338)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e27c4788b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x105e04262)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe21a433829) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xc357f2fc)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x6704e)) (.fork (leaf 0x14624c41803) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfadee25c)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3945686d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148689288))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdfdb824c)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023fc4087f)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x10aa13) (leaf 0x110e1a432)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de344678c7)) (.fork (leaf 0x1ca19431825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1be36c678cb)) (leaf 0x1ba2844e895))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfe1dc39857) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x10114b) (leaf 0xe75c738c)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xced96242)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2b44e88d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x102dfe3fa)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbfd782ee)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023f460881)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12d82a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23a472869)) (.fork (leaf 0x1de1bc3382f) (leaf 0x145683286))) (.fork (.fork (leaf 0x109145) (leaf 0xdcdb224a)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x20238440861)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10e615266)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 26 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e2344678cd)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12263d272))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb6d66234)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021e42c839) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xee5d53a8)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca38c62865)) (.fork (leaf 0x10a16d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd5da4346)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xee19c1b827)) (.fork (leaf 0x1a224447889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10960b264)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d21e434865) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xc758723e)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1922a444809) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12f82e)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe2dbe24e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x14227c4e89b)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x113e2043e)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 17 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 28 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe61ac31843) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da394668c5)) (leaf 0x1b627c4d81b))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ea1d432835) (leaf 0x1478de))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe65c5388)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x121892)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19a2344580d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x101dfc260)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e234466851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbdd742e6)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1021fc3d877) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf45e1258)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdbdb024a)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda1ac2684b)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10d613266)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 3 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ca1b432845) (leaf 0x139842))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb4d62234)) (leaf 0x14227c4d88f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021e43b839) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xecdd2254)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21b42682d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd45a1246)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x15a29416825)) (.fork (leaf 0x15e27c4780f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x107607262)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1d21e434867) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11f80e)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2102202402803004)) (.fork (leaf 0x15224444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xfbdf03de)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1e61dc39863) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe0dba24c)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be33c4f88f)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x111e1c436)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 24 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 27 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be3446784f)) (.fork (leaf 0x1ca1b434865) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb0d5a2b2)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc33857) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1298a2)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21b43582d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd0d9a244)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee15c1b817)) (.fork (leaf 0x15e2444788b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x103e003fe)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e636c69893)) (.fork (leaf 0xd219c32849) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11e80c)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7)) (.fork (leaf 0x20220430841) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf8dea25a)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021c436851) (leaf 0x146685286))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12689c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xf61cc35863)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10fe18268)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb8d6a236)) (leaf 0x1be27c4b81f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3ec798bb)) (.fork (leaf 0xfe1ec3583b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xf05d9256)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea39462865)) (.fork (leaf 0xe21bc3384f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd7da8248)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1a228448889) (leaf 0x2b3))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10a60d264)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x107169) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x120810)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x14620c11803)) (.fork (leaf 0x13623c45883) (leaf 0x1508f0))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xfedf63ea)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xea1cc2a835) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe3dc024e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1da394568a5)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x114e22442)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x316c0028c5c84cb25ac63487eb18d5096e68688a71a1d09564b68d6d094e35ba0ddc1bb12d9094e6d680d91b5d04ee6da80091b6d04de0988ad90276092c07c8ab4826304dc12980930261094e1258ab281272a6c0498a9c84a3313c1768c4c849b25ac0cb80b30fce21ea0c8c96d07ea06420e1c15b0392070a125caab0bca2ab2124c089010106e644681b8843b0b9418782c281571d5c3aa81828147259436f80ab014602da055c965043a02ac36f424785d61132122c9990459090e1278145045d09064b684a507fe10e211ec45f08c202d211dc0c3018a02c2052c649014a191211cc06500e6114a119c4fb07fa13da112c88112d5088e04880e68443051c0d5421d8db6259210cc49513a2123a10ac2e308be081e22b89b508a1065e42f8196840b1f8c05941fb92d621743f1887c83f325ac2fc885f10f906ee0dd896883eb26cc0e041f397222e9a0f8cbdb04aa2f720f6c5d70e9507ae20184c5091906ce49981b2836325940d889b5031107a624689db092103566be80d51afd06be4b5888d035d079667183c519c9078e65f8cce83c334640698d1a839f365c0e741af92d61f7c0d741db92d61f7c43f40d781ae36820e7c0d71b3d06fe0df8968838b0b444b641bf872a271c1cb41bd9aa6118c6aa41bb9b1614346c641b99012284c40340d79b36035c6ce41b792d622340d741b592d622343ef81ae836724dc4bc41a592d61f7c0d241b1838a25920d7c96b0bee06b644f887e835710f44e3843e835323ac0c9896c834f114c4e68454834b25ac42a88991109065e42e80b2829f053c4b6419585320a1a0c9c3f5092506464b68439088201b422f80b482fb0c340be418f92721d120c6c1f7050d062e1e183bf016906260df8964830f249c474894e830b02440754183907220cc05b417f87ee13da0bec30b016105ee0898115016905e61e8808701cd05de6de8dcc8213042461d4175821230e20b9c109186d05c60848c3481bb03745aa416f81ba2d4a0b6c0dd16a105ae06e8b4e82d303745a640f381e62d1a0b3c0f3168905960798b4282b303cc5a0415781e62cfa07ac0f51651055607a8b2682a703d4592415181ea2c8a0a6c0f5164104f60058b188277042c562413782162b0a09ac10b158104ce0858abe826302145514105820a2a4a097c1051521041e0838a84821b041c54140e594ea04340728a66823b04345314109985e00046184103837a259207ec0c710c225a4043808081eb2c740658b1e81e72cec59e80e18d1e05944b240df965626bc59640dd969203445a540db96122c1c4d48ade814303cc579400b80162c0c57980db001603e40858b0301422ad45628ad70016042c0428b0301422c145758aed15be2b4c561811d1565036e56489a7159502865798aab133a2ab2005c12f0142042c56380f91572042455481051532037c06e80e101ea03f406d800b1b963724514400b801628da06dc0db148903f607e8a4e81eb03d452e40e181c229b206ec0dd14f9037e0818a8a8143042c07c8085020a041c56d8add15962b1455a8ab7155a2a945498a850262039406f8a6514ce298452a80a114a504c653a863714e104be08580f9010a2bbc5788adf021e2b5c5628ab7023b2a8c54d89971539043e56f8ac913462b2a086c10d14a202ec529410d81be2952085cabb019e2af207cc08502122a9a042c10b021a03e407280df14ee29e45388a6514ce298452a808514a504360838a868217041454a41098212041c0818a888213041454b410794fe000c5404105951a031c547410381ba03e453d40dd81c2037453540e181ea038452d40f581fa03d452640fd81fa040c6e48dc7144d040e0058a3481fb036c52140f981ba039453440dd81c2037452c40e181ea038452540f581ea03e46e38dc5144903e60058a3281eb036c52040e581ba037c52b40dd81c2037452440e181c203946e28dc3144503960058a3081c3036c51f40df81ba291c06f80e11b8236fc50f40e1801628b206fc0db1475037606e80df1b86370451040df801628ba06eca3d01b7257c51c400b92b628aa004c00913ce002a06cc00913ca002a06bc00913c6002a06ac00913c2002a069c00913ae002a003c0091386002a002c0051312001a068c005130e001a067c005130a001a001c0051306001a000c0011302000a065c00112fe000a063c00112fa000a05dc00112f6000a05bc96112ba25d205ac95f12b625ca059c95d12c225c2058c95b12be25ba057c7cf000d02b634a800681571a4c00340a98ce2000a053c66f000502962f480068147170400340a18af6000a042c579000501fe2a7800880fb0fa4004407b85f2001203cc2bd000101de15a800080eb0a9c004407382fe0012038c17d000901be0bd800480db05e4002406b82ee0012034c1750009019e0b9800480cb05c4002406382de0012030c16d0009017e09a800080bb04c4000405b816e001202cc0b50009015e0598004809702c40024049815e0012021c0ad000901060548004807f029c0024039814a001201bc07f000100ae03a8000805301ac002402780ce0012012c0650009008e02f800480430174002401f8056000200ec0270001006e0028023000d00660028021000d005e002801f000d0056002801d000d004e002801b000d00460028019000d003e000801500050036000800d0005) (ReplayFast.packedGroup 6 0x25da196cbbb179d0cae25282188653133424643238f120c8a193c50f12d90c963c183238d4e1dea190c035025203a218fc963033626b40d0412d92d20b341df82a4825704b40958976815f1ac435780b2814720a441580af014502862c680a0863b0fec1fc80b0863700c4111430982be0ab20ecc30909f62462076c027005203b20e9c1d303b2062a163c3f512d907d64b281f5031109ce1ff8272856b0b1c15a431785920ad20aec15d05590c560e481cd01690c4e04882b8861314344b64033806600b2182c3d512d10c0e4f4803d111e039c180c09112d1061e22e851308ad036644580d90f2a061a17fc0ef132a03a217ec52302c2113217dc12305f3023407542f798f6324209bcc7b192d04be097813685eb2f845fa42f397c22fea132c169179509565db8bca84a72edc5e8416782ce2e9a063c0c7170509465b48b82849f031c5be421196d22df20ddc17704ca2f8a0bbc16904aa2f320b4c16904a62ee20b4c16704a22ea20b3c14d049e2e4a0a6c0c702d22dfa063c157029a2daa040c0c70186021c1058080827b1bc40f3813c81cb03940b3410d81ca2bdc0868211161d055e072815702ee2be206ac0d50375096e12d81ba85e3353c6b042ef9aa2357a176cd4f1abd0b9e6978d4085bf34bc69f42dd99fa05c216dccdf19e10b666708cee85af337c67742d5997e3342169cc9d19610b4664f8cb0858b327c65942c382d6321a084cc0102110b066018108857f2f645f6426b97ae2fb2134cbd917dd002e0058b9e82df002c5ce416795ee055a072c16701ca2b420b3cacd15c904ee6d2813a82ab36946d440c181822e1a08ec0c11709002e060800b1711041608e8b6c818309a40aa816f02ce03040828b3684d304745b84267823a2dba09dcda70275035e6cc80d6837736240dd424b9b0e092a06acd6b01a9096e6b480d482e735940b941719a1605c20b6cd0902d9078668381e104b6344a0f0c1e11a3d05ae625816a82cb31240b24159988e056209bcc43026d0426608810882a3303c0a84133981a04ca097cc09025d09965e48255976a094e5d28251971e093e5bd8169829a2d9a0abcb0d02190536108824f02d2055c5978b0b0299093e5ab8b5884232bd40bbcacd15c1024e530809282eb297c049413b82ea04ec1298db2827704ec6dd417582ee05d41298db082eb04ec6dc40d581aa35ec12a8d7281ab03546c1417382e635e412a8d7082e703546c0417182e2096c68b417183c2348a0b6c16d04b634520b6c1e11a4105ae0b5816d04a231620b6c26718cd05ae1328c7482cb05940b5825118ad05ae1338c6482cb0994639415982b205941288c5482cb099c631415984ca31c209bc13702b20944629415984ce318209bc26518dd04260848159026e307a0acc269185905460ba8151026e30720a8c269185504ce0b98133026e306a099c269185104be0b8812f026e3062097c269184d047608e816d01822ccc0b2411d96ae2d72086c10d02d605640a88b30821b2d5c5ad409382660844049812f021a047413542459aea13246bb421d8002087209cc0cb07f6050409c4243849e05141228242844325b423082208493031c043837701010326065815f0271026e06480c701360ddc0ff8248857b0eec4cd83b4857725ac43e89fb110900263d5800911de22944a941ab835625b205cc0cf0171001e00387b085730e444b442b781b2153215ac00105850ace442896a856321fc4b542af887225b2156c0cb02710aae1c7896885530e4c4b442a7872a25a2152c39912d1034e06983f285470e5c4b442a1818e0202016c0bb005907060e08964853f00141814297888225b2148c43b12d9060621f896c81a303440c041a18342258a0cdc19b12c506760ce8962833f067c4b1428b819619ca144c00705610a1643d896a82a71b1c4b1410788ca11ac4bb403d807a166c4b140c182a603045888b1316122c1c06d811b15e62bdc5718107048f2b2456581358c1e25aa060c13515e60a1412380c1020e2b9456681330422024c097810d04d6047452f898d14c10a1609a8af3048e2b7c571810701832b240608aca833306644b14283861e0c44058422592d621ec50a822484eb2e2c3768b8c84e710040584271801214fc2ab426b84d629ca09ac13515f506ee0dd8d90849706ec6c74247826a2bf2049c093153d08461258aae841f08ac4d8822e836732841ad8ca2831f2f6c3ad8bdc827b1bd40f780b7000a02d209bcc150f52304a098cbe917b627045ee410f994220ec651410b8bca02743a240f985d6115a07ac1b312f2248c48c40f392da0b3c285843881bf178c0c740dd8422083c05840cd89a6091a050c0bb0b0502161e083bd12ed002e06f827101ba03cc0828b3901ea04dc098800b010a03e40858b19160e2c6c564810f01422b2458380cd153502865518ab701422b2c584862d155902865628ab315862b6457580a115fd04c60988ad3027a036c5734137827a036c09b8aeb1602002c58d427196ae2d8206fcb7516e609c45b180df16c909c60828b3502ce05bc0aacb5716bd04160aa8271026a2c04082813715d909c658b813515f62bcc58a8b0913562c1a09ac10515d22b9c087810781ca2b3a082c0e502622b52072c13504e209cc082810704d60392139c093154109c61258ab084d729bc2d88a7084d330840038c2284cf)) (q (ReplayFast.packedGroup 6 0x594642430982ca320a172c8f106950b7e14180b104e60b9215ac9690a160c4a128c34112d5014605e805080670c34019424987f20ba418b422b8616101415a421d87fe0dcc164821c840b06ec12841ef822606120f0c405080e02c20e6c0af0ef5072e2ff879f0e2e0c8a0b6ccf902d900b6029802c814716ac05141c384ce0b7a0d8c14d02ce07cc0e88b7680af33a41cf8cf703c1012e025805b0455010e0218057045506463d0877a8243006400b833a823732844e98ca281671f9410240a9913e16b441540a7913e1912047c74b14061d2203ec32f0242049c11e4059845201241164023978e063c5e78be4803f131c22989cd079d00064b284c712da102425284930002032c05480a70046241c4b4801f00fa25a44b2896d050e077c3d482930e9a1d6c02c407d92da12940a5850b055e01dc11d4059829600e62858091046100de56f811a803f2594263896d094a1254249896512da12944b4826d0a7e14ec01b81cd0362007c01c403792ca25b42528969006e131c0868059003e00e202cc969031602d41bc896d00b2259426381890396040c4b5885512d2062c1bc896d094a023c2258449065e01f41dd408f829606aa02cc08f037d00e64b6814b0a160d6c1a4403792d2005400c8116804700040658965098e10244b684a5092a25ac24987eb016600e4136802312ca131c204896d094a25ac24987eb07cd008e0c8802312d6227a011c2b3111e00dc011814b07d5008e4b280b5062a00d401181b0806f223c01b4023804603a201bc96903de023401880eb00b200dc0df41918386259201bc079006e02c209ac3e912d500e64b28001019600e40a5896c807325b420480b3098e12944b584930fd6068c1f582bb07ce223c0868039016902ce26384a512d6124c3f58135113e0a1201cc03903de00c44b48361049201e40584001881225b44b580b3032e00040a5896d12ca131c252896b09261fac24a83e705760c2429f853b0346064411e81ab12d1068e01a81cd03450fae204896d08be06ac4b443e9856627e41424309898e1294184849487cf25ac44682ba861308ec13b81410611064644781ef006225a44b6808d01d6048408f8059065e06fc0d5814106ee02c208cc4ff09ed03fe05f80ff05fd045e4b6850b059a0642083c1170232041c0bd43e392d6182c1ef413197d604c45e38bce84670dd428e823287bf25ac42a889b04490b961728373062d0f76058823b005903960728351016d0f6e1ce8d3a87af0bac15e43c986020f221eac4c708990f3e2638454879725a416682a48793223c15343b7876e27241da42a592d20a944ca82a8878f0b3405a43c592c612b401d81988783050c1144021804e00840e04289911e0ae20cec117051100960148025033907be073804301d1079e5c58b8d03ce07bc05a43bd833201a40cd43ab8c9227cc32643a9845201ac11543a78b5a19221d2c117023225da15ac37305d20ad21d0c7a306490e4e4b684a301e50e1e02b8043044d046e06d815702362bca050c6070d5a16a405042ab92d20e1c155438992d202441c9850b070f275415c4341913e182c14242dd91da20dc1a3426786820b720f0c34103c106ee1c38266825f0d0c097415986860562049c387012606ec5fd416586860592161c343058504761c3811c820b0e1c08240c781260e1c06340c1870e0302132c387012609920bbc387012605da127c093070e093a12dc093070e06ec5fa4167870e024c0b3414d870e024c0a64157870e024c0ab40db870e024c06d4169870e024c0b48bd0848b091412d40d5848a03520b9c24502e50b9e1c482e685bf0e2416f416d868205b20b8c34119fe05c21cfc3891a550e761c48d2c838b07144b44295852a06321cdc96b0c0a217c142439992da02d411e82cd05210e5e0cc8027033d01ee03d80b4872b2f6c1318bdc872725a4048850b05550e46584865b160d0e3e0498387029a07cc0b3827516f10e3601d83d10445077e28581de83670a4c143416f8366325463b8c7e807f1d1c503874480170e1c0b7838d16ee0e2c01f800a871b0474005438b83a22d8a1c4cd250812349a1c3cb2b029e2cb21a1c34312d100fe08280c0807300fc01c80ea870b031401880e6870709d45b2438185d60dfe262844c86fb258c01884a502960662023c047005e00b21bdc3cd07a625da1b8c88f05750dbe18d8348825b0d8409680b486db0b8c1df82bc82372c2408d8b0686d7181430480b280a301441aac03100590116017804500590cfe253896c812b08f40d34083812a020a0f6c33f1021077e048835482eb2e2c0ef8b8c821b056c23081a681cb2f6c3b28bdc8157060c05581ec81b7039406d810c812705d401e809286d331fc64a436797161bec5c6436581d60094073436192d202341e181be83a32e2c0e88b8c86bf258c05a8315006a0c7a1aec451139611521adc077055d0d6669b8d4686af2ecc5dd4355829608a21a9c29905010d465ed876917b90d3e0a58180869b0ba4226434b89ae25921a4c1fd03fe02c21a3c82b142220b21a2cb8b0de22e321a1cc3d038a30fa1a0cd01060a340a197c45d065d02b649c85e301be02b43a543358ea60cd219fc9eb101d0cee5848b07024604a405a433785d2081a19ac75912f10cce66d8cea8107020c1504331830602dc3e38830865f116c4bb429b8536) (q (ReplayFast.packedGroup 6 0xe8600d801702e903ce4b6814b096203ca15ac4a30925098e13183a0848325b4285896d0592090214bc457136e114a092c2cd052d03961fa80b5047a0b34072411f92d20b3c15a407d80fa049408f823c85f3044c17c419b92c612b40cd44278162014c0e34425864e13fc48d424383ee090a1d0cb7712ca258c5b182750741019e033844c8847080427f83a88553071415442e185c202d21bfc2eb06fd10361ca8174877b0d940c540a392d20b340514373811a03aa1abc89505610d2e070874885d317fc30780e6848325b40a5824080b72eec5ea83568093016c02482a8857b0dcc17482bc81730f0c04b811301710976281825c82d300dc0dd8b81076e2ef40b4834b00450326174840501910c7e0bb840c83cf25b41fa823d069d076e26381a883af0fd4263849482eb2e2c5c681e712c609d44b2817503ad075638b891280530c7c1de802881470c541df82a4812707fc13f4023806e06ec5c083b7042207540118bb302ee024c0ed80a288430afc00243fd8c160ff2170c23d05c2115a0a9c14f0296054a191c7a30645107e0a4825f044d040e3d4810287fb1e841fe441b83c60b5a14dc28d0535075e0eb80b484c301b4113425d84ba089a081c0e10da6040a12ec26104ba02d20b9cd6302e50d760ad846106b9105e5f2815085870c2416144158bc61d2a1afc013002200541af4413995a0932208c09d031e04ba12dc12f04b6063c04e440f92c6129420789628337066c4b1440f8296067a044c351072a02220ccc963094a052c0cc413b8b5a029a072c4a50296142c221400381ca000c12540d781ae04ea206c18f0145102e1858c9887ff17940b0433183060cc42d2834687f7036c10842c399320b06656827c82572c240958b0680472ecc5dd8253004504f666e8cea825f2ecc0bb809d03b604ba044c13d1715003e007800d0111099e1fd81fd04cd05961608164821304240b2426585820b0a0aac1090585035e06b8154849b0934132439f849a333213ec24d1995047608e827c8183030413e415197fe054213ccb9704f10926305839e822f006400a811683e70dcc124400596122c1c002833a825f07cc09743fd8e061dea099cbe50145024e049813287f3075412943f78762062a172ccab05c90d2e0c78be4852f25b414b89ad05210016002834a82d705ac6a54023804607c45f24125824a01f21f9cbfd02a10f566a983d51aa90ede5ca8278827b04f45c643b399520b920cdc03b03350d6e5f2835a874308440ea40418082016c1db438f8fd625aa14ac0bf05290d6e64a8bf9026631fa18bc1d517790c4e0ea825485e732a41728cc68197092c00280e480472ef45e38023179e032a156ccd700ad02f65fc8132809f07545de8bce8067013c05e803285171c64346828a84c72ddc4b2824f03aa0e0c0d8424b97b6098c5ee4247827e0ab20e7c24b039d06c61d9824703610b561d98247071d024e12383b3012509961ad82d483c70d6c0f140c7848e031a12dc247076609920bbc247076605da127c247049d07ce12383b304b5059e12383b302cd0536123814c81b7091c06d41d5876607ca0b4c3b3048e05a2005c3b300162ebc5e240d783aa035a0e7c1d5039d0b961ad8cba84fb0ecc5d6427987662eaa126c35b197908660a082ac83b707c45e340cb97ce2ecc12a40c98a460c4a050c96b0142223c306896b113e076a050c0a1012225a2052c51f042902864b680a50186031418e80bf04f209f43068969059208ec065814301421c3410c832b085a258c06483a112c902961c4896c81470bcc09940a1863a25ac13e860d113e028c25287df12c6028418b40a392d6227c24a848f05ca131c3f5896504a21e8c2d6885f032e029412680a287e325ac3ef82508287050c1f343ef85d20ed2126c6b10d5e09321f6c89f074d01c6038806d03410f1e0a583e68237322c08d41d59b2614946ca413197aa04c20e9c1d303aa0212131c26304be02d20aec14102b90ece5d08203174500a601480b485eb0f6c6a5409d85ea04ba040c09d06ee02020abc3d1076500de1238157006d0e461848c98869f25b4252834e82af0e440ab43b392d20b3c1c443b1822a0faa14fc3c7031602d411e829e844704cc5f28bf883df0dcc0584161876227541d9402592c6026c0c2822303de00c4012413982c204e2099cc05026504be602812e82a330140a842c1980a0b02084cc05021100964b6896307da02c40a08024859724e43848912854725a405a818b05960a8a1f6c96d016205044b6831d047a06aa1f5c03505fd0de61bc896887d30fd425284928453058c22c408982960d24044822886af2fa4098818f06ad0f9e285822887ab11c423980b4814725943f480a2879f2e2c37f8b8c87771dfc3c58978816f001405b439f8e1a0e821bfc37f098a019e03384568627058c1ea40c1862603041ce8b80818303045cc439d97162e345bc89bb16ed0d6e65b8cb506f225a21a5c6610cce02da1a1c32709d2246a1a0c80d06062042066c0cd09a60bac4ec844e862f25ac307819705090c561bc896883bb08b44cc822e83ab07540ee818a857f2f6c12f8bdc84d30afc1348bdb17ba2f4c4e08bc685cf0de41124267828603220b8c26705cd05660b882e6826704cc0ac411d823a2e62189c0c117350b9e1ce82e682d70e7469e416582ca0d0c0b58c888617) (ReplayFast.packedGroup 6 0x4be0f2813c816f0e5405b40cb97662d8c5e3820512c6032c097414d97662d8c01b8bbb12c605a40a68350888725ac2fb83de86a3088c1ca8bb30886088c05bc351016d113626684108087010c05a4441898a0fa2208c28303d10fe604d82de81bf1c6406f406b96ee01ac4b2408997660ad45dd8b7712ca258c5b28207011108ce20b844102a101ae4b18b6304ea1042004c9370011016628584a500d6052c119805901c90e0e044844d07f20e0c0b4444d83e20222158c2b112d502265e38bcf0446022422142b582ce0ad214fc29f01690b2e42a82ca8897215449c891887df02c40f783ee863b0c74058443f887200da1feccc105850fc621c820687b710e40b343d3822e0cea171c2cd0711049e0e780d681a7049c069429f85c60a7a081c4d304ce1ca4058874b0e92014c08143b7823225a2003c79b000d0e2e05f819486e70dcc01b434786d60892142c0ab068d006600b801905090dce1c5843c818f036c1c580c686c306f417742db9a6e0b6a1afcc8b021e0b4a177c3db05dd0b6e1ed8d4c84d7336c16d425384a609aa005c00b04d509a6129826884e7002c13442459b0a091206acd8501a9073e6c281ce83eb09cc4b4403f83ea00fa0a3c53b028d0d36188804682d306ec0b4416f82de0d320ddc03703750b8604180b083c7134c17040c7818e0eda0e0c1e305b106263e488a3105d00fe0e0818901c21ea401f42b18fbe223444f82b0856f01b40d3417f8e1a1e140bf41cd8c160f3a0aec20902b9051e250850707a60ada088c96b028e1e0c1fe86ab0d5a065c1f8405587c20154088414792da051c4b4896306be25ac1b9889f079e0b9c1b080e482ff1e7c0e640dd81ba05fa114c3f50a460b8c22f8228879f223c0d642c398ee322c08782c2816f0d9c1e780b6869b322c205843e863b0c741a64447979e06ec20c8316888b2f743b28bda887f043c16040b7816e05d220cc3a10009098e4b18b6306ce098a1fcc3f903e10f9e1008cc687672e0421f435d87660c2a170c35d05c105be205816e847b31fc11e43cb862e0fe21dfcbbb07cd08f61e5823c8567223c15943a786fa02c213ec7a3074d05be160816f04f907c60f88222828f258c2528146812b131c04a439f86f22ecc02d439d98fe0efa1cbc14b094a068a1a9c96b0bee0f7a09bcc81026d07be1bb81ee84c301cc1304307817e0d4a114c4c704510ad601b81b116c90a5e13a826387f60c4a11fcb77073d08f6160827d0236325211bc205013908ce1cb8962811725a411982eb07ea0a5c045823d098a098c10e80810476011c16f4233898a0fd41318283010225a2045c523056a0bac1fa8297083a10641c08237047e022c11841eb862207aa106c20d04650ad61fa84c504c6124c141808112d109e61fa84c5060e0ad201bc037076e09e41ce820688870fe411180bd088307c4201443f876e0e2c06d441586260e2c1024297898a0a5a0cdc19b00d20f12208c20706250b9644c82e488072f1c18943e7979e105a06dc0db076e09e41ce83fa873f0ee45c0827903622d941fd41d183760c5c5b2827503a22d8a142c28512d507360e6896a818f0ee4063427d995e09f2185ccaf073d0936657824c83f30c2c0fc43cb8616326a184c30903f10efe1848c9a82a32f9c0a840bd97ce02f208ec11d177d0dd608e8bc08017047400540c181822efa12ac0c11781094e060800a82d305a4129420582d209520ddc169177900de01b820482cf00dc0dd40db81b60812011c167004507ee42a81fa82ff0dd40bf4271853a09c217ec40905f90ee606d81ba86f32f1c0c7819e8227044c04680f0866303040058bc104d105de0bb8410860b0c1407542f792d20efc1e5425f844e097c3a642e58fbe0cc20e8c1d112c908ce2a0823285a302441f3420187660b9408d82f68197027421483cf0195047e4b483d1023d037e3d2868d01bd04662018541023106e62cc81b88233080408c42c583c20e0208cc375023108b60ff81fd047602c414180310059084649c841483f70de41dc83c312d106c64b28b7704ea10f2035c963028a01ac11640798362095203bc07900ee0a220fcc2c505a2046c64c41cd911a17fc0fd81f90399081e01b8210820f05ec08382e3040d04460898097022110f65c083b6887725a404282a48543021c1504439835e2b7a21bc7a50bc600fa0cfcbd317d1046628c811880d701ac037819e872f052c1cb43438a4a0d0a0bfc4fb02fd06b64b587df0359041e083846708da0e9204fc5e5013e04ee3d1860b027510d656f81ae8327128c0c9443392d60dac05982b08053258c0088015006a00a41f5415782ae25a20bfc51902fd10c63ef896a86530a0c194442f85061232216c5ad11461e942f1864683231c5c0c843b585c60efc1da44238c1625aa0b0c2e302c10f9600e82fe877b024421143738c1625aa138c3e504e1075e25281d684e70ef41534219816209cc10c409587ea025217ec20305f90c7e1a4828685fb13d44894285850a04d4159860f111e0722092c96d016a08f409242d581c2058c3a2422192da129411041c982f60dcc05a414792c6051c0e4819e84c70bac17e41b1806e098a0b4c2d50362258a08ec11d171603040828b6516c626e45c64023863e008a0b3c16702d110ae26383e8864717d419140b9811a02e2028c31100a110a600a801102e9)))) (q (q (ReplayFast.packedGroup 6 0xa426283e908461e9411083ed079e0ce417d829e80eb25b406a84c50e120294252821d07d20c4403a80c304ee08ec10c814101c200041fa89650f4a0bac0d5844900721d6c3a7833d07fd01d605283f5086213141f4831105d6061c10e80d50a7614fc048850b02960c7c1a783490462116c03e807506f606dc0c240d5814a11444b640d383f60d1402740c992d61f7c0db80fe814b00044b2896b12c6092463b800116ee063c5e3800b16c604144b2896304ea10f41ba839f04ca2fc41f9830912da34cc08c80a516ee2d8c082896512c609d421e804f07e1029611181bd1a8607946798cc3007d020e09b83170376020a04ac4c501f1024e262842e810b07fc0fe8410810705a4002407999a60794156405596ee25944b18b6304ea0fc4189404d843a07ac06e403392ca1e9463b8b77031e2f1c005815516c604144b18275087a09541cf83f306121c24661896919e600fc3948210803f05b4002c1c301a900064b4896b000204444b680050856075c02a81af02ba14fc1fa814702c6131c0648523003e0c7411d807d07c90016002803315e60ee45b180db066209544b681bd1a6600046798d43076e04445f88c7702aa01e4088804d000101e666981e50452022c1238c8b067606bc0878adf05a604c41f98391049a070c06a816d058a330c1604055818606ca026c293031a183c1ef400d846e04da002c96d059e0f441c44001800a00cc1db800d035e2b7c0f2818f15e60ee45e3825319e6131c6a1811117e225b469983f5037a04342528cc30002334c02683b904aa0f4c063404d86f20fcc105841b038603540b682c501e60b0a000c89f0fbe0e6c384893900aa0b2c1ef860900010016263800518ee01e40028c77063201344b64079832625b2026c3d10711001600283f512d900160888bf100662bcc1dc8b6301b609541cf83f3001a322c0c78bc704a6082c0d78adf021e33cc263896d1a66043466181bd02222fc40198af30772036c12a839f07e60e440f283b70e12063c5e38d43058207040b581c306d20354111816d072a0b145848b070242001449c85e3025202543aa834a801b00344b6404595e62d8c1fd826300f10036006818f00662bcc1dc8bc704a604445f8827918ee055426382eb07ea061c10e810d037a051c0f283b719e6350c699804d092610ac24d8b63014a036c12a839f07e60c240418045010a0e5456f85f7113e0b9a042c223198600fa022c3b702222fc40198af31a8608740068d33098e01342158b63028e0fd408682eb030e124c24d80a501060ee406d8255073e0fcc0c78bc719e609e463b83b904a60554184842b16c608740de81e5198600fc111839515be142c133823b0162011401680e30259020e38489390bc6040c225404d801a099c141403f99a6106c11e8126801b044401f84c707ea124c24d81e90a7e0bac0c3810d06ee030c006821d028e142c0ff831f05ee020c146829b016a0dec04283d906c6034a01fc38f031e00cc579811117e209e463b83f5098e04340de8d43076e00fc661804d0912334c69983b9178e094c0aa81e519e6085c08b8b630676036c12a839f07e60c2420d81c301aa05b4162823d044610d41ca404d81860444049403f888607fc2f1893910aa0ddc04380c307ea131c04182a1075e0e040f180e1009a10dc01f837101d9029619d80a50255080609b820082bb10040ae422d8fc60daa10fc18d0437183c11d83cf05920e2210bc96d094a052c0d1821d045a142c215815f03ce0c4411d828303de020a0fdcaf301b6111a03ccaf30626106403c40e5991609cc08e8cf303ca334c63b810f07b60554169843d0836016c0e183f301aa0b0c1724033806625aa02ac4370b5a1e9436c868b050900ce163896d006602fc14c8055098e043408882870436087c0fe83f9069a0e62019c3b70e1200cc49c87df1132215426380bf05320444143844b05fa0acc09a896d064e0be4086809104360d941cc403382220a5416380bf05320444072803304560c7a072c96d022202fc14c8287076e131c6a18cc317e204340de81fb094a086c10b81a3017203920fdccd303ca043c6458c77031e2f1c1ed825302aa0b4c20d8cf316c610fc12a839f07e60b0c162816d02b20354699417399e6322c63b810f087e0e44196835b00ad05ae0dd81c305e605a406ac2f505de035202bc1e519a60d74162816d02b20bcc02b413d9916102c195412783860bb4162824502da0e0c06b405799ae015c09e40d585ae03540934097812e07ea09ec16b05e2091406b81cf05ae05cc09e83588707073c1b9c2f505ad09ce08e827286bf0ad41ba42d985b20dd20f8c3cb03e2100c05e430b861604ba195c10f04990c5e09b83e68617330c17941bb83ca06ea172c2c502d90ad60b3837305690b6611f83b9076505ce6ae817281ab356c06a42d79ab605ca122cd63048909ae209826a849b104c16b41bb849a0b62098c1bb0261082618b81308403080418541d186560b9200cc1d107050046008801880f3105403c4139841204e20e8c0c703a1082e0b2835e8367082c0d9405980b2258a063c0c70569091e00b801302b602520afc40702be07f412342e5894a125426482e503ae259202fc31100be0a0a162ccd303ca0cca02fc05f058911461fa832a872b06ec5e743518bb61d5c0474169825e05b209ec1bd1a61) (ReplayFast.packedGroup 6 0x31dc0048b65020a00045d980c104d210fc02d826516ee0fc40878cf300fa334c6a18af301320c24014888f00662fc4006801508520cec0f88177073a04dc1268cc300ad003649c802512d600a4447803317e231dc0048b65020a00045d980c104d210fc02d8265007e02641848af303ca06bc56f89650b5a227c5bb83f1021e258c679807d19a6350c661841b001a2c1c00c823d066605b4008403392d6182c0d6402980022ecc01f896b0132024401281af15be25942d687a5113e00245b28b7707e210fc0878c7712c633cc03e89391a860e140148035031600cc075803b0c162fc4661800c807706bc0048963012200fc4b287a50b5a25ac1c28029006a062c01980eb113e0eac0918086801b04140008bb3018209a402d8265061207943d28cd3083600340918086801b2bcc5d98b090c8e00643a18737073a2f1c5ee800d00ad00ce0008091127225ac292860f0186029c2f283ef014a25b2014c009033225b2012c03f12ca00244b1896b078a00ec09f889f12d2024411583d1004a08ec07380f105d2013c0194025807e25943d2800912c60f1409f803b12d6024411583d10476039c07885f70cb60fb40128028809f02fc004896312d20e3421182b0807f25a4004803f12c607fc0af8080807f25a4004800100b225b2004c00902ae25b2004c009127201f46a1852518ee25b469983f5048e08540278af304ce25a44b5821b07b600045d980c104d20cec0d78adf018e016c13289690a1606f404881e5198633cc02f8bf100d60fcc184803f029a0f1c13681d680d7031c0f2800117662fc40c683f3178e0c24196803f044605341cb824a80bf06bc4b587df04a2182c18a83cf03e9013e4b581af12da0fd410a824702f625a405f82ff007a06141e68091060a131c138850b028e1f7c027831500be07342638271053202fc4b6850b028e0fd40ca8307063e0af419b81f30592074c1978489055e084c026405f92d2007401781db03160aa4404404f820e02fc1b8818480732bcc5d981f10446093c011c44508410026004815712d900260d78adf07b606c44b2827516ee330c4b48cf312d600045d9807d1a8624dc49989390a4a25b469981bd001200e40728bf10d4e182c0c8804f077500260008969012225b405283f5037a34cc5d98b77023a016c1398c7704ca07946618cd31a861314045809506fe08745e3845f04760cb419d802303fe02141a4805f04f60d342208bf104962d8c1f982070011008e0008969012202945d98b7704e609940f28cc303be0b445b1806b083a05442498309050600fc04d8af3004502960fe8142813f2ecc20b80b70465026657983b90182259411f805b07e62fc409d87430e6e2f1c5ee83be812f00dc1968001176502361298269031e2ecc060400992da06f46998d4318ee0c2420d81c305da091406b81cf05ae0bd40b68333058608f40458008810f25b428581e6810325b44b18241074d01f608c896880eb06f416b405d82de046c160400b96ee002c4b2404f8fbe22241ab404d851e067201cc7df11da20dc05440338cb609f2004c009044500064b68157000100a601d83d1036a03240748179050e03ec02e83dc804b0c341e8811302fa021c078811503de0a8a008cd4300e9002e4b18b63052d00265e3804e800300044b4400787f607c2000c00b07c61c240008965001625ac00383df0c1e25b41fa843110aa0dc41a9822100120a540084009927210b40ec82fb06420492003c96b00162154000896512c603641ef83530c1e00943ef81a50b5a0dc444480070022022c4b6400785ba002419a8185000e1c2407a40078f1e1b9c3348006804b0044106896c802325ac0058855000225943848939058e0d444b681d9028e00a421883df06a6037c00884370f4a02b41b8860f01c20744012853f098a08840d3838100fa0eb41f5812c805325b40de870900022594005893912d621540c78bc71a862fc45bb896316c609d4082843d07be0d4c06f80110f4a02b43028adf0166081c699804f044600940148541009900a648c81e5006500963d285ad01560622008c96b11360d1a005c0250002002c4b587df0a4625940db889f12da0fd409c84a5044200e4050809f0c16092401483cf05ce0044040403992da04e44b581f70296087c11a803881030ed405a4025800225944b18c77004a322c087811904ea0f6c0d88b7716c60fc4069820904d209941698d4312d607946698cf30492330c5f8841b07e60b0c162816d00e90096005808b12d900462918081013202341e1838507dd002e0008097017e25ac3ef8709014a25944b684a500162fc43cf842302fe0c9412083cf0049002e008810f191631dc0008b77031e2f1c00580d306f2099416981191a8607946698cf307e6330c161841b058a05b403a40d388720d7a04bc96b0022043c64581191a8600045bb818f178e002c0f28cd318ee33cc4b28af3035e08fc16c8cc315be0e7c13282d30836025c5f8824916ca0fc4069841705860b140b68074812f07940088cc319a6043c6458c7700022ddc0c78bc700162bcc16c823f073e0994169841b0232350c67983f305860b140b6807592da34cc0de8004802325b403a80a5017e25ac1fa8431098a0fa41f082eb044206dc44f833907620a7c04b801080eb25b44b580a5094a0fd4218800112ca01d4124817f0142)) (q (ReplayFast.packedGroup 6 0x42400481f9035e006200bc01700d225b200ccadf0071005e0018b7712d6330c00a8bf100022ecc0048bc718ee08f4010896b198631dc11e82c3000600044b48091002a2fc45d98bc7002e0cb405e805500a200644b6402195e608fc196803915be06ba00bc00316ee25a40488009087a04145b18051003225b2001c96d048e06bc18a896b10aa009c6698cc312d207945e38001002e052c5b18105011a047c63b8015007609945f883f30612106c28582f706760244029803710be21746798bb3000a2b7c010802d15e6087444f8205029a08ec219823d0e320b140b68159005625ac18a811f0fbe31dc42a89690a160bdc661801517e233cc0e281ed1066000c04e831700f20122015c2a503160d3416f834901fa00ac1d180e1019900b600b814b0061009e4b4809100a6142c447888d051207d4164823a8043005c18a896b12d2051c28582f70122217c42e8015000a02fc183838b02f614fc10980ef017202d40178027113e06b4019804d086618e431d843b00fa12f4070868d0041005e18a802d002e00c64b5896910aa330c0008315023e00545f88bb307b603045b1843f073e0fcc16182c519a60794645810f18ee2f1c046815505a6106c6798058802f00044b4850b05ee12940d1818b016a0a941c38017018a00c40d782fe807700045d9810501822f1c02d819f01b62f6c5798213071500de4b4806480470274011825a8067024404d82c90069005600a896c8033014c1fc401592d2005430583cf0c1625a40488019037e0b9c44f40158a160244050801500bd00664b489d512d2024401989650002142c1f1815700c60e2416480190142072c01e401998ee00cc5bb896500022ecc139827519e625a4048820303ee0c8c5e380a106de2b7c1b281f516c6059c01b8207049600ec00c804b00d6322c132830900ce0e44038805880830ea402140338142182c4b68033113e06bc4b4888f06020b9c285824703e9007e020801e807f010401f407f8082246203ec20303ee1d12038cc8b18ee043c1b4807080f704bc4b440758772030402d819f0046031a022cbc71766011403a4007800e258a03acaf3013a008c06540499a6625b416d836100ea0122039c06512d101660b6817100b101c61ae830a80b334cc4b68d43037a0162037ccc312d207940e0406b865a01aa036c88f111a0c6a035c13300120c4a034c315023d00ae01580690215011e285836501d60e1c023405985da0dcc024403d807a0ae2024c0490082091201cc2b5007100d60008034802b000400a405380020292007c001001d012e5d98058800f2d8c003404981ae01040e740478a160e62020c11912d100f61d4804a805b25a4048800112da0b4405281ff00820c544b6800112d20244285822705a207fc05180a5007a25b44b4800105a207fc04880a5099a0a0c01681e8807b012401e834d05bd010613b844c807b091c05a402d92d225ac285800105a20b241a4805304da01ac0e28091044e028c016804706aa00f412e8963062a047c3ef89690a16028c42a80b5025a0964020888f00fe20241bd84c1035101ae048800102b6004426681c680d31ea43d0831e80cf043c6458c7719a60e44126826b03ca0ff2032c0910002258c4b682410a16029400783a6801300244b6406385c625a2004c009085225a41d0850b03160a9418a8062801325a40008091014a0b24166817500120df41b38969059a05d406781c508520e844b581570a16062c3ef818303da0f2418a80638002055c4b48091014a25ac03181c505920b3411d8175019e00241be827506ce25943ef818303da0d04447888d01ce00740ed406392d20244285896b05560dc43ef4009847607bc0044061817a088c011820480970a9c1b2804b00f501661e5809e80af183c3058286807f0804041401f99a60b140f2841b003d00ee4b5803b081200fc00084c505d608e40ee8061056d00fe13d803b081213142468311061e0d2201dc0050e2e109401d89650f3e024400083bd0752075413d81f703fa07fc42e885f015e00fc0cb80bb03c2024a01fc0050d1a00fc145404f80ca0184113403f829e097a01dc0010122056c26982eb0076102411c81a700da08bc0ff81fd04f60ca201dc2eb0e2e000401d809102b6134c1a1826108a6101c202803b0e2e0d0c26980010122056c1d4801104de07fc213401180d2004201dc2eb0002056c2698067089e10240488717000a1094130403586920f04058400781b625945bb8275000d00a61b8896a804b223418240198182016c0cf840d0879005e00081df05920d22006c96b026a0acc073400986920b82002c07d127214940048b65001a043c21f89690002258c0cd8c7716ca04145d980c104d2016c1328145057e005c0098d430122090c5e383d5065a105c18480151a62001417584c506fe101400c8031069208bc0328073089d006603881a100c6113a002c1e518ee33cc6698c8b07220934002816d0666330c161401592c60514285840f002301bc113400d92d200940d78adf18ee00245b2810500022ecc0608269087e016c132803f12c625ac03e893919a6350c29281e50122003405f83b107ee00441d8888f060a072407b810102c10046019801117e20a5418a83f3178e02241b683d719860c24125813d02e500464b587df0575003649c81e5004a06bc56f803f12d6) (q (ReplayFast.packedGroup 4 0x1fc1938009071e0aec4b48091001a01dc00e80b0801325ac00a8bf100022ecc5e3801115e617dc56f807507e60ee4046816503fa07fc1018005000625b400384c7001231dc18481bd00e6350c03f83271a660bf43078cf307d2076c5b1809700c20e744b48cc30122017401f801f008a178c5bc808f0f4a008420f807d111e0c0c36686d102a6011a004c17d0325001e4b6815712d6000c4b6800708620aec4b4800f018a01b2003ccc3000e2b7c0d7400798ee00445798001176625ac00a8bf1000e0ee4060823f073e0fcc11e8bc700162d8c5bb832d003233cc004807b00de0162004c01115e600040048bc70072008c18b401192d600444b4850b12d900464b689690002009c04882610022013c0a480d104ae004c00d825d07ea051c0488015017e0e4c0c08291067e126c0e28017074a0dec07880eb037100864b5800305760f7c06f822c801f25a4048850b0042003c01a4027800625a405f896b0122009c0bd80250fbe0aea013c96b000625b403187df005100864b48240802f02fc29f829d0501000e001800117662ddc08e896b002a2fc400b83f300b6002421e83da802f25ac001896910aa005c162801517e200045d98b7704e604240f28cc319a60084034896c804331dc184841b19e6016200cc96b002a2fc40008bb304e6) (ReplayFast.packedGroup 3 0x25ac4b4896d0006000404881f7041e08d400180150122014c0fb82870c1e08ec16483cf0711000e002896b0006227c112400592da00044b4850b012225ac30780090bee181400180050e3202cc15d8371001a0092002c96b002a2fc40008bb3178e004457985f715be01d41f983b9011a0594004896903be2d8c04b806103f2001c307827f00ae1ea41fa84c705a2142c66181bd19e600146998d43001e0004048896b002a183c004827f0bee000c1c7848905760dc408b800b0049003e249819318ee08f400f85e305aa0fd420e8481034d00361b280630081002e1b28040801325ac4fd860f0006001410181fd03fe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40804500010a000008000008000000000000880048000001820040020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40804500010a000008000008000000000000880048000001820040020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40804500010a000008000008000000000000880048000001820040020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 42, 53, 59, 60, 87, 90, 103, 107, 159, 183, 205, 207, 212, 228, 230, 234, 243, 250] 0x40804500010a000008000008000000000000880048000001820040020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j15.mp hpred)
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
    exact (j18.mp hpred)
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
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j17.mp hpred)
