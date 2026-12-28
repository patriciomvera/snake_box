import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x165c3f18808862f0b9418782c2862b354c23a8d548627354c2348d54860b07c44bb4303813204ba180c92b12d90bfe028834485fb195409842fb893a12a44bb42f9933208b217bc963028a07240cf42f5849e05141174037841e04bc01b80f085e71414129822a85e325b425283ff08710bbe22f8461025d0b6e06180c502550b5e24f84ab12ed0b564b38275069d0b4e423885102610b461898966858301a403c8452857f230c4b642bd910225aa15dc49513a2123a119c85f04650ae63f1812c856f25ac42e87e310f909a61348968856b131424942b393660702157c34912cd0ab65c88ba684ab2f6c12a8bdc8557131c24642a988ee25da153c48d13b61242152cd7d02a635fa151c9bf04fd0a8667183c519c90a46506891c850732fc667427d9a32054468d42799b2e09e20aac1551b4109e60aa8d9e84db09b44b4427587c6259a138c2710c9509ce086811d100d09c64f6864c84df0b443e0896c84db0e544e3839684d7354c2318d5484d3362c2868d8c82ab366c0aa8d9c84cf1c7c38e812c84931c6c38c812c838b07144b242478f7a202211ec453139a1152119c85d025908961a689668447055429c414f829e1a144b6421f85320a1a10ec96502c6131c0bb4211861a084210dc3c3077e04ba0dfc1bf12c9085e04880ea84230c2c095420f82260454097420d86a60d6409742099b7a37320bcc1791875081e0bc8c38840b05e461b41fb82f230d20fac179186505a60b48b5483e705a45a941e582d22d420f1c169169d06f60b48b4c82db05b45a341bb82da2d120dcc16d168506de0b68b40836b05b459f416f82de2ca20d9c16f164d06c60b78b24835f05bc59141ad82de2c820d5c00b1631069e0c08ac483470604561419d83022b020cbc181157d065607c8aa282f705ec549419382f62a420bec17d1509061e0be8a8282e329d40c3817114cd063e0c38a62831b259c26282eb068905fe331866512f105e66178001186105de0de896482e704d44308969010e02020b7cb1d026e2c7a0b6cb3b167a0596347816512c905ae59589af165905a65a48149169503ee5848b0713522b7a079c0f315e5002e0058b0315e605a4005817503022c0c07d8ab5158a2b5c005818101f22c0c07d8b0515d62bb456f8ad31586063455941699592269c56540fb95e62aac4ce8aac8017063c07d8181158e05d455c817f155205ec54c816d02d605bc0b9817702d2002c6e58dc91451002e0058a3682d305a4522417782ee293a0b9c17314b905be0b78a6c82d705ac53e416d82f22a2a07dc18102ea03e40bd817d15b62b745658ac5156a2adc5568aa515262a140c9817102da29945338a6114aa03ec529419394ea18dc538418f830205d407c8aef15e22b7c0c58ad7158a2adc0c6caa31536265c54e418b95be2b244d18aca830f061c528813314a5061e0b68a5483032aec0a08abc82eb03e40bf8aa681f306040c3817502e205b453b8a7914e229945338a6114aa03e4529418782fa2a1a0c0c17b152905fe0bf817d02f22a220bfc17b152d05f653f8003150105ee5468135151d05e60b5817514f505ae0b7816b14d505be0b9816f14b505ce0bb8173149905de0bb81791b92371c5134179801628d20bbc169148505d60b5817114d105ae0b7816b14b105be0b9816f149505ce0b981751b8e37145124175801628ca0b9c169148105c60b5816d14ad05ae0b7816b149105be0b781711b8a370c5114171801628c20b7c169147d05b60b58a4702da05bc6e08dbf143d05be0058a2c82db05a451d416b82d605b46e18dc1144105b60058a2e82d728f40b4c95f1471002e4ad8a2a801300244f3800a82cf00244f2800a82ab00244f1800a82a700244f0800a82a300244eb800a800f00244e1800a800b00144c48006829300144c38006828300144c28006800700144c18006800300044c08002826f00044bf8002826b00044be8002826700044bd8002826325844ae8974825f257c4ad8972825b25744b089708257256c4af896e823b1f64003410d8fae001a084c6a1000d041634e800682071a5c00341018b76001a07ec5b5000d03ee2bd800281f315e400140f7800e15dc00240f5800e15d400240ed800e15cc00240df800e15bc00240dd800e15b400240d7800615a400040d38006158c00040d18006158400040cf8012157c00540cb8012156400540c78aaa002205dc553001102de2a88008816b14dc00440b38a5e0022058c301000902be17e8004815b0bec00240ab85f20012054c2f70009029e17a8004814b0bcc00240a385de0012050c2bf0001027e15d8000810b0ae4000407f856e000203ec2b5000101ee153800880f305fc002407782fa001203ac17b000901ce0bc800480df05dc002406d82ea0012035c173000901a60b8800480cf05bc002406582da0012031c13700010186099800080bf02dc002405d8166001202dc0b1000901660578004809f02b4002404b81520012024c0a7000901160378004808701b4002404180d6001201fc069000900ae033800480530194002402780c60012012c0610009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2df20c5c18b0676329a0c5c18b0672324a0c5c317032606dc0c58c44862f0cbc63e4193862e064c1f18c0a862f0a941ee8bf6854b082c1e28be2841706f41e08bcc837b06f419e8bb8837b06b41998ba8835b04d41988b92826b021c0de8b7e810f06d40d68b6a810304d40618087041602020cac6f103ce06520b8c17107d1061e0b88af7030e0cb458741b582e206d418b8af884d30a941344335866a09a2210cd4f1ac1107e6a88d5e8837353c6af44179a5e350220acd2f1a7d104667e8204881f3384677440d99be33ba205ccbf19a1100664e8cb087fb327c65943f983ca321a0bccc0102f10fde601817887e72f645f643f197ae2fb21f7cbd917dd0fb65d78bc28017002c5cf43eb80162e721f4caf7036905c61f4817115a10fa65668ae4834f36940d341f39b46069a0ddcda51b5106ce6d18da8818303045c3418f81822e12005c0c100162e220bdc18f16d903061f481b303e606ec060817b166d0fa60c78b7087cf063c5b741a79b4e069a0aacd9902a909a66c482688687361c1a142a59ad60a9219acd690549081e6b28206840b342c10241fb9a1207ea13ecd0704fa0cd4689427d84fa347a19dcc8f06730cbc63c41e5989607920f1cc4903c506e662381b8866f310c0db432f83160cdc19c8c41065e314219cc33918bd0cde19b8c6c82f330440bc41af981e06ba0cbcc0d032d07d6604819283170f8c0fa833b180e062c60b433b867630921f1cbf307bb2f7c1e2cbc907832ed419ecba506672e3c198cb7b037b06b45b341b5961a061a0d6c32d066206f40da8b2f161606b2198cb5716b10cb657a8317959a2b82049ca610125082652f8092834f08240d383311b65069e0d38dba8413082418b83311b610c5e0d38db8854b0a946bd83331ae50a961528d82840f081c6bc83331ae1081e1528d80840b081419a8d16840b09f469141fb83f60cd468a41fb84fa34820f2c1e503f60cbc62c41fb8672319a0f2c33718e9078e0f181e5065e315a0f2c33918c9078e19b8c72837306e40f1832f18a9078e19c8c6283730cdc63841b7836e06e41978c5283730ce463041b7866e31ba0bcc179036e062c60f41b7867630b20d7c207035e062c60e41af867630aa0cbc205032e062c60d4197867630a20c9c1fb0326062c60c41938676309a0c7c18f03ca030459981b8831f2d5c5ae4187830e078c0db81af1661061e5ab8b5a8127065c19680930326061c0c7833c85f335d42648d7685eb000418b4273849e051417c82f482fb04d40438377010104e609b815f02710436086811d02fa09ca195c3b7139a0ee2064c0c9026a026c1bb81ff06550ebe1dd899b07690eae4b5887d13f622120cdc19b12c502e60a080b887230e444b443a580021ee21d1c8c512d9059e0b3854c85870004161439d910a25aa1cdc87d12d50e6643f896a872f04dc09c438f871e25a21c9c39312d10e561ca8968871b0e644b4415182a20fca1c5c39712d10e1e09a8080805b04cc01641c1838225921c1c88312d5054e0a984e6834306844b1437d8336258a038c00300e1067e0cf89628563001c158437b90f625aa1a3c34712cd0dc6463896c86df23244b6434f919625b21a2c34f12cd0d061a28966836323044b640098012155a0beca15101900f601e859b12c503060d880c116222c4c5848b0701f6046c5798af715c605f40cecac91596183c4b540c1833a2bcc1b78341018205f45728acd032e0cb40498193030e0cf40c78a5f131a29821b7c19d15e60d0456f8ae302fa030656480c115950a560fb8295051106660cc896286b70c3c188812a86a325ac43d8a1505790d365c586ed17190d2e200812a8693002429f8556867b0cf4539419d833a2bea134c2691b210d0e1348d8e8683067457e409381262a7a196c32d155d0cfe11589b1045d070e650835b194506ae5ed875b17b9068e4b5888d056e21f43f2812c832b1bd40f78131000a04ba0c5cc150f52304a0c0cbe917b627045ee417580020dcc18b416f880e131c0b5416d838625920b5c495139e12320b4c0ef131603aa0a7c58d101105361a5896681f304cc2c140a1829a053c4b1406380c6028409540f387820ef44bb40cd99420dac651400b82d60cfc0b4816d02f62ce40b781a3032a002c07c817503022c645838b1b1592062c0798ac9160e033454d40f395462adc0798acb161218b455640f3958a2acc5618ad915d603cc57f4195832a2b4c0d580fb15cd068e0d580fb03462bac580800b16350cfe5ab8b6082d72dd45b9833f16c605ac5b2433f82f62cd40dd81f303672d5c5af417b83660cfc0ce8b0102f6068c576433f962e067457d8af3162a2c244d58b06833b05ec5748ae7031605f60b88ace82f705c40ca8ad482e3067419f834102f605f419e81708683024c550433f865a2ac219ec967067a29c42d78a6e867b2594538805714dd0cee610800718450ce662d800518b90cde63482d118d50cd668682751a1d0cce199896d1ade23946b643339ada129c6b7426984d236344958d8a84d309a44b643319b5a059c6d741a79b6a00246db41a3832a2b640d3832d02ea2ad20cac1a30662024c0ca4331865a2aca049ca9b01262a72197cc4f05da3132132cbdb04ca2f72196caab0bca2ab2195c08901010ca64b48373058e0e62191c7e5111a162c404431b923a21741244319911a) (ReplayFast.packedGroup 6 0xd4220bca0b12390fb62a1894704fd04e60a18138840b0fb420b41b9840a105a0cbc197037105ee0bd8b98889f03045cd441789da105a0f2c4ed1a79078e0f1844f03ca3222214c1e3190910960f18c8284cf283413343ff86b604ac1a5842487c725a428583e282af0c04287413b8276055a07cc6a901f10fe62148962817b02f42434313861e11ea185c30b080a0fe2154cd531aaa0c4c15442f587fe0dcc16482f48863101c21844cb89960a6c1a4431787ce0c5a10bc113042d14de2028407025511ee202847a83f733e40fd441580a600b21b4c3ed08290d961b2836912ed06b609a81ad055a119c5bb405780ae16bc4b24169811605a2278cce904fb13c467b827c8a6b234c6aa41e1971607845c6405b80b6017c115404f809e0174115451b8042007c091436999420da46514365994632841b2896686d30da44b344f392d613cc15cc7e5057102be057812e89ef131c22989cd0a35046e56f811a88ab25ac1ce89f906f5113627f84f6814f113405384548a67214c42b812c861b00341868033062906065f58181178e2f3a298c967060e0632297c96b10aa226c1a8452d83ee0bca237c967029a2724157442585ca0dcc212431582560b6c016417182e2117409842a988de25da0f6cd531aaa0c5415440e5807e010c07241e983d207b44bb43cf879e25da295c4ed1a75099e4b582b707361f941334529812225a2293c9c507291476263844c8a37131c22a451792d20b3428841b1814206c228ac3b713920ed2288c969071a26541c9450f92d20f4404883948a1b223c1cd434f869e25b2280c963095a1402281c4a9000604ba15ec2bd05a90d3e1d189ff069d140601d819889fb057c22644fb828608a227cc12501c913ce279896a89eb04fc11444f38bfe22341cd44e186ce25da24bc1e903da03ca194c96d025a03bc24b42b1911e0e4208bc1170561055e0ab839683df023c1ca41e797162e340f381ef025d0ace1b982c705660ca217ec65305f913060cc806d06f912fe32489f30c99112e114806f045510ae09e8157072d0fe61b982e90855015e02b8966823703ec0da811b15e50e3e4b483f9071d10464b4809109c2142c1fcc9d507210fb6225841084fb112c13e43e7897e0f9a0fac44f03e906e622781b883c7113c0f1418f889e0fe20bdc4bf031d024e25f817a810f024c25f8086818312fc06041bd897e024c0de420b897e024c105418b812612fc227818b197106de04984bf036d0a9604984bf054a2fd20d6c4bf012606b209ac4bf012604d20dac4bf012606d207dc4bf012603ea19ac00b07d90be617c833484d30be4134420785f2081a20bc4c1082d1056260841483f7112c0fd4205889633fc10244f1898234aa276c4c11a5909be137896889d705841cb402b833200ac0cf44e986ae05444bb44e7815604ba272c03301cd138e5ed826317b913864b480910a160e3a26fcb090cb62c1a26ec0a10d0608ba26dc121023e0bea26bc293050913566a984a91aa9134604984bf026a0ab40d6834d16f1133e256848f891e2774248435786aa0d5c4bb41df8a16077a25ec1c307d7325463b8c7e801712fc1f584cf16ee132425e800a899f063c00544c988ce2d8a260cd250812349a25fcb2b01422cb2227c44f12d112f60bd80c08933131424c40f98c12169c07c44b9818a00c407344b7869a2d9225ac2eb0967131422644b192c600c4252804782960662017c047005e00b2254c8db11b204c2253c3cd07a625da214c1c9085111a644783aa886f11a421b812e894709d444d83ba893b0b8c1df83ae82372c2408d8b06893725b43df8811023a06c224bc7bd057d125630286090259121e0288031005903f632580fd0c89120e32985d70c95120614c828088ff239423ec4a712d911ee17382c2812b0bbc11e4083812a020a23cc65f0cba25e222fc44d08aa0b8c03b812e825304a4408436186c204ba0efc09108bd061e5c581df171905c65ed876517b903ee0b880fb030d082601e859701cd024e104803d012511de63f8c9488eb2e2c37d8b8c88db354c46d8d5488d703ac01480e688d325a404683c304d9119e5c581d117190f2667183c919c910e64b1812f07d200d421c44659a6e351a231cb8b0dea2e32230cbb31775117e0a5822888bb2f6c3b48bdc88b70494097445983fa07fc095445197161bc45c6444f987a09bc61f444b9a020f54681412993d6203a091cb09160e048c094812e88931344004438799b633aa041c083070d111e14d8976888b2eec5e74443898e1232082c2bf020a0d3a220c64f13ea1922080c8090202204221fc4a5057510f62cb88e3101110ee266848c8603143c180409b8bca026c322443992c60df44d681a0886f25a416683bf071903e62c680f8886704fc218c15f072d07663de83a483a7074c0ec821a8073258c0e6803903350ace4cc838a837f259415981be86970ffc1a5442b858e0b0a214c147033d109616482c287d307240e6812e87c702441c843dd92c604fc0cc43d587aa25a21e2c9e9007a223c073809112d103be45688af025903a6077899501d10f06291816108990cf66628cd88677329465c433998f6324219bcc7b192d07d60fa833686672f845fa433197c22fea0dec1bd17950cbe5db8bca865b2edc5e841ad835a2e9a043c08717050c5e5b48b82836f021c5be419396d2))) (q (q (ReplayFast.packedGroup 6 0x112a035c2eb00d517ae235821a8bd325a416685e08b6716cc097452785a2124a251c0ab0146128a178c96d02960bc2230c9690a4e0e4a02fcbbb17aa118202cc05f00b20e4a174c37305d20eba1fcc05703190aae25283f884a70ba4202825283cf101415541d792ce0d1c4e8822482a70d9c0a9418797162e340f38963069a25940c381d68bcf0de41d545e18a8a0efc28845df843614422eec20304fd011e0238962893312b424c45d98a1e0b0a281c3e103191386281835d04b50d861b5836082fb0ae41d5409b813605f21a9c3530bb10d8e141840c84cb0ae41cd425786a60d6412b415982b204ba12dcbdb17ba0994275825b06c613822edc4750a9a04c2223c28d088d095e12e82568bb30b7c1a245d5961219a458345d38a42002210ec12b00a608720ebc1d7025d0abe02682ae8ba30b6c07341278242049c097414f8fca053a039c073044d11fe23f849284bb098412e812e8a6b04640a842079ac6081a0a6c5351aa5042605180a90299040e08181090e8d173e02b80550c891736026835908dd172e5f281ae84bf1d9428e825e8b9332b419a41bd83ea06f40d5809c8b8f258c25285c712c50df61be89628b8f052c0cf45c588ba138c1fd433b819a0504227419992c612940a58198834f11642a4417186760ce404e8171000613aa0aac155034d16fe2148c988b6700d40cd41498292113a1d8c5e5076116261698806898317941dc41f3898204ba0d9c1b303e50f1658483c5160d161607d81928af732b42c744df89fe0244115420b99ba33aa0f5cb8b03d62e320facbb3041602742c281f484af137c12b83568a072f6c5ee82650af50fee2d98b8a87ef354c2818d5481130054006808882730fec0fe8138861b0044007830c83c70fdc0f1417982f2078a0c7c3f7031d06ee0bc818e82ab05540dd41b382aa06ca19ac589066916462c48ccc8b1f1624665417b82f61642060c0c10b2106be5ff81ae8b0f2e5c2c744d189a225aa2b6c58712c50ace159896885b315b44b5413b880e04ea161cb09160e16fc09142a585b20b0a0fac2a503e9023e04780b886632f9419845c3814208a2156c2ad0659164e65585928b8316843274149829203322dfc005078916f60f28d4a8b770b6c13f45b997fa06ba2a7cd530a9e35522dbcb950b1d16d623181708b6706545c6424b8132092a2d8cca90b250df601d837c8b5f064c15645ad855a2ef22d5c2ad065d0c0e10d830286670ccc19d45a9990232522d3cca90b26331a2d2c4eb000a05c22b8cb8b171a079c0a08570876f335c278430387760edc16f8302832f2fe40cb45a39aa6160c6aa445b823e116a2cfc03300590a5605f82948387070c63b459b851a0a122cacb770b2a25922ccc2030e2e09fa2cac1b70b290f260fb84d6878f0f240978ce3078e33922cac2ad096e06722b8c6f10dea04c20fcc13f03f113ae5ed825f17b90d0e0a0813084f30d0c13c44d18bee06b644d8382833b15c40ce81ac881715c40ce84d0867713ac19d433589d6102a141c4eb0505021e0ce8086837b06742b881bc841706742b8820a836f06740db42a5833a15c41524135833a04d207dc19d01f50ab62b882ac83ab15c419a400b8ae2002c5d78bc482ab07540aa427983aa09e22c9c4eb197516462b88bac8b1f15c45d5458989d632f22c3c1cb033d062e2b884eb033a32340c5458584aa2f1a2c1c54f028212a22c0c3010afa0e3a2a8c57d0aa115fe10d89688afb02444b442538a46094a2bdc25b12ed0cc61988196876709d444d83b28af3050c2a9457786f20e2a004c3df001115d603a822e8ae7052c2a941d59b2614946ca418197aa06020e9c1d303aa03ca131c5e5012e193a12fc26304be04ba2b8cba1040515be2958d4a86670ce404ec33303e9020604e8377010115b62fe888d0fca0e622b5c3b9133e0eea2b3c3d10acd14ce5848b070cd619a44bc43a5825a14cc1d241b585a210ec4b3411b833a06d408d4569884a326226fc20d04b20d5a0dac4df036903e63f280f8892312b4248456792d20b3c20845658786025c1954563832e2f945fc456186e604aa1d8c3b113aa0eca0cbcc05032d07d660281f4835f30140d743f7980a0fda0bccc0502f1062e602818a8abf282448e455d92d204bc10d82cb0715156e180891c8ab30f444b4437986f225a22abc3f5094a124a2aac39914360e0a044c14b08b20224114446197d206040d584608aa7142c1144551860224a4114454f88e211cc097454d97161bfc5c6450388e6140a066cca1194603341b0451d800a04c2281c4710a0505a602781688967022c078406b89661314035845684a7058c28e424d84a609344bb44d392ce0d144c8814c889f32841698ca287af259c269805506810f3e1eb83ce8183113c060854b170103060608b988a972e2c5c68b7913762dda275ccb7196a0de44b443c58cc2199c09841f983f2101c27543a3901a0f1440840fd8bc603f2052c0a3014a0e2a058c0b1015a0e2a16ec2dd05850dbe4b683a3141e0dba0e7c1cf039625da151c2a30501152616d827e8a8f0244114454586f225a229ec2fd0c9d08b61168999045d07560ea81dd043514e64b5885511360dea287cbdb04be2f721c6c969071626641c644ed8a12059a243c2751136086c19543f384fe269414243ef87e60fbc5ed8bdd17a627045e3447b86f2) (ReplayFast.packedGroup 6 0x25e28f834880ab0f8402a809689831674260411f8552047c1fb44798a0a25da0bfc14d0cba05fc23c44d189a202721edc3db0a69135623a854d09a9199e0a6865d12f103de5ee876517b5008e01180210199037e06e80df089d03d607a80f7089d147600c801b0199135628e818688f3354c6aa814d09aa235c23c46658b2a0b0a2c3c96316c611d42c342ad855a0952323c339198d18e65c086468b6316c421445bf8b7e12f2229cc7f08a516b62d682ac88a718e4229466387b20542274c3d909d10e76447839c8b1f12c409544bd8af612f42c7425584aa158a19ecbb30ca509f619e827c828f258c2528146812b131c04a42ff92ce131417f466185a2223c1cd46338c662ecc02f43e798fe0f9a32fc96b0bee14ba19bcc81066d15861bb856080f30b441cc407380f201ca01cc963095a00e232ecd5311ae3552066c0cd12cd196608d861b16c918a61a685878b0a16aa2aacb770c5113461a185aa88a7163c6468c94883b0cbc04e42ef806604aa045c969083a0bac1fa845301160bbc26283c105ea020416d802f07fd107626283f507820d6c0408968883325ac2fb888d0aa908fe44684d0846316e42b4408b8a46161c17583f508a6107420c84b5046e08fc04582308b0f0fd426283c109260d6c0408968868b259c1aa83d906890d4e1a9812e8983193c22084c08237046c2db85870a96064a32bc5ab066105660ac89648ca70ab42b181970c9b095431e46498c6e087c57946478b6e132407d415987860efc0ac46458b561324197464392ce0b7c2c94453898a114a320c37d00da14021ebc96706b60f5a17fc2eb07c20bfa31fc5b90c3d0bfe4b3835b05fe04aa31ecbc70b5518ee2cb888d101503ee07d85b70b0e152c2c246298c6e2e042c3861b16ca16122c8c3170b5a2d941a6862916c513be0ea84ee810f18dc043458f995e163a214ccaf0b210cd6657833487fb10a41fe46398852326a212c42507f90f9e2128c9a835f2f9c0d7419797ce065a0bdc17b177d002e0bd800a818303045df432d8182002a0cec19d06590cbe0ce832e862f06745de411b82360c5a1d2c11b07cd03ee07d831686f30e94096430990aa0de204cc855013100ce1848032820f1ea42f281070c9d13be1f784ef02f118de07d83e68c6b25a41e882cb071d18ce5e381ab0c0d044e0898631811a03c2317c17b1766002c5df83ee8c5b2c243358b0681d70f5407546198c32259a2efc09109e9145e4b483bf0a2d12ae4b483750bbd07ce4b182cb095a07ca19eccc312d20cf425542678ee6099a240c0bf090118ae6a98d5511b211c45c58b8d0b5e0d0c2d189630dea18a62338964811f09441e1808e8c4f02442a9459392ce0d7c1a243398b26323419c4625813a13962d7854d0b490b3e4b483d1059d0f2e2ac83ca889b02441e884e48807100c2a082010899188e29b84b485e7024417946218366150c0aa444d86ea113230fcc8d12ce0ff420081c3084918760ff81fd05b604ac1ad80310829045608a803501e112ce08984b286f30de41dc83c312d10d064b382e5061e0d0230dc96516ee0d342ad44ef80be16e2205c40b065d0a46204852509de0a422e6c3070b990ff61fe8c8d1931186602a84cd068118564b482c50c29185e266848c8327046c0c94111895a124a04bc113012e044230ac023003a177c4b440ab814602ac1dd455b970216da26fc96901e6144222fc5f715bd05b6048822b09be156a012c02508be05b2145c28b052e25da309c3d10b0107c60f886ed12c50e963e287bb0749181e5e98be88aff234446a8978836306c44b643bd87b20ef42b543438a9a0d0a230c96906ea13fc23041c7809a071a04cc0990afd14661ef8976889b146422641b1814206c450e8370854b0b1415241d183a21bec4b141c58c0e08bc0348075038918464b38c8d019a10022b3c96b111a159a306c969043611820acc1d302b1181e036806503890ad620482b48c0725ac24a856785720e621f1c3d307c50f762b3896885c30f744b1420d8042008c4b38307041a0b8426284d28c030d6c21d448d86b61232019c0c5006610520e2c96502da264c0e2434388ea0d0c0c343b585c60efc1da45ff9016283c40745eb8bd60e522fdc2c900b10f5e4b383e105d60f5a04ac3f5012917e622c828689570a8467440db812208a42a884ff1239023e04c808e81b3036c56f40d581aa03641c841c9880e12320a3c963028e07240cf43c185d60f02205c11b09550676205819d12c515fe00f80190a8a15fc28a45f581ea03b41e2417b82f62e2c060809316ca2d8c4dc8b8c82b305644b2421d843a25921a9c35312cd140e28189668b9b17344b342ab8556258a12fc76904bd02f618880bc8b5f007400c81868b2b008c00f818687bb00ec1ee44ed92d20b2c1df838c804f0d14013834087970f2c4b444ab8b2a16ba112c967044a264c1a242f192da142c4b682c905e1114e22b89b708a50f8e25584ec859f25a416783e287970b1c1c843138306039a052c0b1014a114a16ec2c505b907be4b48505079607ba0dfc2c7062505de22c828482b306fc0b6804d02b100960b6802502ed0df64b184ad06f917ce4b3804d01ca075a2f8c96906e60b1c1c5427383ee09ca2f7c96704ea0b544c9822488fb239c23e45af96ee25944b18b63069a16ba2a3c4ff0402151a2f6c20109fe)) (q (ReplayFast.packedGroup 6 0x67a197c1970ac614cc19744e1801a00540d344d9880625a226bc7a90f420a12268c60f0c1609fa265c71709ad016e1ca846b00b6139a25fc5a709a2037205dc07b016602ec4bb44b7896e124219cc0fb088a158c1988bf1065e251c2798ade862f0ce418b42a98a9e0484154449199a619fc15083630d0d120e26281c885c3258c25682e080d306fc29b842b05dd01960348065045901b6036857487631c240488bf10a1e2ecc57986370182181c2dc8cf30bda350c2e4435f881213140b542718a6e123212dc06900ca089a074c03f008603a2092c4bf0762193a088c45909f604aa05bc4d9016e132a057c4e106be096a047c2710906023a001c967098a155c69882a119a60d8c1b483e3012225b41758c8d066a16dc63b838706160d141e8803b092204440fd853f080e09a416d8d531aaa0aa40788003024a160a013c225004e02ba2eac46912d512ce44680ea88ab02fc2594025852600920e6c035039a0682226c70903be0b2422c4169889a11ac22c8169025d0e764b58455073a039a174c0350062086c17445c78e1207f42ef450788b2141a2bfc2db01e101d64b181450a16171c03a8226823304641e680f087c714ec1f144fd898e101c27e457995e62ecc2d68563036e14ce07b85d8894b07f42bc425195be07d20d7cbb30b9609440d7432d823611143848bb283570cb41f781ab176603021e2c5d50c5a14cc2bf88cf0789011e4b184a5008d07765b281dd12c512be4b18977039e12bc0cd45c392da258c178858e86df0dbc29485c28b530244284822a87f709ac20741c38b6e32320d9cb7707f625920aac67f12d1047e0d9854302a9045e147811681bb16a426481c30b4d000e00180dd0a9e047c31844659a8619d2186c05106190fee4b18b630c5107762b181dd0ac616b41fd819c840f081c6a184648d1b183c297467b85ea0bfa334c96b113619a219accd30ad20a8423b83351a6225b42e4867b09e10fee2fa83fa8ceb25b4699826b0d090ef617583bc866f150c101877504fd0c5e19b84c9062e19d2246c4c509191a2e26282eb09a519d633a86848a6b0d7429a46898d1219621dbccd305420eda344c23f15bd1a1e0fd868586d209a2340c0fb088906b64b5860f035911ce319823081e7024426f850501e50ca64b688e30e3203e4194440d8c6e0cb40dd842501f634c44b68cf3088a158c2e48d531aaa11b4239833b19a603ec222856307ce18dc19681bb084a103467984f108ee32322c3caf316c616142c386648b93334c1b184530b910ce619b83388ccb2bcc2d586650c8919c62bd856919190ba6174812a8caf1c5c1424653862e0da42d3867504d1191e18384c50d0115be09f822c84d315bc295826889e30a8466985b10cfe07ec0dc85a709e1134601180f50b221342310c5a70b2202722e4c369083619fc17c81fb0b921882278ccd709e2191c2a1863c83cb0794134c40f04d219c231ec5bd08420be431e81548c8f16f421082f9036618f613c8639881e081c32b84648b93170413c44e58ac613942d645c18ade103a1d8c2750761002e0bd800a8b5b16b412ac2550c7a065a2c8c0230a3a13aa264c3370c8d0f9632a85c082230c1c088431785420c5a156cbb3055a194a14fc29f0a3e0f921d2c3a509921962214c5550c6e18e2103cd5d040d09a66ad8268881f356c10342f99ac60be2206c5c908190cd619a840c862f0cd42074181862e060219cc33908510ab62c882ac867b164419e466f8cde25aa322c645081516460438590860b2e2c5c681eb0609126629b8498810f021c32c4499860e12620adc01f0036056c04a46838e3603ba340c5370221058e64685b6804b259429181630496009233ec5430cf919fe66982a1070d0cf619e84670ca50c0e29184c505d6009c18144438a6e110a18cc8e30f7a0c6233ec3f5087d19ee28e80df0b4519e6175802682c3148c188835b02c2188a11fc23f12d519d631281fa8caf09ac69846258542082a128c4e30cad07d65d98b63178e0cbc4b1862503e9050e0a181fd072d077628d819c82a707740a9424b8a4607dc149816304a2092a329cbb316c6046c5dd8963033a04d4329465b80a61162329c56309c62ecc32985630caf117426a433386760cca153c4cd054d17f6027812e896f16dc25b857a81a325ac06980d10bfa068a153c35b054d193606483fe8b8b16fc09744bd8af612f4011851d09d6158a25bcbb30046147407a84eb0ae2195a0d7c5cb0c9a06ba047c65b011e0fea156c5c50cea0ab425b819c8cef350c210467584aa17165e38bcf0ac617143294659874a1962046c969011a0f0c1c54673859a1042338c2790c4119be24a85388cdb0c4420a40fd913603f226cc4d90cd9015614c80548cdb0a6c00440f392d203cc253838a843f02fc10f44c98992046a335c79b0f4e25e2334c49506a1112601e880887cb0f9422444c98992156a043c0fb0992021a20fc26b0a550fc669b83f083cb079420f452b8a56107a1f8c52b1a990cb619683f083ab07541f843ef865a0fba005c00b07dd17ae0ea83ee85f3361417c42699b0a09a213ccd8504f1130e2f58968812f130c04b41678a76059a2dfc311005d067618b819c8b6f16fc4b3431782360c5a283c0830255021e04385b685070a0c207447d88fa124a250c3d10ab9059e250850707a6059a1a4c50b0a2d) (ReplayFast.packedGroup 6 0xd344b1870904062e2c505871b0e3225ac05a82b9021a060c06d88ad0cdd04364b582b912d2024444d839c816b1a344b5407f870201fc27a804f0afd029e42a896a812b25a4282822b016a0e52019c977079e0db41ed402592d2142c0488627067e10b405a8392801325ac00487e50fc60922004c46712c602540198343004a25ac00483d5171a11a405388550079029e4b688e30f7e202435b8811023a126c47e8370812b00944b583d50bce1f943f18248806725ac01987e50fc60922019c00918ee152c3848bb3001605ec0198af30852017c0c7846716c616144b1802109aa11745c68b8b03a216541618969004a33cc4b583cd07a60f542d783c70122330c0ed81e1012a25dc079852d04de0b345e3896d1a62111421e81af15be1094332833108a60a0c1b4810d0c162fc40fa84c9014e082c2a081fb0c5616542d7896919e6259c09b896b10aa05f209bc3b704361c240f283f101221314698850b094a0fd417a82db085e05f2053c969004a25ac661800918ee0f541e983cd03c22e345c581db012a25dc38480f30a962ecc005817b00662bcc214805f031e119c5b1858512c602442968bc7088a06bc212802109aa11740e8826f059a25b421e8adf0cca0cc41f3810d0c162fc42298595058613441008d43014d04364b583990a26128a04ac29b004a0f544b5853f012a0e6413a8096812b183c3058280806725a4012896b07aa16bc2ca821b171a2e2c0ed81e100660b444b382df011500ce23485e70066215428285e10146144c1d74033894e14fc14f402584061c244b480910b5e165410d805d08ce258c2a685a5098e00940048c771986152c5d9817b0016350c086802512d2119c4b1834d00660a4c0408253043a259a019c0a512da350c4b480910b5e165410d805d098e00945c58033171606945e3846712c6008c4b480910b5e165410d805d0a9a169404a8716806700cc2048405026e0b6c38b8549050e122c0d48108826f16041c68545082d04360c38343049603d45e38607031e04dc505809108120fd4202896d05b613cc47187bf041204cc4b5810d063606c42a84137826e16bc4b48595043602441368411007a189c1d683a90846115a09bc96d1a6218ac09b846712c60d0c4b687bf11c6061c1258bc701ea05046a1854d1716057c0d284f7095206c42a8834f115e22b4487866882bf16bc23389630a9a169404a8716826f1c5c058cc7717e216e43388cf303d9029e679800918ee330c4b484670e12152c31584e71a62124418b865f04a102963398968812b18ac0048c770a961c245d9800b02f6181c0c78cc312d22fc414385b912d633cc273860f084a19c4698852f092100ce0108969012213dc0528095015a15142b0896d0b0204cc3418416804b1c244b480910b5e165410d805d001231dc1e38cc308ce258c1a6854d0a962ecc0bd800b16c604dc0fe84a512da34c431588e30066176c1a185f508ba02c42a2896b19e60b2c6a184c702be00940538bc7075a1c5c303871b17e2087c0c785b915e6109419c85c885971c2404884a512da07f420480611416036a058c46712c616bc2a6870912d202440fe84a512da238c0198343001e004c058815f0a6e13da148c67103db1094248405d92d213fc1ba8394806725b43df815f080e10c423a84f68013259c4b480910b5e165410d846107a217c45c68b8b03b6078426683070066116425582d30ac2002418384cd0b5e165410d8709171a2e2c0ed81e107020b2c1158229030e097402e80610876124c29d853f09d20bea004c38f0b0214142848009060e07b41af82b50a7e0bec26d84e88013061c16f831f0a7e0a6c004843b05220a1218fc307099a25dc1a242d389560c1c4b480910b5e165410d846107a22e345c581db05a618341c5855d06be0ad4282853f05f60c7c26d8662895716bc4b48595043602441e885f10066116418384cd07ba25b423389630a9a15142bb855d04de13cc009815f0a6e10c427b847d08eb160c0d8441592ce0e8e1ec851885a725a42d785950436055c0f6ca0b1239022e4b383e10c3100f64b3870912d20244252850b0b5e165410d803d0a220dcc1bb858f069a25940458543054d022e2d789690b2a142c10d85110a8a12ac045403d92d21c24048896b07ba129413782c9059a0b6c0c3814109e600f4169408b8e120f744b48091094a25ac045826f05920b3416d8187028213cc169803c8117139c0458bc71a661c241ee8c7712d2024425281670a1616bc2ca821b0a962ecc0bd800b171a2e2c6618cf312d60e3c28883cd06ee0dcc2b085c305b615341a684750b4a2594303846703b6063c5b1846905a2259c646833b054e1054200853f01c607b456f83a5032611140d785690af6350c24842d38826080c313403d896211d41a6896512ce1334188805308de0b4c01e847f142a0e8a01ec96709620d3423a8965099a014c20a847f08de00f42c444f385b61584283408b8116259a273c96b09ce259c1fa84c50e1225a404884a505ea0b6c28585af0b2a086c21744e792d21c24285809104061c6438d8553057210d4234838e885f15142f48511030e10bc2838311092505f64b587190e3605f20cbc70917662bcc21484450af2065c2338586897f2ecc25f40cf913616842f18650802b150c00b8015002209c44b340cb819e032c079419f85ae)))) (q (q (ReplayFast.packedGroup 6 0xbac0eb407d88d610c416d405d803203941b0863a8093259c26685cc807b1334048870903ee0a4c01e823b047208dc11485150a12086c0e981c6808704cc266896901221c2411481fd03fe11641ad8617079605d423e827704de0c8c0a7888f098500fe3848969012208bc101403d8a4202da019c03f008603c200bc7a90f4217e2001c96b0006251c0018543006600f42038016807b16ec10140338006005200bc967171601244b2834d12c6000c2a182bb030a10fc698803312d200242288595067613643158cc3007a31dc2a587091766002c5f881bb08c605ec2d7848d001e005c0fe839703f205dc1168165178e1ea42d28a0b04be181c3a385e31a8602c2024c0030a8601244b589470bb9012602480c5018614da024c0030092251c4b5404980ba000c2a181b50092136423389630006150c1e48bc70e122ecc2a5848115e610a42228bf116c61614272817b0b5e15342d286070b7200cc63b83e7171a2e2c0e881fd12d625b466181c304fe33cc3158d31001606ec1fe8595058625a403e888d15be07d46a1831680fb000c4b58a1b19e618ac0d68d43092101760018543007a18044b340498092000c2a1803d054e259a024c0030a862e2c0fe8143034a0a12019c0030a8600cc170834d02de2592019c00312d6251c01e85430422012401984428093000c2a18965069a133c4b1403d8006150c00984e08067000c2a18b8b018a167c0d4828080130244384896312da0bc428584a50112163a001c0a712d202442d785950436000c02e803d12da01f410183730c5634c40048965069a258c1f1854b0e122ecc0bd800b1a86330c2288b8b0066050422780490a8a02fc10b8455141603440c18249115a036a024caf30852017c0248969198600ec63b818f0e2e02c2024c07f071e1414024871705b62fc417084ef016101264b585af0b2a086c07880e7009204842fb830512ce11ec28f82eb076500ce0538969012216bc2ca821b0006017401e896d00fa080c1bb862b1a6200244b2834d12c60f8c2a58709176605ec0058d43198607ac5c68b8b03e203340c3819508ba023c05f8033017e0f8c048859505e607e4291829505d214fc08c830480672f1c30387170b322fc429f85b903c602c401d81f3006614141c7408f830e0b8c002896900fa25ac04885af0b2a086c0018545040600244b2834d12c60f8c3848451011e0bcc0fc85230ac212e444685f705fa0eac23d896705a209d41d984c5057a0fe4083835d012e0c12047c0a712d201f44b580910b5e165410d800300ba00f44b6854506e618ac698800912ca0d344b187091a862e2c5e380b305c2140438d871905b60c4c2fb81a280fb029c01e896d0c5634c4004896500061c246a1896b015601f4101834d12c625a41f185af0b2a086c04883950a0a061c1c580a9015a0b141718b8d1716065402e80b3178e031c3d285d70ad607e4116827505b60c4c2fb808e81b303bc18d40c7978e08ec11c83b4816731dc2a58bb302f62bcc214805f171a2e2c1a68963032a11741a6896312d2152c5d9800b031e330c5b2859515e610a42c28445191a18442e5856919e612da056c5af0b2a086c24e851f07b60c1203ec00912ca029c0018969012216bc2ca821b07160e541a689630e1207ac5c68b8b03e202b40188189030601f44b4850507c607f4116804b06560e8c4b3407d89e6101403e8493098a259a056c00308aa00244b284510282113c0538003015631dc4b480910b5e165410d803d12da01743158d310a961c245d9817b0016350c6618af30852017c0c7871719e62fc42dc84250ce21242055c9690b5e165410d8091072a14141a6896307c607ac5c68b8b03e200ec15982e10aba0b6c0788049082a0caa001c0a702be25a44b585af0b2a029c10d87091a8600244b280030a8a217c42e80ad12d2029c0048965069a258c4b5888f07a616bc2ca821b03d62e345c581f101b2061c09b853f094e03cc05980ab04ea1c6430140ad818e2f6c4b4840307a200f4698862b18ee33cc1e985af0b2a086c2a58bb302f6002c048834d12c6330c0f58b8d171607c429f84a701e61414296851304562f1c111827b0c0e02b45f8818f0ae216e407a8290818f031c08e82eb12cd031e4b4834d12c602440f58b8d171607c425385050b8e08ac11381ff030a123c1ad8966800725a40538403001225941a689630e122ecc6a181eb171a2e2c0f8854b0406031c28d84e30006043413084a70a7e1662086c96b012208ac1168505030a129c234853f05a2123a063c969014e100c101800912ca0d344b185af0b2a086c3848bb30122350c0f58b8d171607c42a58187032a0b8c2fa845d0006031c5c68b8b001225941a68963032a11740538595019a25a4201820307a200f4698862b12d6223c63b854b0e122ecc0bd800b1a86330c0f8810d178e181c0c782670161031e115850506fe129c29f851f0512031c1dd415f807a25b209bc2e312d20f4c08e84a701e6141416285c705b6166208ec51f07760f7c4b340d984c2012c253832b07be259a001c96912d60f4463b8cf302f6002c6618b6512c602fc06c860f0e2e2bcc1d28193033a06043308bf103ba172c0c783fd000504361e683d30e120bcc145824d0a7e0a22053c00912ca25a40488709069a258c053896d0ae612940ff85c2814f25a4053800912ca) (q (ReplayFast.packedGroup 6 0x24c0608bc700be181c07d8bdb15e6084c10f41af804e258c0d7813f0362079c16d41b18e2e17720d7c71712c604fc069835b12cd06b66988142807f006400e803e8353138c20e41a5813a14cc0de41a38122032416480ac833f259c1f08537098a0bac2818341068e0d6c22c842b06c106764b384c505d60b520cac7190465062622585fc830f0edc0a141858ab21514276405d8b620432028c0510ac100be02e802e8307017424840b180ba02c20c0c05d08c905f602e831682ef0174342417180ba18f20b4c05d04d1059602e84f0818f0174063415f80ba105a0abc4f905ad02ce32a80b280c716f4210863900c5053e0b8827c81eb2ecc22280f50b5a2f6c5ee85af08c6097a0a4c231097900fe4b183e9007d050e1f88677040e018a0a0c68b12cd04de3128968824f18dc060805f0c0e14cc04340dd8e122ecc06e406d9766191403684770c42026a090cbc71766161c09040a3814602a40eb4125978e2ddc4b286330c0e16d42ad412195e6027429981f4823f34cc4b683f1083e0fec031404b976616b402540ff84ea03fc1a94055817e015208ec1490af5046e229828282330b6c078c09107a203c2088c00912d103960fd82051a6625b46a1826b01c90436661896905420a0a06ecb6312c6046c0c980dc82131c241148202820f10d40d840ff92ce0d64157405980b2089a07bc1df0405029e093845b095d02362a2808c805f04ac16d8133005e03c4053812f0602013a07ac331000616aa079c0530319023e2a2808f02ae0afa073c963027e1402072c41b0b82018a06ec44509c9036e2bd805d0ca5016e02d839081b307f4384856e81a7004c270406380c6017417c40cf92d6223413240cd85a20e6a065c70902d1031e2af80da8177110409240b7874a15e2059c7a5019d00fe01f89628163282c06c40ad8e120442055c2db0a0d01d6384807480db0cf403640a794160c6a047c545011d027e38484a481131c24044409b81ba259a04bc70904e5023e137838c811703fc57940858e122ecc060817b0c922dda03ec05f09de18fa036cb7712ca06dc156406380c6047a034cb790e1218ba032cb790e122ecc0bd406384f20176201896880b7112c02d405792c625941a68b630126186c5bb85ad08be064a025c477097d010e4b384c50cf100fe17b85b2807b07dc29f84ca804f009c50d896a804f009c42a896a804f080c01e802712d225ac4b387171416133442f87090a8e02445d985450c4e08b4114806500da087c4b6824f060214245798bc701b204cc304803f088a010c63b80f9060e07140e087a90536015c12b82eb00d217bc061809a8087009c4b4871717e2143c384822d049e2f1c5d9821f15e618dc06086070b72189c6988cc30356078c30f85630e2e087c00d801f0a9e0a841d8403f885203e45bc403d804e25a44b3871717e2143c38485471766330c4b18b650a020aac1398c77178e00fc15589670e2e2fc42808c7716ca1c244b18273178e143c5d9854703fa07fc30e835b05ca022c579803c807f087c579803d8126030430385b90542350c20640278e1225a4048805d004e25ac42f8545007e25a44b181cd04360f8c4b384cd012215140fe81ff042a18741ad839505ca185404783cd04ba0964025803d061100fe21889690e120244114850512c6073410d8967008604bc01f828d039615b432b81a10912121401882a505b617e438b403f92ce258c0e6812f05be25a4384809104521414004855104360f8c266896b0a8e00fc2b583b90776179429280d900c60c3c1628643019603cc38b80bb0a7e0a12031cbc712d2258c38481cd0a9e03343138d3116ca024c5d980c107de140463b8cf312d60a846698cc3026604ac064860915e603ec02f818f0c220d8c1b487170e122ecc5b289690256032457980fb088a024c060805f05b6259c00b86271a62140463b8963039a33cc2a38c8d1986000c5f885b90ad212f433f81fb0a560be408f8279081e0fc41db85a708ee158c12a832f0b4a161456f83e516f1017611782028087258c1f1825900960cac01fc96307b200f61ef81cf033d009e4b5885d049200fc4b5885f10ba1514013854512d2259c01f803d178e034c266896b10be217467987090a8e142c10a871712da34c45f8821f00861794025805d009a012403e888f0b1a238c3f28603101609d41b582eb068d01760668af30c6e06ac5d980c10c1225a404882a119a632344b38cc3000604bc2a7800500fe31dc07c81bb16f21004214836300be11141b485b90ad212f433f81fb0a560be408f8279081e0fc41db85a708ee158c2bc8bdd01ee169456f87310b3a14f2021c54512d2259c01f803d178e085438485470e2e087c579863703562fc4285813312d6217c42e80911986010c28580d312d6018c0248967009a142c4b684cd12d602441c288e30fca0172031c07d111e180c13a832a8087086c02183d10be2157421884f280871c245d98af30c6e03044b58cf3191a151463b80f903762de4214805f0b72187c24382d915be065c6a18334804f04cc0698967099a25ac4b480910e1208a402181ff08b2027c03180850562016428880270c05023e4b4809112ce086c09783930c2a196c084402784ea009a03fc4a112d101f6024896b0fca25b44718967009a1334048805d80ba11bc187807d12d61f944b3841904ea) (ReplayFast.packedGroup 6 0xc9c0a0401792d20f4404880bf022600dc106400f850e080a006c0bf0a7e0a74140400b92ca1c5c5f8870917662f1c2b180dd00ae16940598ade801300343848bb316ee05ec38b8bf1001216e402f801680131c244b480910a8a00e44b1802b0012142c03a81990962068c0a585e9006a0164097400992d600345bb803916ca286c42f800b03262b7c2fb800f005625ac42a896707c215144b4885d001a00e400480330e2e2ddc2b28b650016064c56f888d12c602f406480bf10e6080c12482870b16042c0cf85fe801f159c38c400b805625ac42a896707c232346988969003219fc67981fb19a6330c150871717e21c245d9800d16ee002c0bc8545007200cc63b842506c606e405f800316ca024c2ad8965178e16ac07a800f08ee0c3c02a8043009900ae4b5885519e625a401783b70e1200e401580c3018a00344b2800316ee2d94049855b178e1c5c5f88af30b0a03d45d985ab1986258c4b38c8d013602742c885a70c8e0faa017c96b12d200e42a2802b005e34c40068855003219fc67981fb19a6330c1508b77005a0d8c0dc8142805f03144b189690a16066422680d4805725ac0068965007225a442a80190cfe33cc0fd8cd319860a845bb8bc70e122ecc0018b650126156c016836303721c5c5f88af30b0a03d42d5854512ce3234015896b12c625a43848091143615141e8818501ce00ec256864106fa140418380f100820ad4306807f0436086404182b3005d00ae63b847700aa003c17a8d31009a14742d383b70285003e646847700aa01944b3896912c60f8c38480910e2e011c00781fd013e13d409f80d904fe17e4698850500f614fc02680350056068424f82d70082125c02284a707460542023cc8d08ee258c4b48cc30092011c698804d0a3a169c1db814280cb25a4048801b00ea34c4026405592d2330c01185a7076e050c1a48d30809b330c4b4871717e213ac04e84c9076e050a024c031006a02ac097403992d600344b28024805b1c5c5f887091766002c0bc861e8033151400c802d006625ac006802512c900ce05f896907a202444b1803b022a1904089807e805b25ac0068965005a00945b2402d801a2bcc2aa8b7712ca330c38b8bf10e122f1c2c280f502c5009607c81948033330c63b84530e121c5c5f88bb3178e005c22285630b2215ec2b48c8c802f00345bb896512d6000c2ad809316ca03e41198718801b25ac006885d04910036013896b0e2e2fc400b8c77007203e403481bb00ca2de4006896d1a6225a4661885519e600645ed84e308ba143c2c8821307ee087c5798c8d0c2210a431985b90ad215ec6a1818280331c5c4b4801915e6032410f81fd07ad00660068d3119e625ac42a8cd3198625a4150871717e2005c63b803901f201a40dd8065178e181c2dc842506c60da45bc896d0e122ecc0018429088a158c1f384530cfe07ec0a183b712ce132404e85ab0b0a2d8c0a28d4319a60a841b18cf3030611b419d816508ee323200bc96912ce15140df896b12d21c5c0138709004a080c42e8719092a01bc2d4854501220f4404a813d12ce0c1c266801905de0b6c0d381730bf2005c29f85e5051a0d5c237819d0b9d00964b483d10032003401c80910a8a243c024807f04360acc2798967004e133418380a100c211f4047401992d621740998248801b056c384854512d60b3c63b89690122027c42a850b0a2e00e41508cc319a61c5c5f88cf317662f1c091802702962d8c04981b1035616e40c7842506c600fc4b38c8d099a0bd42b482db00aa2bcc07d8445097a19fc0fd81b9005a25ac4b48091013e259c17a82db0a16286c38b8545001a01342df83ff08b217e40b98033051a1c5c4b48091013e259c17a82db001a16fc0d3853f009a006428585f7007e059c16783cd01c6038401282d100f209d4036896704de04a41b082eb03ad01b628884df03a60d9c0384025851a1c5c4b487090122027c4b382f505b616fc0d3853f08b2013426681670a1611bc1b3844709be0094209849280670e54019839f0742075a016cadf026a01b41db802d12d2024404f896705ea0b6c26681670a161c5c02680e90b7e11bc0d385f9091214fc146811f084e10d40a984de805b086c097851109e609bc209842d0622014c293847f089200b2006c96905ea024404f850b0a2e04bc21b84f301c60034188805306290156048809f05ea0b6c32680550b8900fe4b48091013e142c447888d0562130c16482da80731c244b480910a8a258c01c814b0a16145c04f8089028e163c11385fb087100e64b181af0a7e009c0a2813f007231dc38b8bf116ca009c0d885b9191a15a44b4871717e22f1c5b28093035631dc0dd8027036216e4212811b0e12258c0a281af0a7e0f8c5d98967099a00fc4b58d3112d2330c42a8cf3003a0084011854f0af6350c0c1403f830e00fc026848908de02bc2818154807325a44b183e3012215141e88185007200ec2ae808d03de0b1c0538118830f1c5c5f8870917662f1c09784eb00aa05562b18af30d01046e679896b10aa31dc661871717e22d9401381b10b72114c0aa81fb1a622f1c04981ab037610944b482a102360da40c38c77191a11dc4b5871717e22f1c5b28093035606ec3848d31176603044b480091986215467985a70a3a037c2c885a30c0e16e421284531a86060a0d8c7091766))) (q (q (ReplayFast.packedGroup 6 0x8600680c5006219b200dc71717e20014579870917662f1c196832e801f25ac38b8cc312d20a845f885f715be008463b802319a6005c1c3896b0e2e183c101827f0a8600143048605001e25b40588cc312d20a845f8870917662f1c57985f715be049c2dc86370356078c0108c77084a008c6698363060215f4004801b075603ac02789fb073a00a400e4023801a25ac38b860f040609fc2a186090c0a003c4b680b10afa17dc004801b075603ac384830112d227ec1ce8029031211a42c080a900b60ddc077824903b20bb41d683a712ce13f41ad8224804325ac38b860f040609fc2a186090c0a003c4b680b10afa17dc004801b075603ac384830113f60e7401486350311006e4b586090fc60922007c70912d2142c048896b0e2e183c101827f0a8617dc30280090e320ae41d58469096611ac0528188801b259c4b4800d001e0c1c10185430e2e13140e4830b0a91003e4b3801b001e1c6c38c8203001a25ac38480230c1e182424a80b1000225a4180857d07a20082011c00d060e00244b48351098a067419083250c26124c204815e8043112c31a80ca8037002438d871912d617dc067400f92da0f74006c00515e615544b28709178e1c5c5f88b77001a2d942c280f518ee323423b8bb30c6e030431985b907ce000c2d58963005a33cc4b48cc30222003c0868d4300361c2407b401b9a620da400d85a701b604dc6a98d5503f611c446c814f00c5006e38b8bf119e6147406f85910b4602740be400d8036150c002896b12ca03e463b8b77178e1c245d98af30aaa1c5c5f88637018218cc2dc802d19e6000c661800f021a008401182030492000418c8adf005611742fa840b013a132409b81fb0372350c031827d031600345b1813b0a9100ae00289650f4a006c2a189690042238c101890b11f625ac07c824900021ef401787190e2e2fc43848bb315e618dc06085550c6616e463b802307ce2ddc0168cc3001e0434015402f81221c5c082809f0a9100ae6a188e318ee33cc227802b0f7a22b44b587e301ae00141bc813101fa21c4080402b82ca11dc646402392ca00144b580f9178e1c245d98af30aaa11145bb871717e2000c05b8adf06320922010c96b12ca03e412489690e1225b45bb8bc7176600145798555088a25ac38b8bf10c6e030431985b9005a330c007810d003631dc00480030fc6008409b867f047e2b7c05b84c912ce19f4090402199e60392007cc770e2e2fc40028af30aaa003a00dc00512d6259407c8c7716ee2f1c3848bb315e61554222871717e218dc06086330b7200b467980090006080c38c871b04920ae4000896919860eac2ea888d15be02dc229810d003e2d8c0d9801b026e07ec0c08cf303f606e44b58009075622344b485d50e1202440008a0b01de031c0b682210042024467980c5016a030c1db80ad03590086259846b009e0624052801d99e634c400e401f8e1202440048a0b0ae625b407780c7032204fc2e8401b800a2bcc3848003178e02dc0d284c8802f1c245d98bc7000a2bcc0938c8d12ce003c2dc80870ad2146c2fa811c801f32344b3870917660014579863701822f1c2228633029100164b58cf312d21c5c05f8203050e0a645f88709000a143c0048bb3178e1c6438d82b9001e158c222865915be223419b83aa801f1c5c5f88709000a143c5e380bf0406021430385b9002e31dc00787190e360ae466184530036007c285896d0a9e34c45d981d5037610941808009066e057c6a188ad0cde060a00ecd4303f6153c0bb40178e2e259c183830d000a02fc262801d050e07fc22c853705ce134c1aa8016803b043c0858530803307f42154017860e0bac262806b09260b04289851f05f6045c03b80670479003e4b380050e1225a4048844b03fe07f412d8073098a0bfc202823c801b32344b38c7701da1174199400b8e32238c123812c800b00141078969012202fc004896b0966002c2a187190e360ae41d5400b8e2e080c1f9400592d202fc4b58717000a259c16f83e1077e03241f6800d001e07f4147835b0016005c2538505003202a4288837305fd00664b3835b0281005e4b383e112d20efc04880170a1214d423c401792ce0f844b483bf071e0e5402880a28017259c25d8592800b25a405f896b0e2e2fc4011801d002e31dc3848091198600245d98203050e021438c871b05320ae4679800503f6259c64682df001615ec2b485b900be155404584b30755002e4b383e1191a02fc4b587170012080c143829916ee1c6438d82b9053a2fc43848bb3178e19fc09b86890b4e111423b856300160f8c057810b03ad001605f896b0e2e080c042828705321c6438d82b9004233cc102802b002e001410180188057350c0b8402192d21c5c5f8801718ee0a84011802119861c245d985eb03760024646861106c60a0c669857b0d1211ca00cc9690e12077c6988021003a153c6a18168800b31dc4b18969017e25ac38b800904060a1c14c8b630126186c5bb871b0e322fc40118cc30e122ecc0018bc712ce3234679802b1986008c4b480bf12d61c5c5f88203050e0a64002808516c6024c09285b912c62ddc3848bb30bd606ec2128c8d0ad233cc5e3861b088a008400e854f001611dc6a180191a62036a015c3b70b4e012c23b819300ae033c56f401992ce25a40648091013e19ea00bc017063a) (ReplayFast.packedGroup 5 0x2bcc31b80c1000e008c4b3801516c603ec001807d001a150c069893d1286002c698800104e214dc0fe816f0032135c63b8477021a350c00d8d3119e61c24505846d02ee07ec33f85e30206242c47d836e80370cec661801c8007001c0118967002a2d8c00d800315bd005638b854301a6008400a85c70255008e003854312ce005c00684cd191a1c24284850512d61c5c069893d1286002c698800117e22f1c0028af30c6e06ac5d9853704e205ac0fe8431086631dc142859b09ae08845b181bb05360d945ed80fb0362100422285b90ac615a423b805d198600766798369001e25ac00285a7026e07ec0a183b70bc6226c325817f1a8605da00bc717018a1772003c00b1a6200044b587090a52003c006871717e233cc5e3800515e618dc0d580091766080c2978351002e09d445088970e321c6c6618adf12ce0ae409383ab0a1a16e444581e30c3e001c0008bc7000a2bcc31b81ab0e122ecc00b8adf024e25ac38b8bf10b72078c004800f06a2187c38c871b05720eac445850d12ce330c44b88a104ea14bc0058d310a520034679801d06020e041c480b11a860bac0c185f30cba05340bf85a30cd6130200ec26f19e6002c6988001178e0014579863703561c245d9801715be049c4b5871717e216e40f18009001e0d4430f810d06d21c6438d82b90756222c2868c8d12ce14bc33f81fb1986228413a82030a520034084844b0142050c1db82eb0be6086c1ca801f0b8e258c5b188e30036041c04d812116f20ca449083c503520072003c581071e057c05885091a86102409982eb030605d42f9865d029a05fc2d1854f0cce19ac2ce84f30786001c05d82630862147c11082a90171007e1bb896706b603cc2b0400b92d61c24294800f0012007c294800b001a1c5c2a180d3054e259a00fc2030e321c6c4b482b90a1614343138435071d00064b3800115be007c001802100022b7c00b854312ce003438b80150c3a069c09f84308017027c4b4400392d6223438b8bf1000a2bcc3848bb300062f1c4b18b630b2e03ec22285ad0ac61614271850f16f21c6c38c896b01f200344b384cd001e002415c800b07060c1c07f401f80022b7c00b8967003e00844b3800d0e2e150c00a861d034e04fc218401f991a1c2438b8bf117660014579863701822d8c07d86330b72330c2db401792d62234007800901a20adc1244001991a1c5c5f8800515e61c245d98bc7024e16e40008cc30b6d00064b3800f001a25ac38b8bf1000a00245e3819700362de45b18b6501f21c6401080170a86080c38d824912d20ae406780010a1a007a00bc71701a6006c5f88b6312ce126463b8cc3002d)) (q (ReplayFast.packedGroup 4 0x259c008854304e1001600080030a861c5c16d82a2800725a400080030e1207dc50580090c1e03140618539000a0dec13a8967001a001c000800d046e188a003c22d02da003c000800712da0034005871b0e1202440fb822b09ba0c04194400f8812258c0b0806b027e1584181400d8a460002005c0010e2e000c004860f0a7200141bd896712ca09d41e4853b001603142b0815d0186188a005c00112ca133401e829302b20bac2b540058002259c0028965004e002400582db00c213341e0400b800200141298964800b00044b385450006002430785390186031438481f705e602442918537098a0ef404c8005004a258c04b83e303f204ac1ad82dd060604bc13a81e9006a0e6420c819b111e055a004c96700021c5c384800712da07dc0488287046a08ac180800910be02c4099824302e6091412086228013000438b870903ee0a1c11a82450482282c0b68409096a259a003c0010e1202440fb833f046a000438b8091013e07dc14380c501860b6c1a582c902ea259a002c0010a7e0a5c2e940038fca1f8c124400192ce00044b6800d0e2e04e4001854301a60a9a001c00112da003409c800f12d600241a8827502b625a428582f5003e00fc28b80cd00860634097805309e500064b480070a86005c646896b0e2e2fc43848bb3000a) (ReplayFast.packedGroup 1 0x25ac00080050026259c0b08002800b00044b3800312d202041ad40038006259c2a18483000225a40018081000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8044000106000008800008000000000000880048000001820040020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8044000106000008800008000000000000880048000001820040020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8044000106000008800008000000000000880048000001820040020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 42, 53, 59, 60, 87, 90, 103, 107, 159, 179, 183, 205, 206, 212, 230, 234, 243] 0x8044000106000008800008000000000000880048000001820040020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
    exact (j16.mp hpred)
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
