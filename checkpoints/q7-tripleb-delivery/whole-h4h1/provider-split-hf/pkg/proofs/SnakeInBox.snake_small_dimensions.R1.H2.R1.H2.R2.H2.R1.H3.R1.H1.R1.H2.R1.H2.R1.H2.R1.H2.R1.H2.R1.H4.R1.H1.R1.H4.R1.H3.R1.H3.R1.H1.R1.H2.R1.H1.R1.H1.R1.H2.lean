import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1558fa)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ca38c52865)) (.fork (leaf 0x10f18d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15629c51883) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde19c31847) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ea1d432855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x14620c11803)) (.fork (leaf 0x1da2c45688d) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec598ab)) (.fork (leaf 0xd619c31843) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13625c49883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1111d3)) (.fork (leaf 0xf61cc31833) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10ea1b)) (.fork (leaf 0x1d22a453889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d61bc35863) (leaf 0xce595242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4d897) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c457891) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2b9)) (leaf 0x1822e45b899)) (.fork (leaf 0x1021842e851) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10d18f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437831) (leaf 0x12789e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21a433865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1422744a88d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb6565234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba35462855)) (.fork (leaf 0xf21d439865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x4f01e)) (.fork (leaf 0x1762bc558a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x10d1cb)) (.fork (leaf 0xe21b43284d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce394718c3)) (.fork (leaf 0x19226444809) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62dc59893) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15787e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfe17c2b81f) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1762744d81b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2b44682d) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1a432863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744a893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61cc29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2b45588b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xde19c27847)) (.fork (leaf 0x1762d4598a3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xce19431843) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x14224446889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc29833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432829) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac738af)) (.fork (leaf 0x17a2744681d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1f23646a859)) (.fork (leaf 0x102a03) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc568a9) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1a433863) (leaf 0xba56d236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ea1d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2102202402803004)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de3446788f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844e899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d639c718c3)) (.fork (leaf 0x19626c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf61cc35863)) (.fork (leaf 0x1722dc598a7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15687c)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1da3a472865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de33c4784f)) (.fork (leaf 0xde19c2782f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce19c31827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1dc39867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x15222414809)) (.fork (leaf 0x1da2b45288d) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe61ac31843) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235469895)) (.fork (leaf 0x1e61ec39833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023f4768dd)) (.fork (leaf 0x1722c454889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b232463889)) (.fork (leaf 0xf61ac3182b) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c6785f)) (.fork (leaf 0x20220438861) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xba15426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x63e)) (leaf 0x1f22e45b899)) (.fork (leaf 0x10218428821) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x12223c46889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x10e1d1)) (.fork (leaf 0xf61dc3a873) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a432849) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb8569236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0x12b826))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x6704e)) (.fork (leaf 0x1762bc5582b) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1a233c6584f)) (.fork (leaf 0x1da1b43284d) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4c821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d6394718a3)) (.fork (leaf 0x19623445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(finish h)⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18ff1862e)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1021842f859) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ca31452865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344678c9)) (.fork (leaf 0x10a16f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1a631c61883)) (.fork (leaf 0xe21a433865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2744d895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e434859) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1d432863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12a824))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x5)) (.fork (leaf 0x1762b45588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x123896))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x202384688a1)) (.fork (leaf 0x13224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762dc59893) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xd619431823) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf61bc3686b) (leaf 0x121812))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac678af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4578a9) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5b89f)) (.fork (leaf 0xee1a433847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1d638c658ab)) (.fork (leaf 0x1422644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21d42a835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227448821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc53897) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1857032aa)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x15e27c4888f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c62cc51883) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xce18c23827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21dc39867) (leaf 0x12d82a))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x12222408809)) (.fork (leaf 0x1da2c45682d) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec5589b)) (.fork (leaf 0xe619c31843) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a625c49883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b2354698c5)) (.fork (leaf 0xf61cc29833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1722a452889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1101c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043c871) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1722d41c835)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2bd)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1021842c851) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11218f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c48851)) (.fork (leaf 0x1021c434851) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1111a5) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21a432829) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1121ed)) (.fork (leaf 0x1422744a81d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11b806))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63b4758cb)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21d439835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5702e)) (.fork (leaf 0x1762bc5588b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c658c7)) (.fork (leaf 0xfa1b43284d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f899) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e63ac728e3)) (.fork (leaf 0x11e23445883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62ec59893) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18bf102ae)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da39462865)) (.fork (leaf 0x15e27c4780f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10116f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c631461883)) (.fork (leaf 0x1ce19c23827) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43b875) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd219431825) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f470881)) (.fork (leaf 0x1762b4558a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43582d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f63d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023846f8a1)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722d44c839)) (.fork (leaf 0xe61ac32863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de39c53867)) (.fork (leaf 0x1a224446889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635469853)) (.fork (leaf 0xf61dc39863) (leaf 0x128820))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23746a89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1a433847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63ac718cb)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be3646b857)) (.fork (leaf 0x1ea1d439835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be33c658c7)) (.fork (leaf 0xe21bc3382f) (leaf 0x12581a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d639c71863)) (.fork (leaf 0x13a2444688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023c440871)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1887092ac)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe15c2781f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239452865)) (.fork (leaf 0x19e27c4788b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1762744d893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc33857) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2b45282d) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f62ec5989b)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61cc31853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d22e454889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa213425845) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f22e45b839)) (.fork (leaf 0xd619c32863) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c63867)) (.fork (leaf 0x16224447889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61d439833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1d21e434865) (leaf 0x120890))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2844e81d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b235464859)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1422741081d)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb956b236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc32855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x72064)) (.fork (leaf 0x1d62bc5582b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a233c6384f)) (.fork (leaf 0x1da1b42682d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844f891) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e6394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2d452835) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2b5)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842f821) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c437869) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b452825) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1c632c61883)) (.fork (leaf 0xd219c32849) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e42c839) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca19431825) (leaf 0xb5563234))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7)) (.fork (leaf 0x1762b45582b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1b43582d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d639c728e3)) (.fork (leaf 0x19224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762dc59833) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec598ab)) (.fork (leaf 0xe619431823) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x1e61dc39863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61b435863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de39c6786f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x10e1dd)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc54831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1422644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x11620c05803)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2dc598a7) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x184f022aa)) (leaf 0x17e2dc53897)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16629c51883) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d632c5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ea1d432835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x18620c21803)) (.fork (leaf 0x1622b44682d) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xd619c31823) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16625c49883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe615429843) (leaf 0x110a1f)) (.fork (leaf 0x1622a452889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d61ec3786b) (leaf 0xced96242))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x114a27)) (.fork (leaf 0x17e2844f81f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c237c6789f)) (.fork (leaf 0x2022043e871) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc48831) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2bb)) (leaf 0x1822e45b839)) (.fork (leaf 0x1021842e821) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11018f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234467851)) (.fork (leaf 0x1021c436851) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10e1a5) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a433829) (leaf 0xc758723e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10e1ed)) (.fork (leaf 0x17a2844e895) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239454869)) (.fork (leaf 0x16e2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21d439855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x5602c)) (.fork (leaf 0x1d62bc558a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x10f1cb)) (.fork (leaf 0xe21b42682d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4e821) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3b472865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19631461883)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x106a0b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xd219431845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023fc7e881)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d234464889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd259d338))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1141df)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xee19c2b847)) (.fork (leaf 0x1762d459893) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722d454839)) (.fork (leaf 0xce19431823) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16224446889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635469893)) (.fork (leaf 0x1e61d439833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43685d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xda19416825)) (.fork (leaf 0x1622bc56891) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xee1bc34867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc2a835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec5582b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21bc3384f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744c821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d639c718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1d239434865)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1568fc)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ea3a472865)) (.fork (leaf 0x15e27c4788b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12681c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2dc5789f)) (.fork (leaf 0xee1bc33847) (leaf 0x11e80c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d81b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc39857) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x19222424809)) (.fork (leaf 0x15a2944682d) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1762cc5589b)) (.fork (leaf 0xe61ac31823) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xe618c29833) (leaf 0x129822))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22c454889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec35863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220438841) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xda19426845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1722dc4c839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee3a473867)) (.fork (leaf 0x14224447889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61d439863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca35462845)) (.fork (leaf 0xf21a432829) (leaf 0x120810))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1c23646a859)) (.fork (leaf 0xf61cc3585b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x6a054)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e6394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2e45a835) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2b3)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842f851) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021c43786d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a632c61883)) (.fork (leaf 0xf21a433865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e434839) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca19431845) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235462895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x85)) (.fork (leaf 0x1d62ec568ab) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4e899) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xe619431843) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a22c448889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xee1cc31833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15229c52889) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x121892))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de39c678af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x1021fc3b86f) (leaf 0x130830))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xee1a433827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d638c5586b)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1d432835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b45282d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1ac3382f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844e821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x185703604)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfe17c2d81f) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce19c31847) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21dc39857) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1322240c809)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a626c49883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1d22a452889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1a232463889)) (.fork (leaf 0x1d61bc3582b) (leaf 0x122814))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e25c4781f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043c861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x20230440841)) (.fork (leaf 0x1622b448831) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2bf)) (leaf 0x1722dc54839)) (.fork (leaf 0x1021842c821) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11318f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21c434865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17a2844e88d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d439865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x5d03a)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c6588f)) (.fork (leaf 0xda1942682d) (leaf 0x124818))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d6394718c3)) (.fork (leaf 0x13623445883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2e45a835) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x18c7112ae)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x10aa13) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da39452865)) (.fork (leaf 0x19e27c4780f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x10616f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19631c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc4581300))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e43b869) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ca1b432863) (leaf 0x11a804))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023c470881)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac3284d) (leaf 0x123816))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023846e8a1)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xd619431843) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee39c63867)) (.fork (leaf 0x16228448889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61dc39833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x102169) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021fc3d86f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc56831) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63ac7186b)) (.fork (leaf 0x111197) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c63857)) (.fork (leaf 0xf21d432835) (leaf 0x12c828))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b45288d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21bc2782f) (leaf 0x12589a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x133836))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x188f0a2ac)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1be17c2b84f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13e23c4580f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1762744d88b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1dc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2f45688d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x105163) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2644a893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61cc31833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023fc778df)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xbe15c27847)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a224447889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x10e1c5)) (.fork (leaf 0x1d21a432849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23646a899)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde1a433863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x79072)) (.fork (leaf 0x1d62ec558a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1be3446784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844e899) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19623c45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2b7)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1021842e859) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c234467891)) (.fork (leaf 0x1021c437851) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c32829) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea1541a815)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1d432825) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2744a815) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x87)) (.fork (leaf 0x1d62b45588b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xda1ac2682d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844f89d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e639c728e3)) (.fork (leaf 0x15226444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62dc598a3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xe61ac33863) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a625449883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x10f1d3)) (.fork (leaf 0x1e61dc39833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1722a453889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61b43582b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021fc3785f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c457891) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee1bc33863) (leaf 0x11d88a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1722844c889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be35c69857)) (.fork (leaf 0xea1942a835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12620c09803)) (.fork (leaf 0x17a2c45682d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14e29451883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1da39471865)) (.fork (leaf 0x10e18d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2cc53897) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26541fc440387d60f4c1ffc35306aa09121fdc1b712da0fe64cc825087eb2f143f743ef925624bc12643e586a20d3c12243df92222da20dbcb6b12d206dc4b6433b867e0cec12243cd868a0d0c12243cb862e0c7412743c9a03240a2167c2cf1cdd0f161678e6c87870b3c73543bf859e39a21dec2cf1ccd09fe13f8d82876709fc6c043ab84fe35fa1cec27f1af90e4e13f8d7a85370a6c6ba4389853635ca1c3c29b1ae10e1614d8d6e87070a6c6b6429f853e355a1c0c29f1aa90df614f8d5286f70a7c6a84377853e353a1bac00b1a8d0dc615f8cf086df0afc677435f857e33b21aec2bf19d50d6e1508cce854f0a9c65f4359854e32f2154c2a919610b0e1548cae853b3284161829d19250d061618c8e866f2d7c461433396b622b2195cb5b0e3d0c8e5af861e86432d6c2fe429596ba0a52181c8bf14710c0620680fc85fb0f8c1e942f986960912172c72d0f550b6e148830885b31ec438a8798820304045b042d39d023a0c149c8c105262da2167ce6300023992166c1c316c900a65b080fd0052040a165cab1155e2d9402b8b6880570ba401582f085572d8c3cc8bfd0f2d0a965578a428547331c664808f8cbe023c5b5429f9a9609646a6429b9ad21ce46b542999ab22ed46ad427f9aee09746bc427b8d222d9a096cd371a6a2eb4685400b801634c4690400b859604b415f8cf3056e33941558cd5054e331414c827f05360a7c151827b0016409c8128c548017002c631427b84f631c2151c2a318f50a7e14f8c8885370a6c64c427f84fe32a214cc2a5196d04b615f82b705420a9c1548d071a1233d467b8cf119c2338c66b8cd1197e32c4166829d053232446498c8d190204b463f42cd9942326c0788b6085970afc15b82a11a36347468582c91a0633c46718ccf198e2e7466442c99a1633d45d38cf685870b0c63e825318fd0b0e14c8c80857f339c12d8ce8856f0a841558cd285430adc15f82a1053a0a646518ca5193a32446498c8d190204ac63f42bf855232ca15bc2a719810aae15582a9054a32d2155c2a719850aa6655800319590a9e65c825519750a9613f82a1194d09fe14d827f192d0a6e14f829b190d0a7e151829f18f10a8e15182a5204a408c62942a580163182151c27b18dd0a8613f829d192909fe14d827f19090a6e14f829b18ed0a7e14f82a12046408462842a18016317a14fc27b18d90a7613f8299190509fe14d827f18e90a6e14d829d2042407c627429d8016317214dc27b18d50a6613f8c7305320a6c80e901b18950a6e0058c58853309ec633427f84fe0a6480f901d18990a660058c5a84ff31a413dcb5d18c9002e5ac8c56801300245fd800a84ef00245fc800a84cb00245fb800a84c300245fa800a84bf00245f4800a800f00245e3800a800b00145c5800684bb00145c4800684b700145c38006800700145c28006800300045c1800284b300045c0800284ab00045bf800284a700045be800284a32d7c5ad8b76849f2d745ac8b74849b2d6c5af8b72848b2d645ae8b708487002c5aa80088477002c5a98008844b2d3400542139692002a106cb450015082e566800a84132b240054201958e002a0ffc9d9001507964eb800a83c3275400541dd91aa001a0edc8d3000d073e4688006836f233c00341b3919a001a0d7c8cb000d06b644f80028357227400141a79136000a0d1c8990005068644b8002831f2254001418d9126000a0c5c74d000d06263a58006830f1d2400341858e8e001a0c1c741000d060639d800682ff1bfc001416b8cfe001a0b4c67b000d059e33c800682cb191c00141638c7e000a0b0c639000d057e31b800682bb18d4003415b8c66001a0aac631000d05363178006828718b4003413d8c56001a09dc629000d04de2f88002826b17bc00141338bda000a098c5eb000504be2f48002825b179c001412b8bca000a094c0070bc60012093c0070bc20012092c0070bbe0012091c0070bba0012090c0070bb6001208fc0070bb2001208ec0030bae000208dc0030baa000207dc0030ba6000207cc0030ba2000207bc0030b9e000207ac0030b9a0002077c0090b8e002a076c5bb001103ae2db800881cb167400440e38b360022070c599001103762cb800881a7165400440d18a4a0022067c51f0011033628e80088197146c00440c9884a0022063c41b001103161548004817b0a9c00240bb854a001205bc2a3000902ce150800481630a7c00240af853a0012056c29b000902ae14c80048153097400040a784b20002052c2530011028e128800881430934004409f82d6001204ec1690009026e0b3800481130594002408782c60012041c161000901ee0af800480ef0574002407582b60012039c133000101c6098800080df04bc000406d82560002034c0b10009019e057800480cb02b4002406381560012030c0a90009017e053800480bb0294002405581460012024c0a10009011e04f8004807f01dc000403d80e2000201cc06f000100d60368000806301a4002402f80ce0012016c065000900ae03180048053017c0024027805a0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2e841ca41978d6e301435e419596c606545d881968aaf2dbc2ad8be70aad18b63d38b648c57156c5b745538aa62dba2aec55d16dd18a63d58b648c3f1e6c5b1436386c62daa30ec001114109961328b348c33001446b45b592162da213bc2770b69185e42a8b668c2b21445b3461384b61a0a307c96f16d518364b58b6a84c70004131460b81322d7c33a460992da2daa303c25f13b5181648a8b688bff243c5b445fd84b204e21b2c36516d50d9e1b38b6a86d70dac5b5436986d22daa2f9c25500f117c61298032839307245b2416d84ba05b20e2c1c516c9066e0cd8b628bdf06545b1406b800601aa0c8c19116c517b60cb8b62833306645b145eb84b21c1a12bc00704ad0c2e1858b688bd31e645b145e78f262d8a2f2c27716950c4e1898b688bc70c245b4400980122d422f0c85716cd03fe07f8b6081fb03f45b045558aaa2dba2e0c2550c950df642c8b6686bf214c5b34181909e2d9a0bfc0090b81053e5b1814f030205fc19542a986fa0d7c69f812d1a8234846928d0f055233d413d8cf686bf0d7c69045df96ce214461088548327064c5b145dd8186030412245db90c6197435c45d99b761edc6de45d786620e941b6410382062d82186c9a9135e2dea017cb6906120c34140802f049d16be2d78c9e86bf0d7c694459b8b363fb22eac59b1fd50a8e1518cca8b23164466d45d3954e2a322e8cb6915522a3c10483de8b9f3f1c5598fc88b9b052404f82228b973b5418f8ed6838f095419f81c68b93382c40e8e0c8b8f3c9c4cd8f2881670ba405982ea8b8b1f0c0fb8251000a093a2e1ce490496391a2dfc9ab16f516f61788b8f05d916ee54c85748397072c5b245b9849621ec5b28b610a12015c16645b782b221ec5b245b386620f5a229c3d717ae0f42026cb69055e101402643a39572016c542439f84ea15fc2314375932e264c5bd436f84ea15b4231435b8a0205cc269430f8eae1d7c126424b96ce2d84125888516c90b262298b6e857f2d9439b8502856f0c3c5b442a18ede1dc4126429f886a135c231429b84a617ca14cc76b0ec6093213fc72f102e202a083cb6102022e8408340e787460e7c5bc400b853216cc13f829b054e359c14f836f06b6002c15082b7057e351c6a482c901ce33dc69b86971991039e6678ce306ea33d469a8cd701ce2d821baccf119be33bc6828d171a4234b21adc35b19fe0dd40968d1286df0dd4096836f1a2e34bc0058d488b67165c6c842999b4a368c2d98d93053236522d9c2a71ac60e241d983818b2e363a153c3810b660d7c69782a706de34622d9cd4506be34a4690435f854e345468982c905530a7467d42a7853a0d6c680429d86be16cc2db82a7055216bc14e45b7854633322d9c59119b916be5b08c9b00b232722d4ce55000e395a2d2ce8f000a3a422d0ce9d057a3a7a2cfcb611eb2104c7ab459d9f7a13a47df459b9fd214fc7f34599a01209dc8054371a0220024809436f86b634141b88591056e33821adc36f0b320a8c1ad45998b22337a2cbcd8516ce1dcc6c345958e6e21ec40745939c1608dc706459199ae026466c458f9a6a34dc37c86f304a1160e7678ee31dca3b5476b8ec917ba3afa0e3c08500f1070e2fb86b480ef2d940e18077038d1606128857d84b6093a2bdc001056a15da2bccaa9152a2a2a2bbc26b04c515d65468c37150d15c632b87ee8ad3297452144ed87da0f8c27686b8894f3e742538f9e8ac72a64545455f92ce2daa2acc32f064a093a2a8cf271e520e9c4d88b6a8a9f07dc0c842f9868e0be22a6c2550a9601f403c454b808e015410f406980d2018c10f45498ab22dba026cb690796093c0268422815f0e44057839686032d8455782cb06022da22a3c9e713d209322a1c79516c514fe2ba8b6e8a7b0bc4015846b08c602f4044824e8a7721a41208b628a732d8c0a281d10331016e46c88db0499016602d805916c914ce26c843708c514be24e849f049d14a622584490489149e5b5896d185e25ba292c96916d5148e37a85218dee2dea28fca4d1492291c52582510dde14763788b7a8a373e745278f9e8a2f26b44d982508a0b0f2c18845038f462d92199c49f028e11a20dbcb6b036e25a413c833280b7016c30c8b6889fb1bec37e8b7a89f3219c42844f58afe0d8a279ca5114ae2dea277c9f313e20932276c65916d5138e1868b6889bb37046eb4105820a2d8226dcb670e9e216226ac97116d51156217845489a322f412644c9895a2de225fcb65039a2ee420a44bd947a30cc52044b98e221c1a130cfd104c23f4a1d3cf27074e3ca225acf9d1f3e297452f82508917041c5b0448990ce2d9a243c3350aad026604c8b6088ff3be478744799ec6097c7b244599fe61162238c34907a111be21a855488bf22ec0c78a3e88bb2da4280830c887310e47fe445988723fea221c44316d5115e5248a4716f511562b6855c88a715745e1855288a3205c408444f8fa21c1a226c5730ab1110e1b38bcd06d111067ce84a11f3d10e67fb82651ff110ae5f383d888531d6c546416582ca09320e6c1cd16c9109e3d18c1b0f49109619883d887f70fec5b5442396d20c445e8830c86230c445b4442184ca167a20fc55716dd107615982ad0489106e231846b01121274127441984b21c3c3ab8706874b0e941d0824e882b071c5b2440f96d22374557890a87f3) (ReplayFast.packedGroup 6 0x1cac40781870c511d1e0b482508e8b052c10e45ff9c1620ac70645179e4e145c794450d8a1a2d92163c2c70582091224dcb690bfe30c41ef4499893612623a1c73715620afc3a0c1430c511c8e33d86a50cfa3d0c33f83c30e451cfe40a873e8dd7205c375473f90362dea39ecf1f1e651cee73882791ce50a2e14582628e53179c0ad85e88e4f2a5454d8b7a8e4b2ac415f47238d063ddc38e87219f0a1c7e7ca8fa68e3b18fc2cf84390baa0e0422c83b2893312645bc47179032094238ac81506e91c366f58dfe8cab19542e0470b903219a440646518ca21702384c72b102e203a383c18b0306203a382c5730aa9136626c835a8e07197443686b48e032dac12883f90cb6183a37fc92312422dea376caa915262a3a375c72f101d1ba655a80088bdf2d8c2f78bb3033509ce5b5827307420daa373cb6515760afa372c53b0c2d1b8e3b2876104991b8615286cf0bf2065a36fc40101720f7236ec13f02b217f236dc13f0db305bc2fe46d78ece2ae454246d585d62f2c17746d38eaa12e2228c72f08a11b464088c1910191b3e5258a4d04a11b365b181d50d9701040ca40bf8296139c13a839f17d6118201bc037017e05c42f846c9851a098a22ac45516dd1b1e0a381988d8b2dbc2b981fb0a911b0e5b58573010a0d8a360cb6f0ade07e42aa46b783a207541d246b1888e1114122419196c6139c0a581911776064a357c1d103aa093a356c27509ce0ba2355cb63008207542f645bb8eb616ea353cb63047a04fc0c941ad917218720d5c1a1035628e20d1c1ad034628e2352cf331e6a0e9c78d8efd1e0d0efe7b98f4f077d1a8e7958f3c877b0ef478e469f9e063c7234dcf031e2d1a6676d8ef08d2f0b4c762463d9d5e3b122d4ceaf1d9516862d485a08c77384471346399c2238b231bc3831bf518d66f38dfa8c67379c700437786ee375a019c0331b6518c66cc8db28b8700cc6d645bf9b3236b22d9c5a50c7a3cb22d2c3bd0c763c621dec3bd0c723c121dec3850c6e3bca1c2c3590b863b721acc2d30b4a3b1a169c2d306b20e141de8e7885a70b4c75843598b5e0d6431a8e3e8b5f165c3198e288b2f0e4c3188e1287270e0c2df8dfc87070e0c2d98de887070ddc2d78dd886ef014c2cb8dc280a700cc1c98dae80670e0c1bb8d9a801f003c006825300a61074019469588262742349c32f123a249419285808b8b1ef40f785c4889f1d844f182590e661c4c22746279586189a348cb2f12811a2e59787248cef2cbc33b464596862312311cb430c4516c65a088ae8b3b2d04391459b96822a8a2cccb411251105e5a089bc852f105c14b44b78b6212da14ec29d0c890b0e14e8d250586167469e4383853a0e0c2cc8d2684c309842cd464184c2190231fc63f0c811a267cd8fac8d0f3e647d646859f363eaa341cf991f551a067bc8f8a8cff3de47c4467d9e8e0f1233dcf251e7119e67918f388ceb3c9479b46739e463cda338cef91e2119b67688ee68cd73b4c77346679da63ba2332c3ab1d750b3e71982ce8cc338d4167465f9c0e3872327ce091c3d192e6ef8df28c9337846fa400b8016373a323c00b1b9919166928382853b191414e8cfc8c8b33e46884371a0020dc21d9cfff06e10e26800900487033ffc80242a7854e36da1a0c2a71b69002e153800b1b710aa61a08d9c854f19141c083b307120aa41538d648c8b0d046d046438682367a1b8d00306e110e67fa84388b373f942cd46419fc6166a2eacfdf0ba909867dd82608c7f3ee413045919f6e16422cfcfb50b210f167aa83c487873d4c1e144799ea211e42cf8f5c88f311e47b4463d9e2a18ee78086399dde18de76c85c39d8616961698eac875739fc1d5439d9cfa0e721c3ce7b070d168673b838485a70ef42d085a51cea0b4c74245a58b4a3a4a2d0c5a11d410b3e72282ce86f7390c1bd435d9c820d722d4ce3d06b10ef631a83bd0b5238ec2e18e4a8b5316a472c46359c4a18ce70786319bf216fe6f285b39baa16be6df85979b560e4e1bb8d96870734ec16143778b3a165c1c983831aba34e41bb45978b2e36222cecd230b3333e468642a3991a0a8a1e4cc8b05450dc61e483710b32403a1b8c371202d0f261e4859d0b3240322cec371202909861308fcf0b3a3f12130c2611fb116462c88fcd0b3a3f0a2c8c2611fad0f161e2859f1ec10f1623c8f6c87870f0c2cf8f5e878711e47b543bf877e167c7ad43bf88f23d9a1d5c3ab077e0b4c74643bf8b4a3a6a1d5c5a11d510e761ce83ab05a63a2a1d5c5a51d310e762d08ea6870f0e1c1ce82d31d110e762d28e96870f16847524385870a0e1c1698e86870f169474a43858b423a8a167c2cf070a170c72943858b5239821bdc3c506f6170c728437b8b52397a1aec3c306ba170c727435d8b5239721acc3bf06b2170c72643598b52396a1a0c34107560aa46b083868683165c6c642c385860e741c2837b1abd0b0e2cb8d8a85470d742c882a306b20b0c1a085ae8827104c5b04577800223742bb45699e4e3ca42a885be8a9f22d42b44523869a100422940818fee1fd451c407984aa020403c443387c616ca204c3d708122d8209cc2590866050409c44ed87d613b228fcb630082153a25cc25909710a965238a490a46147a12fc25f1352276a147c28d050e0a3c1528b6885b30b645b1462f872e2f4c1cc455b8736))) (q (ReplayFast.packedGroup 6 0xf161e28680870f0f1433f435d86ba0e1a1a0c3411b911f061538dca8d031fac34043ab8fd63e1a1cec39d0e760eac75e47bf873a3ae23bac39d1d6d14461d38b6b0a2e1f043df85688a1b2ac42888b648a17142c5b48ac10a190906120887116c50c2625e8b69148228f455f82930611117e00a87748237046c434418f831e22ec22f8c191485224e08d88928d8f1b1c5b148a187fa0abc1ec481f89ae139c2748b630eb615d236ec16f0db903ee08e80fa868711141a14663923a156449287948c9b12c440f46318f9a193433185c0886310c41a3828d0af51396321863089c313942708b78913f098c12243c39e860f0a44ec05b16d11dd63588774913717ec174489996c617dc3fc48978e2617aa44ac1af04a1224e07c892b117a21a2448c7a905e1179658885e4911f22dc3a18250911b03ec126470f887610f412245f58bea0a6a1eec40507b903ee07d80f70f961c3a081cb6102062e54082467d8cfa19fa445c329065a2de2444c05306ee13740ec8da689172d840818b970915221e023805504411fb679784798fda3cfc23c410f821e2d82032c05f00ca0882442c6b917fa1aea440c7d90fae093243ec18904a121e669b8d35021e2d8242ac05f10a921de58785e48a772d9c29d887586be30a430a432d9daa0cb476b48698a8e229c30e43299dae0ca476a48659daa2f7476b46a38d460efa42dcf830f3521665bc84f703ae105242bc6170bbe092c5b28b6100ae03fa42ac065043d18ae5b7855517ca18aa429cb6710e6217c30b48518ede27cc542440f96d222fc207419b96c6066c5c98198909f2d9c0c08c0f0bc119463e6866f0ca10c0e5578302817702ec1274061843a0184111484d9bee17246ff8e148e43167c3f5872090873e9c2cf48418b061e922dcc5b70b710d0e1a18269055a1dd241ece1b1bee37fa15bcb69056e2f3c27148398bee0a6a3efc2c30bfe0942264cf9d1f3e129c26444219c161f7c70642eb85da2f2417541f5876a10820f8c1f103ea2de241bc0970be5207e257824f14ba207a41acf331f4e20ce7a18f95078620c63f58f8486cf2f241b3482f8cb209421cac397179e0e52415c40d16d120a602b845c904b218c32e86b49047000c1d8824e903f000c128481d84ea14f240dc8bd0c3907265b281c9172a072a40ac5df0c2e092c0e648018202012407e4165826e069c0b247ff9d7e3b843feceab0c7907de6dd8dbd03de07dc1274087843a021c11047fb818a093a3fccb630e362a642f3446f96de15b4237449d893a1e5e13884608d8b019402f821a879b2dbc1e6844b0d8a14a21e6cb6f0ae618ac2ae81f907991b161e686c48f2b0974128477d8b5a17823b5c27b06f918365b5877d0c19173e2e7876a8e47173c3ca87971dca3bdc76f872285530f246d48b6516c636540ec82a91b62371238ec5cf0e3919f63ca867c877f1e5c3ca83be88f31e5423c46438792190a2d0c73b0b410b4e1e4873b05460b4c76543878e760e1a2cbc3c90546165c716439d8e760e72332c73b0cc90d061e483408fe70f24154403385460f2401942a787920a9a1acc3c90e760a8c1ac469785460f2439d86968c6f0f24151863687270f2415183928b4b0a8c39d83c90b490e1615183c90e760e1477845c385460f242e145af87920a8c2d747f185460f242cb8e2686ef0f24151837680a70f241518052825b0f24151812c87070f2415183831c01192e005864a8c93002c32443bd87921cec15183bc8c7f173c31f42618b9e0982320c5cf0c8116462e785908b3f173c2cf46818f2e1a0233fc7970cfd0f0e3ca83c2878b1e547a483c48fdb1e5c7ba47eb8f2e3dda3f3c68d0d1e09323f2c24505f21f8e14683908fc32a4c54b8b7a8fbf20d441982508fb7094436788b5147d1f563eb87d916ca21ec39b81ab049a1b8c09a82be8f9f26dc2f2461f96c6187c60985428f8b2d8c021823d03211f0e76a86931dad1ef653b8a7b0c291ec670582351c191ebe5588a8c8f5b0ad415d8244853b2dac77f83a705391eae15183c900a613741bb85d91b511ea618c831b16f11e9e1e5828306251e965b485cb1dc510961f384248f471e5c3ca8f7d1d822da475a8ec91dca3bdc7858f1f1e663d0c1e18f771f0a1e6c7c08f7508f23cfc7978f1b1e0e3bd43cfc5cb1dbd1e6e2e78f970ed21a24320859f0f1f10e42ea84590f25191e2d68b6e80170f24323879b1b4e1e643c7800a8f370d04005479983b2364a3cbcf6f13ea3dc21e4cd5902a2356a151c797054617ec1e4479796c60f2402282a28f2b3d341f98f4a8f27401c1b8478f85520a9a363c1d10d8d1e1e1d0855a835f06bc52047258e4a2d92387c24d09de1cd420c430f96c60934187870f0e511e065b582790cba14923becc0509a9110e047865d08851dee27d84d28eef22fc52247758512098a1f9c3f313722daa3b9c03b0be105760b0815d0d65109e2138b64835f06bc51c47239dea3c3478f87228ed73e5c344871d0ed33e9c7d484411f1a3e423b2c8a30c391d8619782e683cf36ec0f38dbc8587382c4138e0c853b3c1c78d8f2e825b0a7409682c28417082c5bd475f9dbe1d767598ec88eaf36ec3e28dbc83b336ec0ec8dbc876f3c9c1db8f288ea32d943968a41031218a23a6cf811f211d0e3a18b648e970e041d9474196ca0afc39b87408e93378c6f5418796ca) (q (ReplayFast.packedGroup 6 0x290c25e88b50e5e09422fec13f0bf926f61a482c893032ca4181497d8e5e12f2382cb6f067a1c124b8c19712c626f435c494592e20f6a48ecf27075a3ca248dc13d0d65222652a8a5b16f5216e4e6824c8f832474128420b83fe082a3c9c3a71df91cee1498a3f18320a3a2e7c819102e1cfc48d8250819f175422c40c7819e22ac5bc80c707b514fe29f8b1308c516ce4c08792879326042e743bf92fa2514444434d9302216a151c34d128a25f43e083bf0e760a8c1e485b31e790b3e1a68981059d1e6e4c0879a8e470d344c087228f4726041a687a28f5725f44a287aa8e3b260438e4699869a1a62169c97d128a1f041694597928a25f42cb4671869a19c223fc34d08fd00ce4a280328d2f25144be86968c6f25144be8636872725144be83928b4b0d344be89450f8216921c2c945069a25f41c245c3928a170a2d7c94512fa16ba3f8c94512fa1fc21bbc94512fa0dda029c94500a504b64a2812c89bb25f426e438392fa25141c1464b92fa192a005c97d0016377c6fa43bd869a25f44a287c1077910e64c0843888b3260422c49df869a3bd24edc97d1bb927664be8dda93af0d3477b49d591562de41fb83da833308e40e9819892b7256c17849d1829615bc23649c190c6176c4e08196939f0df45408616939b13bc39a8a389397130425d84c5098614344e5456196de15842c3855c93972dbc1a4814b0ade26a416486c108da27742c68b2b17e6290c149826316c210042ee8470836705741fc82510366183a4e4cb2913ba22fc52149c796c210141e843d387a62ea41ed495b87e6256a396c72d149a24da448c8ab11211c5e40b871693871cdc5b7814b0ade26a4164846d1656293c18449c192c626f61f982e893732ca445c400f8076030c00749af807617c45b049ad807617c24d4c14b0ade118a4d3c5dd07a12696200847081bb2dbc2b0855d01ba11aa1acc97d069a25141ac8699130e0e123c7c9810c821e3a4d0c97d128a378c6fb859681372d8c0a2819b0136088a4cecb6f059207e41f24007800e2de24cdce171bc618d24c9ca990eb62a1a4c8c22d16f118e631c835c931f2d8c0218b630282139c0c9498b813e093a205c40b02fd262627382e6930f3afc4328ec093033fbc5958ff08c9325f46ee8648907b381441e482990522da211ac24b0c2d08c611a8231049d25fe2d686148edb1db40ba8b6492fb37443ee8dd2927f2dbc2b6833d0aa91f763ee8b6688df2dbc2d5833d08dd154e49f87ea8a932dbc2a4855292f711ac5db8466805b00b4127492d9e5e24b249cc945127125261f5894892e30bec17842eb80820c74175496f84ea1c3c01282e892db10045b0496b9e661c824b4c8311f29259e13a829e92cb18ec2d0495d84ea25724b1c5fb008a2d8a4aec56d08d5256e02286b492ab0e9419a836c92a715bc11149518d5e253e0a385ec9297101405c83d49293101444ec0b907b1126e44e849a928f24e44a2ccf504f633da4a1c7751d991c861e1872087af02e41eb454997da15224a0c4350fd524fe3ee8b6684570f2c11587a8927716ac4634939825a348249bca3f186a290249ac17b02fa0ffa0bcc17902ee0ffa455c3e111551e561d889ad0f29177e5b388630bbd160e76a85591dad108677185831daa3b5c2f48eb3123a1084499c35d1c2a38aa498ced50cc63b5a496c4791f0124a6217836e924b0c1417f82ec92471cdc52248cb8282118a1bdc05d049d018e1b1806306d50d763e0835c859f1f043278e05059e38643328e2f0cda0dec23f87750ce63b3433e8ee30d063bdc465871c8b431f042d049218f820dea330c7c10cc124563e082ce86b31f041ac46978f821a5a1c2c7c10709244e2b6842f08d50da65b5824f074a09bc1b447958f2a093a13ec27d04c5173e7c683ab1f2a173c3448f810e3a3df428d8fa68be3030c02885f0807f17f41f2841e807b00f401f839080bb0e6c02e839090833b3c420491193d2225a03cc1fb06a2025c03c47939e0e3c8433d867d0d0618fc21c879308b217542cf8fa71f2a20c41e1890f9e661a94486c5c71e251d2670c883d0b921d22485c5ad06921572484cb6100ae041a069c0dd01a611a243ec4e913fe27d423147c79b761f1c6de45e99daa249476b456b8e5221f42f442778ad609da47dca39187e28ea47acf9d1f3e297c46e482f905e2daa044c08908d520be41783fa915b2dac4ca88ac91e31b3c45b8a4291df2da428480570bc523b62e6824e91d71cd42f546f58dde1bd425a47c19c72090471b42a78f820a9c4748db0854f0a9c6e448e99b7636f46d48bc11b4d0d36776834d1dd523767ce864d1f3d14362868aaf16d1235e43d8b6691ab1d9c42748d396c621843fc48d196d2015c20285e283af075c0e98b788b83194c2e048cf857a0f4a466ca8f183e2a12015c3e304ea00aa465cf0b1f4e3c7c7ca88c99e660f0c41848c786620ff445248c59b2a13945b18dc51b8e07646d385be914b0abc4524009964a0022461cb2b0b1a28e214ccb650532140a460cf2f1e62171c789869a82872d8c2fc8142884f2d94558842680b301645b048b98e6e2ac451c48b3808a0a6a457c2cb059922b6454860c8287050c30f48ab87d22de2452c3e307b521c670582311c1921a65b58369173e0daa3f5cb6f0ade18aa327c64f1bee380a340c35f0b5a2dba33fc27b0c29) (ReplayFast.packedGroup 6 0x2a3454282bd11b2236c440884f04962d8420083f511b62364440856f029614d459589d108c6293c50b84bd11d6200c113805a87eb0fd44d48461087610f406685dd07b20f84244840116c6139c0a5834903321ccc5bc8097152112260da81710f2609121fac8db11b222045048a1711d6016c3f385c11006201452042278fce17020dec2970529032645580c905dd01f63b784890541009e7558e21128e23144ec8d950fe60a9c4ed8df11bee380c3a48e2f12421dd4324864f122a19945b1882f069203ac323818903b22d9c79d8f8d0a1a3ebc5b48ec107fa2e6427b85cb055e3b34536866d1dc6275c338802716d20ff45cc84f716c620bc2d180eb0c8e06fc0d481bd03721d9c53187af09d2065401d814b0ade0664448858716c200fc3c98732804f36a42df84dd1bda266c715835d0ebe277c0a5856f09ce28c47ee807d0eda05bc0b88a8d13fa009c5b482af069227f45b184e70ade052c1fe85a30b0e14d45958891050e27442318239048a293c50b8a130322290c149831105be0f6401c821d044e197443187c907e9009e20f870f004e0f641f983e30be2023c41b8b608be32a7c7be8a2308c217c4529407d96c6139c0a585a31f1a01f42d18b630b0e052c2738199112101f60cc807d112203bc264407d9b2a1fcc153864913b6251c46289d91be2193c71089151d5619942e5866d1bee380c3a48e2f12421dd47668ee313ae19c47868f131e3e19ec35283c3078a1a0c5b184e702961aac11881d90b7e137415783491fba18fc21c838906e211642ea859f1f4e3e541d584790d461a6431e85a116c218ec4d686351bc628945b184e702961aac2b78349083e1ccc060883700fa2a7254fca151426149254ec2110d8e093a548c0e1072d00f626e8634804f0ff41e3802705de1c3c17b803c83132d9c5b2850d031221ec3b382bf0c220e8c3238b6108022dbc1a487370e822d8c41784530182030c2b7870f1216154c5958594938710045b043a390f61d9c42787d70fb213bc1d141898a1a2d8c5b483fd16de0d245b2887b0ece0afc02c882f055e29b40c4864708a6139c4e1843d087617745b04189905e2da45b2887b0ece1cdc3148741057e2a34542884f09d204d44408a31034228fc0c4814b0ade28242308a5d0b011e567938f29076e1e522c0c4b10b012a1e31e89310d312a0e75a8ec88f2b26cc3ca4a7d9e3629ee76f89df1e0d29d63cf89de94e700ec0ca4a6d96d20a0418b831094d708c400287de8e473c4c70187491c5e24843ba8dff1c2a19ac7668e2b1dc60d744eb8eb30ce23b243914a659bda266a531c7dd14c32d9c46ac87b11a92966002858e94af20c47ee8a2a8b2b16545b2499b9bee21346ff899a94a73c4c7868a2c94a33c1c7c08f1b0fd92916715835c946f13746f68dfe9447225c2b7846114660a04511824e946b01f42f94a33873601743fd4a3180820c741764a2d9e3e19ec352867d07861a0c4188a2b9f2a28a67d3859f0f1d289e37f8460823304645bc4a2583f227f2511c07d012617ca4fec1fb0a8227a61228287850e098a4e7c58701c20e6a448c2af1121272e02e83ca92e3277460c8b25113509de1498310847f08fc13b42f18ebe277a177c2f117260bba44dca970fc2115c58c8a40912f15bc0a584e70e1e118a44ac58700b9223e2d785a08ea31d4444a482f93ea27743d9c4e713511e4e060809701f91c7e34188310e3e1c723b2c4e91351135650284d48e6710f438787ad13591bfe25784b1049d1b7e5b7870f0fd51a8e7848f1b11821e4c79746978e6a225a329c0950205187e0fc86da8c03188c30045fb8e5e297c51d45f189623e7a2f3cb11161a2dea2d2c6970b961a622b5c63d0d31153e5948b65111e22e2263c3eb05d113164548a26898312b452140c7898a130c063827b16de26945b044198e66106225dc1510e51057e0af86b28913016c41742a38546169478985c70d45095e76a86ff1dad080e458876483fb0d241f586de818f272c5b18489018d03761e98b60818f2dbc4e58b63098212ec26284c7098614343d987dd178607e40fd89cf0f7a2d9c125887f0eb621ec5b0861516ca29fc533877b09fe14045b480c7166e2d8c3ad8349121626941e98b2b017217741f989e513d20004131861f0ca61cea063c46308d6054410181fd0bce0aac44d85fb07d20bb42f883ff048a0b2406e80c704c62cac0f182930a9e095c521856b022e13b23d9c4c109861faa388c7d913f91afe12d86ce8ca70944152865912e1187e5b181430bf21ca414d861f0e22057c12686530d7d150e5b187b30bf2150a510cc1913d1287e7108964943b055435c4a1b940a1832227c65d1626113c29288a70fcd1d7e7608b691d56172c3af4a198d1e1f9c1f789ec8ec71d8c3988910942300ec3b981a50bd9283e45f89b893ff016c0d649fd8cde17024fdc2df032927e61fc86590a4d27de3eb87d900b622042a389ec93df0fcc1ea41ad914e279c0d649ed914e06b24f5c3b7049e0ec679383b11e511d1e0fc85fc8b2b061c2ca81af0e8e201a3cfcec116d23ad4764879e93d3048c09389cc90473c9c79483b71046145a4f2c121024a2732417c8a7117618722fac72d115a20ba120c8a70a49026e1208867013508c670582311c1905865b4805b02c204f42fa88bb07bd180e30185f5854217d412649cd8d9e)))) (q (q (ReplayFast.packedGroup 6 0x5560138b6716c614340aa82ef05f6175c2d6834907b5175e286802716ce218c3b3816b16c6139c3d789c1152e0d7c441879d054a24da0aac3ed07c605520b5cb6f0bae05ac1f585ad16c22b8e1a483d68baf2d8c5b38b6509ce05ac02185d716c6139c0b5804307d60b9a2ebcb690bae20bc36b416b82d62dba4adc95b05d92ad617f895b1249285619e8ac68a3b3e747cf8a5b1f3e12d437a8a550a39251650a8a130c1917d61fc86cf0cb225ca0aac8250bb605542fa483f855e251230cc3f90d9e186412845f5962617d217ec33d05f92026451860e8b2f165c1ae416b96ce009c5b1850d105e05aa2cac7c9156905ae5b2876710f61d0c39288b90e6e2ca42ca87510fae1f5444086690cb21f9c542812b101220fc0b586bc90171cd43e5880a95c315bc56fc70f0aa92b762868a8509ce0af41744945867a0f8c4a24ac59e422b1478347458ade1d1256dc70f13512b664cc860e95af1374319497996de225c52789778e1e17c2452c33d1149135650184d491732ca445e89f1117124764bb897911f5186645b88a90c31001e48e80070ad12b5615489d895a73b844ef4ad184961782567c17102de09141fa8b60959b1abc2f64a01942e28041cc4acb936a176a018c03107352b261988ac787c60f62562c8c71df9156e142855a931f263c3d649cb8522272a331cd37022a34d21c2c3850d3234dc69a88791daa3b5c3798662958710341a84ac190c61f9c4bf4abd9a6a046608b811895672acc30b4ab78e2e1fdc3fa81ae956b218c3f28ab398460df22cacb650ece21ec39b8594826309340988298946728cc2d0457d9f3a3e7c25a84b1095e15f22d2c58f0b492aae39c8a40955301044c4489d88022272515c3c308f20f141d58683145528a601d82ec8fb704a409181270fb51a267ca879b0d123e047be851b14510f5e20083d695470eac7ca4a9f84f625b42294a918992091c4004a5385d2258c35a432380b20c8a49fc70f127d28ce01e863a944b16cc78386a51f3a3e7c78d83c30962297c4188823125a1e6a34bc7cb0d2d119e2338bed08c12876387857a93fb3aac5b48ec10b9615aa3e0ced51dae17a43e049bd943a1ad24d8c587083d231652f864c8a8b36545b18b651b5207642a247ff93be21943ff48959d920bd243ec79f151213a430e43f588020fd2391c9150cca1c8a1d6cf271e520eb41da8b788fc32dbc2c689bc8d970974127411b88ea11cc24f8a32804f009c08d8b6f0b1a16b41a48483059118be2008a228c3f17744d245c19c5e24820dacb6303e21b2c4f5411b96de1f845b3850d16c6009c462861d036a1e7c3b8876d13fa2ee42c68b610b82000408d829306a218bc4d68a230c3e09122e0c76f0eda2ee415087e704aa18bc2e047e58f92218c30b47e188022d82317cbb905761eb4511861e836b06d42008b60836b009c4fe8b63057a18bc0b78171036206d41a48b610f26288c4d8462f8fca2d8c46282bd004e27f42848b6916ce236c46c861d06922ee42868881109e21cc43f8b61135a288c3648515135a1b6c12285dd10fa025c2f981c707b22254317808f07da1f84293423f8b460fa411f49b18d9209123f0c9ab13621f82511c58d09020d4435847e596c60af401389fd0a122da45b388d917721db43b782a10fce170612a858d0fb22d842e089ad01321ac430f87e493fb2d8c01388c50c3a2d9c2868b650ece1e7c4fe8b63118a1434013861d16ce2d943b3879f057a0d242c6829107fa28c402e89ae93fb2da446c88db13362d924d7c42f0a5e27424a9c14b12a5266e43d8881109d131e02184c6918b2d8c27348ab88020f6244ac2a10a8e2a3243ec255135e09123f1c58d048a0f943f1403180ba00c405d47a58c6e18ea3d1cdc513b10b9e17382e88f3f2a246208a848dcb1eb4364461d885e26a21a8c35107e9121e2b984868b8b17146de45f189ce27422ebc2bd098d0bd676f89de85cf0bd417345458b7e1372046c08d0bad14560fc84b783f60912259c1f90a8a27f2244c6af112a075a0f8cf271e5227ac1da83ad03e10fde7be87a513ae3c2c7898f1f0cf619f47c6879f0f46277c7938f29076e294c4d988f487eb025c1c843999516308c5474027804e2dba0c4c6ff1f3d03b620085dd08a5009e5b1802703121434076816f02e22d8414ac4e7105e0d2420084530182177438788970af62744527873a81db2d8c273814b0692009c0c48b610802114c060873313a2033416485610d8203b411387ad07a508862ee8836843f087c5d88220844f0f841f48b631156075c11c819a837b13746f64027804e2dba057c0af072203861498294819321f454440c58526290a012cb630e1e05c45b184e7087a1c3c3d68a11004a0f1c174402796c620bc2d1834901d6191c0c48b670a1a009c0a5856f09ce089c5b38b63105e0624013814b09ce15bc2d1834901d614343b6876f0d9a06640648b6316ce0624417802709ce052c3b681990ade168c1a480eb0c8e14342c385351656274423180cd149e01f44488b79097a290c34687d90b82144c1fb82930132200c28a83990dca12dc06286c7096503260de84e70ade0d2412a868d0fb217045b0809908021ccc1cb855713a207e406680e10f5a03245bc41bd8542016c03e80011176118430e80cd031e12b425884af11222de4127851307ee01740de8518844f) (q (ReplayFast.packedGroup 6 0x282c2f88979044e183429285350a8207d4047823701c617ca151ca09151908f63d984e7029615bc116854102aa28c410ec46117ce009425784b1036f15341274155965224dc5218735117a1f9a071c099101903765b4804502d613dc2878b6316ce009c28680dd0f6600e42d68b61014b0abc202822c814312ac254824e80732d8c273856f0296118411f8b290e22055429d81910076225c0fd8953043a038c01a803911220294050848a82ab2d8c0a584e70eda0a840cc88bd0982224206ecec116d2172c7558d950fe60a9c32489db006e0aa44ec8df10c9e342c4a385451bda20f433086650cda01145328e3112421dd47668ee313ae19c40b584f70a1e36a45b181d916ce009c2e3850d1f5e2ca406e8b37167616b469081c11a6e0a9449b8a430e5e0a8a06ec50d004e2d9c0b580371b522da428784f71a16251c2a28045055227646f68de314ca172c7608eab1b2a1fcc15389db1be220f471889210eea3b3477189d70c92193c33086650cda19c40aa8f3b1fba2ca428d8b6303b23e342e38faf09ce2a3411f812f1a42282449b8a430e5e22dc2c789a107260d743af89df1e1a08f433a8f3307860f14341863f0872037422c85d50b3e3e9c7ca83ab08f23cbc6fb81b6854722dc2c7422d887a10ec2ee83d106aa0ffc0b8873283833cec7ee8de316d226841ae875f13be3c3456286751e660f0c1e283c908f2139c797823f025e37dc0dbcb690b963b0475585af0b4227f47848e21077905567ee87111652378c5b482af1a16172c7608b6303b23aac2e38d951f5e308c1508f3b000222f40d58a430e5e292c527858f16c2348420289a1072638841ae84e70ebe08fc4ef812f1e1a08f431d86751e6616842f883c313fa10f41e28f090bba285477e869f1e5e11e46fb83ab05460d32097ce0b1c1a164c1168890808b2d8c5b482af004e2d9c0b58b990a1e0704097842b09ce28c47be8ec10b963aac6ca87f3054e19244ed8037055227646f8864f1a16251c2a28ded107a1984332866d04f62d842028a151dfa11fc2eb8d211e763f74431865d1b5207647c685c70a1a3ebc2e4804516d20abc13d8b61080a28542eb81550b5a11c20aac7c9165209ec32e8a8d036e06340d5860f0e5e0fe437c844f0201011669b86b30706011470a82e71c620fa41f089210eea3b3477189d71e1619d433e84030b5a14840aa440396c63df477e8f3b1fba19740ec85c71b2a3ebc54681b7031a183c4ca8e21080514865488188889f092c42741b796c6139c09b865d0fce237c39a88e1126e166c2d8820115422c440db442b96d20abc13d8b61080a175c50a865d1626149445386970fcd04be5b18b69055e10ac2738a3116ce27047be81c1004e3f744318ec10b963aac6ca87f3054e19244ed8037055227646f8864f128e15146f6883d0cc219943368f8d0b8e14347d787c90ca225fc41f8efd08fe113c59b8b3b16c214845b4840510c61f244bf82af025e20941f6834907b51486295811d04ee21342908154831306247ce41559e762da42e58ec11d5638c449087751d9a3b8c4eb8f0b0cea19f4341871d1f4e3e5441883c31e662b144ef81550ebd14e652a8f9e8a572ca442d824d0526096426845219f3a15f437a8a5b14aa1482268c3490c3e10ec131444f90c61f2430a442b83822da40138b6710c60abc28687c90d2e25fc5b0840508562cdc59d844f16d2101443187c912fe0abc097882507da0d241ed444f84ee0a942ed89b513de115c439876a88571f24431861483832da479d802716ce3f7432e82af1d82172c7558d950fe60a9c32489db006e0aa44ec8df10c9e342c4a385451bda20f433086650cda05ac6d48b6303b2171c2868faf18461dbc0e0827b0fce38845b0818d1c5e10144908a150eea3bf4766847f1dc6275c78586750bae14943078b13132a3df433e840283832d9c3b8876f16c61db45b4802702d6143416f8a6916ce1dc43b78c23004e14344318b130f9e2ca4328824d117a06345218a4714921f24431865d0c2e214c43f81c116f5100e6908b290b9206ac397858f07063854715835d0ebe277c7838f211e660f0c418879b1f0211e4797869f13fa16846fb87a487ab26dc2f242df96c6139c27b850f029615bc11f8461033222442568277965219442688a42847b3c847848a1f13f907061ba89b512e506a6388885a80cb2d9c0138711054100de0b58b6716c614343b381b9038206a4032804307d62b742d6823d032a066c274813f07320af401b840301722d82032c027141e01920dfc8b90fcd01965b380650a1a1d9c5428a8b02d606a40e081b9004e16b4274819516d20abc13b844f05be06fa032c02700ca283c5b441bf86920f6a0aace21148903763a590070c8e0dc2032c027141e05ac013842b02d60af40d481c10372009c032827b16c210141ea87af06220a4c4dc406580ca05ac15e81a9038206e401387af04ed01965b182bd05de055417d816b16ce01942d6834907b501965b182bd05de0bec17b81a9037e07040dc876709ce298c56e853b0076066c29c813f07960ffc06e83d916c21774131852b110e019407f442b96c6139c27b850f037214340a5856f047e06642308891095a1cdc49b43d588560f5213bc9b9089e09da3d7c2dd13f5113e2028b6082ab0af45b3815504f62d842028a15089e175e1f6842b13dd) (ReplayFast.packedGroup 6 0x16064eb8f0a86830d044ed42a7854e276a295ce3112410f9e6e389d8836706cc5b5403f807e2dba046c3e7011913ae49f8b6e89ab0d2454f44c193362d9a254c27b138d122e146873a819b1dc406644878fca2d9a22fc79316c111662438b6e885716545b34403925627b20ccc19916c50f56008845e87070af446f435d90de0f521a6c9e30d2d08fe275823e866f2acc5b342358f961d8a05ac27b046901e605a807886571f5c4f187350da50c160a8832a85cf01645af861a85bf0a4c19b429d8d460a72151c6ff08cd03365b2861110f61c92065c0cb019a119a14ac2c713d105ae05c8b6081c722247cf40dd8ade1552032c3750c1d00de5b18037105e2dba01bc03716dd00e615d80e2806f01945b38027006e2d8c28680390b5a0a8c5b0868f0d1a22fc594823d10b6286400087b3087a0aa201cc06516ce143401c884b052a2a1201cc06516ce2d84346803704f6009c0b58b630a1a0a541cc8a85007213a43b6884505421ecc366881b029615bc21e873308c207ec1aa821d00022ca44c081550e5e0374385864c85530d2407642a396c209ec15e89a4852b009c01b8b6700ca1a3411e805a84ef1be41fc423d8e6a26020fac1891f4d07061a488aa80cb01940b587c4836f2d8c0b786a6831f19bc32a416180821d8206ec18f16c212bc25885dd036d01965b181c10a1a1ecc21e81f5057601942d6816080cb01945b3803703822d8c3d9843d03ea1eb40fd825505760ffc273856f0296118406e802702d61434542876d05421b3440d814b031e12bc258824f0a9a03045b041f580ca07045b187b3087a10ec06e816b0a1a07d411e8a850b5a1ecc21e843b0c3e2d8211ecb630382139c2b7814b08c21ecc06e8b67004e00dc0b5850d0eda0a84366881b031e12bc258824f16c210f421d856f0296038c2ee873307fe07ec2a6406580ca16b42868b6303821ecc21e823d0576058211ecb630f6610f421d861f16c1058614a8b6080cb2d9c28680dd0382009c0b58a8510a2019415d877116c61db4273850d029615bc366889708c207ec1aa8277095e12c45b08237049d01965b3850d01ba2a145b1885110c619740e084e700ca009c01b816b1382256c3b88b630eda139c45f850d0f66052c2b786cd087610f423081f5017a0a840b08203165209dc2fd8580846f030410ec091146903765b38027006e22fc28688db11b203720fac255048a038c5b041c196ce009c01b850d03822d9c0138037117e143446d88d901b907060fa850d07322cec0e041f58e2200e20e0ca971526224c45f8b291302272438880dd13ca1cd45248a03140a0a9430189cd0bea0fe432c86690c2606ae4da882116f506a64db887681bb2ca40d440a582e205bc122407d8fe21682032cb67006e009c45f816b16c6143428784f7060a0bfc17783e900ca02945b3803716c60c1417f82ef07c6009c1f6850d00f90296273814b0ade2ca44928a3108c2290c01d84b1095e12b444b824f112207ec11c806080fb22fc594898113921c444f2873500fa016c545889309aa216c30183f880cb0c1432e8863156a139a01bc03716d22d84022c2af07d625245f3894a80732a1444982a0806f05ac5b4850f173236543f982a713b600dc15489d91be236a45b3802716c6143468589470a8a37b41578045073213a45188065007209ec5b080a516d209ec1578b6101ba16b44d240dd9fba3b045b485cb1d561fcc15386490c9e20f433086650cda09ec1578b61080a285477e847f0d1a3df41cc84e9146207647d78a850542388445e82031c5e24843ba8ecd1dc6275c13d8b69055e2d842028a151dfa3c2c6908f3b1f1a2ca42e48a390e5e163c1c18e151c560d743af89df134a168c5f383d90b660f8429040a58f66052c2b78155014a150410e403980ca2da40b58b63007216b43d980a516c100e6032816b16d213dc2878b67004e143401c8b670a1a0114542877116c61db4428806516d205ac16f802680cb01145b482af02d62d9c0138b630a1a224c032827b0fce2d8412c8851080a16b422980e307fd01962868b67008a0e6454b8a93004e13a47608b690b963aac6ca87f3054e19244ed8037055227646f8864f1a16251c2a28ded107a1984332866d02d613dc2878da916c607647d780dd1bc608fc319812f1c2a38c449087751d9a3b8c4eb867100ca2cec2d6883f16d2172c7608eab1c6224843ba8ecd1dc6275c2e38d21038234dc69a8945132e13f2032c50d008a009c44980651509038e0b889ac81bb009c5b38b130a1a01141cc84e916d2218c32e8a971526224c3e48651054225fc5428b3b107e285c4a287150fdd01165b482af02d62d9c0138b630a1a011406e827b16c2101411e8b6701ba34847608b690b963aac6ca87f3054e19244ed8037055227646f8864f1a16251c2a28ded107a1984332866d008a299471889210eea3b3477189d70ce205ac27b850f1b522d8c0ec80270b8e14347d78155149a292c2c781c10c8e0a8c5b380271652171c7608b690b963aac6ca87f3054e19244ed8037055227646f8864f1a16251c2a28ded107a1984332866d008a299471889210eea3b3477189d70ce2037413d82af16c2101450a85d71a421a340b584f70a1e2e646d48b6303b214347d7876d0542212c4228773117a06340d58a430e5e292c527858f03822f9c1ec814b0ade))) (q (q (ReplayFast.packedGroup 6 0x1e7c3b3876f0ee20fbc0ba8fdd13ba0e64192850d16d21c540628b670986009c3b38da90ede1dc41f786650a8a3aac0628b6716d238845b181a303b236543f98db10f4637dc1538df11c061d242e087750016193c21c8ebf1d9a199c6f68dff084216845328a451d663b24589851b1f1a3c4c79d8faf0b5a285c16f87c503450b7e68588630cba1c6439d8d210b1e17a431b876505ea18f42ca82de864b378c070c4e90a3627742868b690e2a3e3475580c50986009c7108b63034607646ca87f31b5236c43d18df7054e37c470187490b821dd4005864f08723afc76686671e26168c79d8faf06ae16b40758a090f8a052c6858199128e15145328635148a3acc4208ec90b420b0c76a8ed706520cb444583250a26164c2c3851912ca0a5c31e8ad30b2a3c7c33d86a507860f14341863f06e2033c2cf8fa71f2a0eac23c829d070a347c2008351091603821a8c9cf06a200942f842c39a16365417a85951e3e19ec35283c3078a1a0c31f8371019e167c7d38f95075611e414e86990c7a2594161858f0eca3482429c96505ea0ca42c942df8d320b7a30ecb6309ce2dbc30e8b6303462dbc062850d16ce009c26183570b5a03ac42887b30ade052c29a80250876032406587710a260fbc28c829716c2100404b80ae901b27d45424217842e081420f4665825a3482300c5651361028643c80a10f49148e5218c19147d009e062802716dd13463008322852b236c406422d95c21c3c0fc8294818b031424187e0818b2d8c0d1850d10a62dbc332835713ba08b415e8b610072148c06080c50e1e1342116cb63034614345b380c710a62dbc332835713ba0e6411682bb056a2d8429182a9018207e436f422d96c208b2268ca4f0be108b650480c5880208b416486c116560314268486f92ae25341f18a528e33048438c873a8e2b277438a485396de2d8c3d9843d08760aa45b044fd967613f2426c061049d20fe15e84c68ccb2dbc332408d8afe0232406c92b125e2ca445f885a8ffb3b8c2d0476592ca172403e450b9d6a210476485a10a1619522a4cb6f085e163420f41ad80fa18dc0d6450b8ffa2b4a16fcf1f053a19ec3528a2a835b17244b241a396c62d944068abf107e068c2618b6710f61d9c5b782bf0b5a06b43cf8a85151227d43b241ad834e06b2064c0c91509068e406883f0fba2d942858abf0e6e2d9c5b783570a9215bc595855503462204129870f16c203044e18452835f2cac46181af05bd20fe5b28b6716de20fc2d688d4907f20fc5b1880d16de0d5c4e1845316c2030c0608896907f2d9c5b2850b157e20345b7835716ca1d9c43d89c308a627743dd8b2b16de2d8406180c105921c3a3ddcb650e6e1d0440387bb101d0b0616082868f7705a43dd450b901a2d945b1850b16ce21ec5b7883f0b5a21343b385ab10fa069c44081350e4921365b7883f0b5a2d9446a8b66909717fc3d885c4907f20345b78b6106ae1f84223844501d9173e48c85ce876b10141da8452906f0fac1e94821857207f23b5c7e708550ed6431876a800f3ca41da8006902f047c28b481187d62282159c2b3145120365b786648fe30be441b47e596d23b042e588948fbf19642ea433b867619ba3edc4a112251f3e10e82448f7729040d7870704a11c4670c87490f621c421c4c7df000608c21b8c38906e11c2643d87c90e111ee62c989648f4b2af469b46398b9218e2332c0c70cc91e6e161858e8e571efc76647098e56205c384479387ca20da371c6e316c91dce60588108ec7196456c47619a6e13f469a46e38dc60934308887b057d1d7e10182508e97229c40d473b8f921c5c3f743b385922cac39b88fa87030e041d9471d8e6e198238aca210fb50df65b387c910f60df2388c1f70f451c264088c0b0e111ba64268a448cb71ee43dd8b7a8c27196c3348612889b1c145f7844c8d4f0abc1ee440393ce100a351c12d0b7d1a5e77185808ce30cf4337c3e307a5199601b8483004e00dc3f0444d867a113214ccb6511b2016c47f8298804f130c0134661965222fc47d46558b2a28b2328cf211e6507ce6dd81f31b7919267ca8f21119101f66f18df700f918ee3e488d48bf72c9c37441ad826a2202013cb67006e009c5b181ad0bf618ec3b38b65177214245b4876d0c2e0a841e08b61000203040618245085e139c09c81410a5a118a31dc86304f616b43e486148bf72d9c013803716c6180c2fd876716ca14245b48617078117ee5f3850d16c616b401b887d057a2d9c0d680270c2e17ec02d825916c2177422286c88bf716b45b181ad04f614ec286803710fa0af45b4850916ca298c2fd422b845608a43d443c18ede27fc15041ad96ce009c5f3850d006e16b45b186030c760f045b281ad057a2d8c21784e70be2052c306847502e207ec0fc889e8c772d8c2d6803716d214245b28a630c19186e3fa87ee8c2f1a3438841ad90fa1dbc0d682a10fce1c421e0c76710f621f442788db13ed0bee15782fb07820bba2c9ce0b1c1a164c4c8460d885e17c42b784730aad17ee2738a310bf5180e21787b28b8b17146dd42998e620a622fdc14b0ade01844d745f587fa11c22f2c3ff08a5175612883f90c2505c65b18171142103d634780f50c050e76330839c8b6324541ce45af8cc2199221cc9150cc90e2621c8388870310e41c045a193ae19c22cac9d71e19) (ReplayFast.packedGroup 6 0x945b740279c2a14aa012c1a3018a00c401f802706ae00a41fe8b6300d205d45b3876f0ee20fbc0d382a104aa00947608df71b2a1fcc1538de31bde380c0ec87671b5236c43d187490016193c71085c1073a3c4c7ee8b991e760af449c85cb09ce29b42a2866d0d9a08c431a8a6512ca291475a87bf10821f942d085951e3e19ec35283c3078a00d2012cb63029613dc15e80eb05fe0c1c1778025044e273c2f840698052068c28480c50b56009c1ab85ad006200fc15e81a70a1a2d8c034892f130a260c42d8253096620bc2738a8d148628c45048b6115b615bc0a580c10a9a289a034c1a30a1a2d9c0628031004e069c01f8357005202847608b63029615bc1fe84f7173216ac71085a30b5a36543f982a70016378c6f7864f1bee380c15e80eb03b224e42e5882f09ce29b42728a8d025e28c438887a31d5617046f584390eea37fc3368ecd1c2a3b8c52285a11d661f940348a170126094c09b84b30a7601844a9824f045e08a4448409396c616b441782bd09ce28c40a5856f07fa2e640d38881109e23ac5b0824b02ca00e422f853b09660094030895313162742034c03f03462d8c0148031057a28c40a5856f1e2614247c680c50b563ebc01383570b5a3cec7be87b31fba14d42a080250caa06240498069072902865b1814b07fa13dc5cc85ad057a03ac17f830711b60bbc44083c709ce05c4427824b08be009416089d1048a273c0b7822680532d9c5b181a3004e0d5c0188b69005205d446d876f07de069c150825501422d845dc80390c5e1d1c19240a19f1a03142d5803116d23aac7108df71b2a1fcc153803f1bc637bc7018b63034607642868b6700521d9c6d48db10f461d242e087750016193c21c8ebf1d9a199c01388db0ede0fbc7898fdd034e0a8412a8a791f5e16b479d84e70f8a052c012894713a226a42a28a4f0e2a146c31a8a65148a3acc4208ec90b420b0c76b88e50a4500a65b1803116d2139c0d188db004e2d8401c8357080200a421784310b1a274405083ef0c1a096425b40a188ea2d8c273811b159e1b32014cb63018a16ac0188b6909ce3aac7108df71b2a1fcc153803f1bc637bc70181a303b214345b38027034e236c44085ad128e13943d187490b821dd4005864f08723afc766866711aa15145328a451d663b244208b61007218d4427824b06ae3cec7c68295105e3c4c54680291412285c7ee88eb01c2016c0b78255048a1c3c245857680532d84200814b1d7e16ac7d78e210b4616b40758f7d15b6032c7ee80c1012e07ec10b8029043a062201fc031004e069c06280eb16ce2d8c0d18b6f0b5a0d5c2d1803f05f602840ba876f0ee229e4150816507de09540b18b990a121f2415e850d09ce28c42638863156a256c5b08a6d07060c6417b80390e66238c13184890c8a091440a873902a606bc1bd40a18b9237dc6ca87f3054e2d8c0d181d9018a2dbc2d6866509ca1e8c6f88e031c32002c32f8e210b820e747558775007e172c335850905f613dc5cc802700623cec2d1850d16ce1f2415e81a701d6139c51884c71a16218c32e863b1582213c30a82191b5215145b08d2113e60d34125827b1dfa2994475880108fe29140a88fdd1d66119c4208ecf01421bfc2c0863702aa259416f40af96261c4c30d8910807f2dbc0628b6303462da42868b670b56009c01887c9007e2d8401c81a715820d5c07584e713e60d3447581510196119c23b82950a2614642008297112e26a400a80970a6a02ba01fcb6303462dbc06285ad01ca2d8401c8d210b5600c4013850d16ce1dbc4318d0b1c4217246fb8d950fe60a9c0ec866509ca1e8c6f88e031c32170475587750016197c1ce8ebf1d9a199c5b487670a8a37b46ff84210b4229945228eb31d92236c1f78f131fba069c150816304aa36a40ba8faf1e76168c1ab80eb007e225c7c687151626146c38c858f0c6e139c38785f102960664161888b09561f0a072cb63006220fc2734031804e0314075850d16ce2d8c0d181d91bee36543f982a700162dbc2d683570062140427b8fdd10a20ca46f18def1c06193c79d85a31c423aac2e584e7105e10e40978a85127238640ba87670ee213942a285c107de1e8c53286350eea3c4c52289650cd63acc2d4884105ea16842ca8f1f0cf61a941e183c5006b3c4c1578b6305f6168c2848f8d0a023ebc27b85ad01d615bc0a58199112203bc2c384c90d0618fc1b880cf0b3e3e9c7ca83ab08f20a744fe82ff060e0acc4e78391073612cc2f880e5004a00d410f43298a1a2d9c0628b6f0b5a068c018850110a2009c27b835701d62d8c273882f150a05d43b885a3055e0fbc5b0803909662d8c01c86cd0ade052c0cc88910b0e107c21d843d0e66177456187f1043a0a0454e42df8b963aac75985a905ea14047d785091efa0fdc5b082af1462131c2848f8d0a023ebc5cc82ff156a0bbc13d83e307c23cec77e85210b650866437827b142900c60138b6f018a16b42868b6716c6068c261861d0f3e05d43b7877107de0b7c01884e913ba0e62018c4830346009c1ab803108022d82018cbb916c61d1c2c6848f006216341fa8b6080631eb4192803b032a0bb40e88030842f168428588530ca900fe2c68bb9080200e45118747042e0c940fd80c10fe2086401f43258dca091216fcb6f018a14345b384c3004e18745b181a30b5a)) (q (ReplayFast.packedGroup 6 0xd165b583450d85046e223811a8ccf199c33589871d9916fe4a385be8a7f14fc307464590c61974589864481b7036c083453f84f214fa2f2c0390bc908d643d82350ca9115619e8454816f0a4c29140ab815602dc1cd46cb90f2198c365858e90fb36c43d1487790fe1cfa420cb690042008c42043f187e2139c46587ac90eb28f46228a3a90df380c70c48078cc629aa185cb6906220c2c286880690d300942f1485393ba2ac4520484187fa16f241fc153039920be13c802490572abc4158366902b2ac44914813804a2daa407c6cf0a4510a654c8428900f0af4158879e864b09a419246a996d20a2447742ab85562d920d4cb3710d606a20a6c14d0c091a8612887170cd2204a293c6a90d42149a3fcc72f149a277451e474b96ca0564155c5090599068e5b483cb0a12068c3a541e98c2e216a0f1c1e303ae2de40f482aa8fe313a454c86cc869b1dbc1a647df84de0bba3e5c50d115d1cb6558872c8b7b2da415785bc8bdf2d8c27385ef16c51ade3b38ab1150917be36386b7074a01042f747ab90f21d5c52c80fc8ef7135c3bd43f187e2010c356426d89ae1404269409d813a01ec0e5423384da08ca3d3c4d7018e134a20cc7d113e6106213ec3fd07b5099e133827c8f3b15b41b78275149e11b23cdc76716ca024c3ad8b628ccb143455782b689f32d9c3ad84f8891309d424445458cca15121bdc26b06f50f96387824507ca0a1e135828682d3203c0b488068f1f10bc24c84688c271c5c1fc861304a100b604e802c83972d940e58b9903991dce557805b151517ce2008ac881232ca43dd407f80fe02442f9476b8096041a3b1c2c50be91d5619e8b6a8e971e9c1274749814e024c5b1473387421f0a38ec2af081d128e78384a28e330e9c7974099813209fa389c67b0cfa1a0c77e8b6b0b6618fc17a83710bd2033c28b896a880723642014711955e2da2383cb2b0b1a1cd425e47058dea038a372cb2b0b1a23ea370c87b09b51b765b7843f0b561f8236ac96d09b903162c380c4877f1eac1df8b6281bb03745b746d385f203b234cc127023e04943ef407582c601d42304341868236ec15387f31b2a364c5df8dbc8cff2dac1f189ba86732dac19c893c874713a4550432192c60c8209bc755026d02be3e580ae8583310444d41e783ce0b02192c2f906490dde1d18b66860f0ddc183409b90c6026a10cc21916dd06be0d78b668cab1dac5b3465395c22dba322c1290e310a6647e829881eb03e407a4367955e0d9a0c5c183031518063008b6e81270ac4049403f807e2da20c7c92f031d11362268b6e8c771d8c5b546398c762d9a041c24b010518de43a8b668c5f00a433f4617925e185a204c3f308110d6e045835a8c3b16ac15c8670803b007400c80fc8743008c00f80fc83272dac13783a110d1037e06f8192873f052c1cf461b8082186a1cfc4e7073d186e18e86d48c1b143454645eb8a2a2dba2dec3cb06272da41888b990625165e5b785150e09161621a84d88aef049c0918ab111e115360b98b628a731ea4271452196d20b14290453396c621b43fc45218a02234228ccb61080a015c40041e383a6078c155417d880a05f2289cb6504961ce45b1802502ab0554285cbbb0389137613d83d886cb2da4284805706ca23ba263c57301160db2261c3cb025e022c10f44b78e7e1f2436844a39e4219ec33e86830c7e0dc4067859f1f4e3e5441883c3074e3cca244c31d1551120e0d6879b12c911d655d88fa8843093c138841a853f09ac14f440b9e6211e21fbc5bd12b50e565b286af049e055c0e4439180c614f21c2c23904450dee0a5853286cf2da428682cb0bc60d965ea830a80cf09a420e82868093019c024839686b72dac1b3836486a337ac7028748868f2aec38e432d84f60f42194c29100b90c1e4a386431b621e8c53241a78b3e069a17fcb6f0ade10bc2aa42fb904624b2003c0071e4d07de12c87e683cf0e4c31c410996c2042432940e381c63e720d3c6410f1e033c014838081fb36ec6de81f716c617645b281e7034d020e04c80fc80eb01d404181c885ef075c2f642df96c60e9435b894e85872d8429784990096091c08881008583251c3218db10f4616fc26e8a651bc637dc2cb40a7858a029a159c3f307a50a5e4fe869a81130224231429596c2015c568810082ab092c0aa428387fe00d2053c0a716dd08ce1a382c0814f08cc43380a70eb621d2131c47f0ce508ce13d85ab0be908b63ee8614825f0c5c18e812e845709240bf422985060c5c18a418b83161dcc383412f825e08aa113c9e10e95029e0538b6e8433145406e40a796c20b1401480a7069217d406080c30459085e14988bf11a1077e17a85b2814f029c5b741af90ce1f9c30a41a783be093a0d1c04f09c505f62ee83d882f72b4407e4171849e0f2c0278314806305f4018416380f602740e441558e721e7416641378bd61b4c0a88468825f08cc117824e814f0d24053411b83f21b72053c5ab014d03be3cc87a281d716140ab84a3092d02a643985e0814f0b14053844b015200d45b040e5920a240429140e18dc20a9432c8884814f0b145b080570a020f4c20282e105ae0f4418a84d3018603040538030819717dc0cb40c58b162de2050c58b0815024e26f835a80d314e47ce403f809e0c7415b4035880a269a018c17b048900a62d68b6e804b) (ReplayFast.packedGroup 6 0x36c434483410c9e01641258b610802117c32e8f3b10c63aac40288351f1a2dbc7ee8349100638841c589dd1626146c2e4887f0c8a138409e84c516c6365406d81d90d4620940de83f3136e0f4c15282bd055e0ae415a87ad16d23afc7d780a5155e2724337871507321f0c6fb873b03da1c8a270cb6108022dbc1a48453018620142ed83f307a60ad427044c59626277438d8a990fde206426244e18a2a1b7a1c5cb6116de10041a4845301860164125880308be1c3c41f8b6f06922d84200845f08a6030c387856104320b242b786df056a09ac2bd858b071608141e9846301fe0f8408b84e0907f2d842008b6f0692114c06188050bb60fcc1e982b5043120d65b080590496100422f8b6f0692163422980c30d620b22095cb61012a043c07f40db8256036a402c4d516dd1176371845c90072d8406a8ae28cdf074441f437f8b5626921b9c3310cdd0d962ee85f286431a0c41a42ab900a200c47d42739d563484096845d0d2e3acc44184cd0dd100b65b582750ada0cd41b5806304e60dcc1bf802d01fd05665b4815905550ba60958791064102ce27380b305d209ac1228141159904ee5b4829106c9036e09d832081ab035406d44d1887a232a24ac7f509290dae5b582750ada0daa190c4d10641037e02180de8fef2da4148840d06c912563fb8717116a23ea1b1cb6b04ea15b41b1448f891e125416644b7938a26fc25b4711857a0abc3888a848f97185c277446b8e1e11aa267c9f50eda133c54247338f962dba37bc4e512ca3aac2b5873306b1070e07b80f903851bd637a84b50dee038a49cc5cb0d2d221e4438b7a906b20d40d3493584ea0bca497cb6911760532492c87901f907560ea804f00d5248e5b7858d121523f602c88fc889b2dbc28a844c84db10d41364921849a0a8447547638b561d8a32bc6f30cae1aca48dc5bf007a259475f8b690ad6220c1ac439196d615b41f18390913f1bcc35941c7812e071a292c3f307c61492435ceb50b511c6644f87188453142402b84050451136e26d8b6689a7137c26943298b1a0ca23e0c7c10b962da23b5c7fd062e16822c0c3e710d6365222ec6970b020c5e4c38ec8858f0c5c13882ec82172da400b8015058e117203bcb6102161daa017c50d156201dc01749198312043426448e980b62332265c34916dd113e227845e884327d4217823c87cf132c3d183e711d216fa199c33308410b361668b6487730ee43574915805216ac21444c584a21b3c262491192ca03f401e490595ae1ffc32146898f461e6409643ab87561a22480c3fd055e2b222adc03d0f321392280c50d0a022a321d7c6af0ab60ea635783a9075e075a47ec0570a05136e43384da91e316341488ac283871f9c43381c291c32dbc2c684588eff2d9c5b2874f0d021dfc314488784ca268c4cf825087a316ac018893501820f42410c5bf0079173e2e787168fff37dc01e47fb88d22f2c23247cd92ba02243fd441b83121a1431f8371019e167c7d38f951f1a10bc20d47cb8a2a0d2a096c12d0f460f9c47486a28f7f13340de8d950bb21ffc6c946c391be3482325c64b0d851dee31986350c9e1534470403391be00ca2c0cee50b01165677285948b433b942d047759dc61652333c7bf0ccd1b8e3df8ece8d931dd4333452b9c2e14aa321ce1714890d061a08df080170d0400542a7854e37ba31ac2a71be118ce153800a877f0efc31944e5877e18d2266c3bf1bd9132e4a384e486b7251c321412d825a139217cc5dd05f10c961ad8b6a85b70054192415997722da416d8159058d10b600a86c8883b132c2664067802a019a11ac23516cd09b6158826c882310b43bd43e58fb21f5c3714307883a0f920f3c30703cd0ab64f887ca838b2ac40e2417f882205fa0bbc177110d0a1e15682868ecb0d245b7434b92822dba07ac0f701e904e60b7813884430d2c11045638022158a113c92b044d063e3e6818e8b6309e43d345458b5620821d6cda906822b541d68e210b6217042a2876491cb2da415782da8d87193c36148e18b8216c2361c6c30b61237e09686428ecb37c46f6883c8a9b37dc2e4886e875b002c6f8864e83e3029c2a641ed942e3df20f5c1f103d607b41d6404996c2025402480fe8d931ac4364413982b204e21c9c3930ec923561988a9e894312843bb47cb91b2206a165c13b12350716165850d16ca07145dd87ca82ab2d94125873902a923461578a148ba7281c3bb439196d609d419e839084932a542e9417f8492162c2d3817e9193017c08148c3848e031245bc8550a96040a457c47702d922ae15e85f2913f1a7c46042a384f20a8a44dc2bd07d6070238cceff16d61a7c38c414d829a16d23ffc1d916c91f963f287ff05e9224e39c815913011f3e5b783490b56157217cc2f90f9d222e5b080950092040a31ec2f515a6261c31e454996de15bc2a44563802a158a444c1fb0a2a158e135889689eb27742b143bb96d6021427a43b987760ee40eb44d3857216ac2694221802a004c1104887889617f2441cd371a6a21e437989308a173c9c4d58f28859b142c16646a99d822da42e5866c899b112c266861e8a4309c412742db96d20ff416d445d96d2101435440ad96d21484162840500ae02b422e486b96ca369c2ec887c8d870d442e0450f8ae62dba1adc3a506b6093a050c50f014119ae42f886b16f5))))) (q (q (q (ReplayFast.packedGroup 6 0x15b413a86e91d661dac76480df16c62d8401c82750ada3df40ef8b69155e22ec291820109ce036c19e87c907c63cec7c6800b10c62ca44c0870b0316073c3e08003027a053417a898d0eea12dc11582130cba009435980750119037e78986730cfa037c090811f000617a417a877504563c7c012890f00ea0f0c4aa88310582106a06fc2750402036c5b183230c421894313859b0b3219dc4e983a30476090c10986950c0a076c4938717065e0b4436882df0c16110c1b6814b02ce037c35942c1812a2322115ceff00c608aa0e7c72f04020c8c310859b0b3a0e8c0a7820d0582073c52e806d068a11aa160c71705810c3646a800b08550bfe3e8876f0ef902ee05d8b6a85e72dac1b584890749019e19a80170876019a005c7c900150b1616285ab0b0900be0178b6a85d31a3c3468546805f0f8c017408996d615b4273827507c60dac03182af01120f2c3e6804105e50b9e249848d05990b3e2be8189029a104c40042c3802e00543d6833a858315c412842b385ea1652115c8dd094507b624788ee83cb0ae438841df880a23420e6c34302f90716014879f11b22b020dbc151125102ee1f1827500c60dac01580bb05dd036641b80d8834312a406c41938b12101c11541439652115c45e8a43027321d439c81c480c709d42b6806282171d6c30a81af0d1a27c406a40dd9d66117206cc2b30d69035e44480dc81ab2abc47440b3837a1eac26640778a3a0b3a038c56f05fe0b24102847d0ff501b649582ac805f2dac13a856d06d6018c1dc402d837a2b5a005cb6f00da2dac1a483e30016023c1b1400b80b2092c3d08349005e1d6c5b1817500da01dc5b583e316c200e406d800b13ba1dbc0998845005a16ac200845f10c61af435a813d0256079419186210c4a188c20b869111c619fc54b81930d5e12fc20a81cd0e7201c44ee8aaf073223dc46c805b101e18c4330833880e314341cc8383000206842b982450a2a1b94038841e80ef2dac1f18b610802117c05c8077084a041c40087ad01ae19bc1b4406d805e1d6c5b181750266211401685ab001602cc0058863005a00bc422875b16c605d432e8b1300b2092c3d080290b46169c099864510fe21cc4ee85ab06922d842008aaf015e036c0368aaf16c2100422f80d50172010c1ec82bd0f5a27742148a8f09d206da036c8250d7a26d44db813d02560a9403685230e2a2adc47b82510dda0e641868b7b12e20992059c7a105ce188c471805904962d8c0858b6910fe21cc4ee865d16c2100443180db008a0abc41286bd14da26d44db812b054a1abc20a81cd0a1a1ce429182c1073206841c140af8ede185c1f783c0805f00b42d58b61001600a4431862f12fe1a3c346854701b2002c431802d12fe1a3c346854700b200a41258b61080218bc2d5845f0f42197458980af158200044538139014a00e4122866f0e22070406a8525005e059405941398c8a19744318b630286131206ccb6b0e2217ca059caaf0f3d01b624784bf0b1a0ea41cd400b805a1e846d4824b10c601645b0840108be02cc5b484cb055e29b44a48b6f1fba16ac2d185a71f5e002c27380390e1e0c1c1c8825902de19bc0a0802f108a1d6c06d86ab00da065a005cec116d2172c755800b1a42237c6d886890682193c71084390cda2d8420082af14da04ec7c684cb1efa00a479d886316c6364c3ad84f90d4618bc36a8107100217cc2a683e101fa2dac77e85c1037a11fc4a186e90d2e0bc406c85b2805f19742d58b61080201645b482af14da00a4431862f1582041c40085d713e200bc1278a8d0006045417486b281b313240888188816701641258b610802117c0168b6f06920b0c5b184e700721c3c059836f07c609d42b6814107e21eb436a8391138204ac29e40b39d561e846d4800b1a42237c6d886890682193c0168b6f1c4210e402c824b058636543518b6303b206f441e85c10d922d8401c80db0166092c5b0840108be10c421782c316c6139c01c82450b6e04e40a082cd0a5a0c92059cf8d155e16ac7d78fdd0802117c7be80291e76218c5b58efd08fe077c42281330ede05d4374887310fe3acc22e80d902d60f1c1e78197104a04f409589b5136e02cc07180410f2a19d433e8683034e3e9c7ca883107863ccc78f8f130c2e22fc59483ef0f960a8402d8a39103609e428940d986922d842008f7d1e76218c02c8107100203640cb8825027a1bcc08a83f30afa24c445081ed0b65077e5578e210b563ebc1a48b6108023aac7be802910c60164317897f020e2004374868f0d1a3acc277845d0e222a1436a85d711ce23fc06a86571dae3afc47a8ec903bd03660838b610802117c06a80d9131e0702192c47708d10b0e55785ab00521d6c07d8ac113e22364466423396c214bc08982c283db3afc44a4159887608ca085cb610802117c0ac810b014900b60f68b6b118e2da41f183310f42092c02c8b6108020dcc22f82bd05720ad43d68aaf005a27741cc8a9916c6029433781930a1e1fc4192402d83da2dac02c87a106622d841f18373056a0aec125840108be1eb40168b63014a19bc27381410d560e941b58b6e80e72d8c5b5814106d61aac1d2406d8256093a016cb6b04ea2d84200845f07c60cc454f84f916de13ac2b6870f00e601bc0368465121600b40e6438b8b1a10bc2ae41ed8f4236a40058d2111be) (q (ReplayFast.packedGroup 6 0x21e4157850904520e52085c04516c1039e4ee85ba81a321843e480fb021501de3b38ab90f3d01c640e8043818225ba015c04316d21f24015886101f62dbc1a4810b0b5a2d84200837308660ad415d80c105521c3c36040439dfa2dac5b487c90056218479d86c30c66388407d875b16de0d2455785c91d7e3f747d78f130216197459d8b370b5a09fc5b08d2109aa342c200837d1d56114c6d480c1018636c438786890c6a010c7be856f01ae1fac03882190592364c1028f8d056a09ac2bd86a301660f4c06c846306f20fcc2fc82dd1e4e221476a8076808719743ad88610f9213d432284c5057a17e406c402b80562d8c5b0803900860f8c5b7827501a22dbc1a4802b00860f8c1b1836b04ea2d8c5b0803916d22abc3e4834d068a084410385ef09d605d40e240d1868a225a015cb6316c200e40218b6916de09d401281d116c6052c3e28b6f047e2d840bf827509ce197401c840110c60f8c1a487c9069a042415e88d911560dcc01584dd07ee08d456080c102ea1c3c0cc89d101a202f40b180e7098e093a0e8c8971112071e06081c6808736545b181d916de0d247d78b61080200e402182bd1e760b7c685826d16de0d245b08043057a2da416f8d0b1dfa36543f98e211a4204b43bd86350a9a170475586c908fe3cec46c8b6300722dac32e886303b23afc7ee8faf1e260d34322823500b61f9c6d482550d4606f437481dd1d663c7c764867903a23c1c3528f1b07860f1417f85ad07a60fcc4de85171e5e11e41e486b10fc10bfe7d78fdd1bee36545b181d916d63bf47108d2116d2010c79d8eab16de0d245b082bd05be342c32288d9046a36a41a6865510e621fc7898ebf025a1a8c0de86e91d663b240e88f071e361fcc31a854d0b82077478f86a507861dec364847f0cf20f1443187e70c6e29a41ae82ff00720a0217fcb69155e3afc7c687150756163c23c81ad1e5e23042a882fe84db09b42d6845301821c3c06b42ff84ae15aa16fc3eb1139010e6ca8b6316c200e420081d916de0d247d78f3b00861f14685826d0b5a114c060870f01ad0a1669b8d350cc61be43ca426d9efa38843f98d21025a18d42a685c10ef62d8477e8b6b0f9237dc75f8fdd1e2629846d486a3037a1ba433381dd08fe3c7c33c867d05023e340f58213035a34dc69a88790cc61be40c4826c83d73c4c78f86790cfa3bf45128b6a80872d8c5b0803916d62da4021810883a337dc75f8b6904260bd444181ac82132abc4ee8399152e2a4c5898645069a197443187c9140228243f7828110321c54291825111761f9c32a89bd136a21da021cefd1b2a1fcc7108d21025a1dec31a854d0b822da475586c908fe2dac3228f3b155e2d8c2738b61080207645b783490f923afc7ee8faf1e2605ac021827f0212114c530879f0b4e168c6d481750d4606540de81d103d61abc1d486e90f8619cc0ee8eb31e3e3b2479982f507863c1c1e28f1b1e5e11e41d58f8d0b1a0a141cd42d18cb61442115cd2104550b3e28a855685830b0c226428196de0d2421885150a9109fe1f583490b5a0f5c5b0426d8f2a0c82121c3cb03aa093a11dc2811081056605c81c080e72dac0ac805716c60abc27383e302fa19bc039422b9106223a109ceb51d921f92054c85d015102ae05586ae841b2d8c27387fb0d5614ba100ce0d104e382a010c0230042160a094c11f02421f0200dc12702521f0200cc0190036160a0eeceab01b903be07783e6811b0234041827e83b70f0c7ee871e80132cec00441cf89f610fc0c1418b955e27220c1c17309a505a601c83fe82cf0ae41b9413d82d20942086c293101d036e31e8f06811b2ca4375400396de002c43180030fa61a3419b4003811a2dac32e8efd1e763aac0058863027a00a42d58be70b46169c7d78e2105fe1f2431c84870d8619543be8fdd1b5209ec3478b611a4236c44f8875b0d122d8c6ca83ad01b618d40ec81750d4606f441e85c10d9211fc20081cf155e016c45d8523151e000c5b084010f9202345b5865d0016218c15788110bae0b2c19186210c4a166c2ce867702ce060c0c58a0880073afc0018201155e27c43e48b6b0cba0fbc0b3892f131a25d425b8213041a1822001c6e91d6603747648f131e3e016445d8b611f1a28247be81db0242000c3898f9d094e062416784ad012a091c0868b7883b708043e483230c4218942cd859d0cee0e8c0c182130315073e5b084011a4236545b181d913e2197479d8eab1f1a01645b48ec1055e172c45088111286175c5368df70dd2342c34b82cb0d660bc47838f210cf6243c1e183c5075611e438c89fd035a34d443c86630de61abc12784b504ba1ebc2d982510cca3df44588a4b0a4504360868102831708045b583a3041a0c1439d81dd1146157a0c1c1250c1611420b3cb2907de1c2c0c5875e827b002c26a842a826722fc5578a4303060c0a018c031086a1e9a06fc1f104d90236046868d0fa6002c4318336811b2dbc3e4800b10c60c3401485ab0efa121c17f8133054209ec5b084ef03be2da4557805b11760e642918a09061a00a45b0886300163cec1f187c9067a18e42d58faf1c421df4099875b0542121c13d8fdd09de077c5b182ff16d2016c557839909ce0eb475586c315aa18d46d48d211b2a1a8c0ec81bd107a17043648ebf1286100436a83a71176148c0ba8f8d1efa) (ReplayFast.packedGroup 6 0x1ae2034c0690166038c1ba89b5123e26fc303436d80e6201a091c48302460db20d2cb6f034a19c21cdc0270f62009c29585ff0b8a00f21cac0a31e0d0e4654c875315190e2e75583588683163c27242fd96de2dac13a82fd07c60cf415d833f06810e0e3f6840b076e2a1c34d433f96d60cfc1dd43738dfa13ca1b7c66304610db66f18965100e0e4a1b5cdf71bfe24cc425890486d30d6c2c0430d9f5e0c321a2c157093e125a19ac6510d3e0f0c19a432f865e0f9a1a1cfaf0b3d0b7675580dd05b90d062b68ade867716441394321807a24942ad427384e60c82193c32700d50ce62b68954866b24b413042f79efa0bda181c93111ea0c0a17fcf0704fe194417f42619efa0982199c87f0bf50cc627383328647092c2f042dd85e20c8a130c2dd0ed2167c067826106e10cbe3cc887c864b033c47a884286473c1c18b4321819e0e0218bc2d11e3619f416d8316806704b43cc803286071a0c34b8302862f1a0c1e18a5685ef3e0417b41db8ce61cf433e81da861b09fc7d383810b3e033a181c27f0e7a0bfe1b88721019d0bde7be82dd0ed2167c067838104c3098416fc68705be11047c642f39f020b72176ceab0d910b7e418868485bb20c47cb42db9e423cd2168cf1f0cf10b06319865e853b18cc327427f9fba18fa139cfdd0c81033e7ee80ce8287279c0a140d781ae2dba136c4ef124100360068792802f005c16d40a98f9202a2121c6e116cd08ee22a8b6e80c7018c5b541938b4e064a004c87f001108d61c58b6e84530abc114422b869e10b2103c449083902ae34780aa83d708ec5b441af835e0efa0bbc1f902ed03d646d80f483c7191c46741af87ce13320d2c2bb05810236594808c806700cc3d1419d95621d9c546416b93ba2a4c553839882c711fc33a413b89ce24d2095cd95025a348208acd210d4503be75f8b691d56246c3ab86f681b30abc563404996c6139c163804881a30f8c3ef40b585ae0c52059c7050de21bd2055c7591071028e17a822b0fc901264a8824e808737dc519402b96de00ac5b0854516c200ac36e87c910c600ac5b785ab09aa100430e8b6b06920ae410284530186030429483d307c20fcc32e89bd01b2258c0218049000629bc3de8a7f01462dbc01584d70b560d24200845301860304294874916d20ae4055826b0af6122c4bd82ed052612c452f869307bd02ae5b7802b0b560d24200845301861cca051c65d10c61914262404386922d8c0b984df030610ac27880c70496010c0ca404980562dbc2d5804909aa13e2024c40100562dbc2d5834910c62d8c0b9845309aa187415c84df007202d40608b6b040a0f4c294865d07e60f840c186b509e2031c4b181950087074c0d280c5009202aa015c0a3008600ac5b783490eb61f2431c887b0b5a0ed45b040a381462dbc1a4802b02d62042051c7c900861d6c430802b040e2dac32e80a301661c6c54c86450e521312059ce210d8636a46d88d0b01de18d42a685c116de010c1038b6b1d563bf401580a31b2634842df80b30dd203743bd86c908fe2d841a483fd1e7603442d68453018603043878287043103467be8b6100863f747d780d1027607aa051cb6f07fa0d2415782050cba2d8402b87c90eb6218401c81150b5a114c1da81a1100a0f6c060824b0f221e2c4b183e107da058c2ed812b16de139c3878307058e15840b781410cde078c42c819d0146090a08acb6100720abc32e805707fa03ec3e4875b10c213e442780d1035e113c13d824b047600044f880a5048a146414a85d70d5e1054337824f0a0204543c886b2840f010c3e4875b10c200ac480862f118d074678981d0840b0fa42d183da83d73e3417881ea83a31a940d38f1e838b3c4c33c86731e3e0e9c77e80dc834f1dd418b859482c7169c050404396de010c2d6802b02c6231c5b5416396de010c1a48c230b5a00ac5b0840d0f922d8c1da845300720abc125883b109203041ed865d01420f841f480d912c62d8c5b784e7060e1c3c0b781410ac20bda085c5510a160b42039cd370df234d2021cb6f0056010c5b58067066a2d843e48b6310c6298448080c1016a0294039404380562d845b780451a16010c3fb8f8d1d8236543f98d21025a18d42a68e210b822d8c0ec87c914c236a435181bd0dd21cac3bd86a90b961ff411d8f3b10c6015c6fb8fdd1f5e3c4c17887751e3e19e435283c3078a0eac23c829d13fa06b469b8d3510f2198c37c824f0f2a3cbc78d8f071dfa019c48085dd016a04260b7866e80872d8c3e48a6100862dac5b7834910c600ac5b0840d00ae0abc01c83e30daa10ac31b824b02ea117c183866f05e501c65b785a30ace0e2a021c7c914c238840158b61081a015c5b18b6f0072010c5b7802b02162d845b18039069a2c4c4ee87c90cba218c5578b6f0212236447c805b0caa1f9c12a8637060e05d42dc80810a4628343f74043808605d40b7844f060d010e79d8b6309ce3df45b7802b0216342c5b08039055e36543f98d21025a18d42a685c10ef607646d486a3037a1ba433388651bee3f747d78f131d563acc37187fd008634dc69a88790cc61be40c487950ce619f40b18f8d0d06069c7d38f9510620f0c7998f1f04e63bf41f189010ada01c2021ceab1e76139c7be82af1a422d847ee8b6f035a16a417a859505023e340f583e31202010c1cf41638cc6))) (q (q (ReplayFast.packedGroup 6 0x10142b7805701820f1c2ee88970e1e02943a382710aae054c069861b049e015412381bb0a7100766fb8b69055e172c5b781f50b563ebc710804916ce2d842028d211f1a3b047be835b1bc60a9c5b18d9310ce1d6c0df812d0c6e3cec6d48deb06a2192c13d8dff0b8219b450a8b6b1dfa171c23f8eab1286006c34b801d0f8e19d4535857d0cfa24cc34182f105fd006e7be835b1bc6069c21c82a71a4204b41a885c10d5211fc5b48deb1bee3b044a189390cea19f45b085bf0246006c4828a751e120cd2042c08506c22b6a0facb6916c22dbc0fa82af134907d65b78b6103ea2d8c06080c311121b7a0facb6916de2d840fa82af134907d65b08b6700921d6c433827b0182030c11686de83a3138c0dd805480932da45b785ad16c20abc4d28b6f16d22d8406080c3009207e4183404996de2da45b085ad055e08d201dcb6309ce052c2b78b6904ea0bac1cf84610262150404f85cd043e14ec0428175112e00ec0244149825a37ac6858dff1266190c10083408263093c3cb80b196d20f2c12780b10625041620280d8808f1b14023810480ab152c42a80fe808f0154023821a81931484035c1490b9a1fea033cb6500d62dbc2d6806714c610bc2b7858d0aad019e0358b6f0b5a019c064811796ce0eac5b240c980d616ac5b7406796c203342e58eab06b6378c0d382a706d20d442d78e210b821b2476089430ffa2d9c0358b6f0b5a37ac6d38b650e6e21ec0648067022e04c403585ab16dd04c67d78a610fb204c45b38b650ece2ac4314877f0f0a1a3c2778a8c826336542df836b17ce04c4157856309ce15bc13a83e309a205f2098cefd1e76071208bcb6716ca21ec06685cb1d560d6c6f181a7054e0da41a885af1c4217043648ec112861ff40358b6f0b5a37ac6d38b631b2617643a788670b7e241479d835f0b5609ec7d781df1dfa0712033cb6116ce01ac5b785ad0ade03345b28b6b04ea019c08b814b09ce0e7c268896713ea1adc15e8364822f3df406685cb1d56342c1ad8de3034e0a9c1b483510b5e38842e086c91d82250c3fe8eff0d2e03245b583a70cea3c4c39e838716c23e340358b6f0b5a37ac6d38b6516c6364c2ec85bf120a3cec30e82f10b4e168c7d78116819301ac5b78b670b5a2ca45b281bf16c607445b5861709ce052c43d87370ade29845318ab10ece22e43eb86290faa04c429d80610a3e16ac064880d04e223b423441d182962d9c2b78b65073e259c4fa86b714c22ac43ea41bf96ce21ec2d6874f10ce213c1af87d7037d07167558f7d038a19f47898ec11d56250c7c68f7d1d660bc416e81d11e0e3e747cf83c31e36297c25882fb04c1045e6908b611efa3c1c32883c312d209843438f8104fe1fb41b8869f019e27f42cf807d1f4e34dc69a8663022d069e153829c832f34dc69a858f0df60dca09dc31d0275044e5b28de306b60a9c1b483511bee37ac6ff8b631b4e36542df839b1d82250c1e08eb305e2069a00dcd2100362d8200ccf7d03ba3acc39e8ec9078609844b48f810d0e1fb413f8f1b06e23c1c06782f50b3e00640fa409187c60cfa035c06b16ca065a035c06b16ce2d945b7843515621d9c2b7834b0f9e1f7446b8b2b109e29dc3dd40218f1e11a4089852e8037048c6f18d0b0ad6008400d825d10e21692035cb67019a01ac5b783fd114901ae5b08b65019a01ac5b58617032e2d9443d8767055e08d45b28ab116de1f740fd81f9012213bc1298306846b2dbc2fa83490186030432940219bc615ac01080190b0608c411a42e582262de209dc041027508d643c8358832f2dbc2b7842f1246298c3f5410b96ca145c08582e4817f15fc05f406b819a378c1b48deb1b4e2d945b78df71bfe2ac439b8235076a17643a98b671c4221ec4338933120a109c3a186291c1638343d8887114d616fc02c87b70f6a20b46c9878316ce231c26a83cb00822dac1af819700d62cdc27e43b59c420f0211ace21019a0d6c6f182a706d2192c1da83510b821aa4760872b077e2dbc2b78349046a3e347d782f11e763c4c46382f687770e9c1dd8b6a864b378c1db83b10776244217bcf7d16d63bf40ee8f0705a23c6c33e82db07860bdc4b487ed0d0e3c9c79483b704fe26cc19283808783378c1b48deb1b4e2d945b18d950b7e0daa1dfc5cb0ff9048e6f18d0b0b7e00f409143b596ce0ed21ddc20110e2208a066c0cd16cd061e4fc825083030bd405185ff0f8104f603b88db098103365b28767019a2dbc2d580cd0dba2dbc1a48b6916c206045b780cd027a112422580ec827b2d9443d86e70c222aec3a0873707660eec45a88bb145e22040c3813c87772d9443d86e70c222aec1dd83b2819b06045b48b6515721d9c06680290f3e236446d84c0819b2dbc1a480cd0fc2111c22280ed16c103360c08b6916de0d244e18b6108a6030c060870f019a2d9443d8b6f15721d9c1a489dd07660eee16488bb165622043dd43b99d7e2da42e0894303ba1a5c49982010f8506065b2876716d20ed45b7843516ca21ec2b786dd0f9e16ac59584d50aa62ae43dd8a7703010ed65b28ab910f62dbc1a483b509aa0ee4000856307ca136c5b143b996de2d84154843d0d810ed65b28029075703341bb40fd9e263c1c78d87ed08160edc1d8869b01fa0e2a08bc117123101a603480b2874b084c78340b3896a02cc0718659136a) (ReplayFast.packedGroup 6 0x2c44bf862f04a60144191868d020e08cc3fd815109de2dbc2b7842f12461d6c47580d480332dbc08c8e2100ce37dc04485c106b6378c0d3839d16c201a46c980050cce2d9c3ad803108020d240fd81f90f5a3c4c43387dd00363df47c68aaf008e16b42d5853712fe1df43178faf11161a3c34686d510e621fc2f98f3b1d5613bc1f98b6b1dfa3acc06e8131151a092406a847f0dc60b442b488eb0cfa1e2400c83031d7e196444f8294808f2dbc033801b155e3e3408c8e211bee02242e08d0b06b6378c0d3839d16c201a46c980050cce2d9c3ad803108020d240fd81f90f5a348478988670fba15bc7be8a9f04860cdc02a8f3b0ce211c4102861f07a636a44398b37008e3bf4061843b0af6099c1f085bf1d7e11fc0ee899d05260de41908b2b0b163c9c39e83c312d2020453b8faf05ee076c10984a70f7102067be8f131dfa0774168867d1f1a1a1c75f8b6b044a364c5b78d0b148628e4040872f1c1a065c4b2821301fa0bdc7c08faf1f221da4533829f067605447d18729016500c65b7811916ce006c3ad88670fba00c42d685ab0a8225fc347868d01be13bc5b7856f103e2ca406940df89de08f406a403196de00c421787e080d300e4444403196c22dbc08c8b6700ce006c3ad81fb03f21eb443388bf16522abc0188b6f06922dbc08c8b6103f607e43d680690876187a034cb6116de04640fd81f90f5a2d9c3388b6b0c2e0b2403484ef04a609141c6857a80d32a7c7be8b6f02322d9c033801b1e762d840fd81f90f5a19c477e8e211bee02242e08d0b06b6378c0d3839d1a422ca40998b3b166e2abc45f8a43032e283c6d485c30ab60cbc6f58dff0c86199c23f8b6b0b8e3aac06e86750cfa3acc7c688670fba15bc19b8873010201a4706868312ca16a43f28f070ca20f0c4b48fa7067609cc7d1859f1f223ebc7c080df0fda1a7c077861f06f6364a018c22d0d1e1a3433884ef10b62dac11e800100da035413c803082332dbc2b78119085e16342ab40d381aa1f5c0694149823605a2098c75b026104de126805b040504c654d8b370ae9046608c8b6f00ce2d9c3ad886700363e342b78f7d06b6378c0d382a7026216b42d58be71f5e388402a8eab08723cec13d868f0d1a2d841bb84ef1b520794124857501aa0cbc54d823d0fae23ac6f583511e26213c19181510f1a1de43c485c10daa10042f9887310fe364c6de86c907e622dc77e85690b7e241423f8eb30ce61b8c33e801906063afc32c889f121104c65b78b61069204b65b7856f0aaa10f421d82a882332d9c00d8b6b08de2abc5b781190b5a015413d868f0d1a2d8427788ab119904665b5809105fa13ac0618b6082232364440410184d610dc3d340d9895e119a069caaf01aa1cd4250813681232dac13a809081632d84200888b00ba0a342ee409f8a0e05fa044cd2116c2342c1ad8de3054e0d4443780b10066080452c401b8036019c3fb8b60804f0abc01c828280373e347608b6900ce3df4685835b1bc6069c5b08d2116de15bc00d8f13081a009c0a5809f1bee132c1628faf1c42172c11f803903d6011c0448889116e021477e8eab087219b423f8f3b08a6169c05885c11286071434b82d10cfa034c341827f06e2033c2cf8fa712d20f0c39e83bb126637fc6f582850065034e01d8189063a01040ea40b186b6378c153835110de0dbc01940859112139c13a808504422b6a04fcb67004e052c5b08b69081a2dbc2b7806700ae09ec26580c101861c3c11f84e70ac60abc0238889060e1fec06b80a500aa18043a385a70d5606640a980b10f52074202ac8670eb618da024c4e702960104355819102ea14ea013cb690b960d6c6f182a71a42364c096835116c62d8400d840d16de3b040d38df7004e0e7435484cb16ce219c3ad80471e76388431b800504f61cac06c87630ffa2dac77e8faf0389011e15784cb081a2dbc2d68453046a030406181f9060d009e6f18d21025a37ac6fb8dff1a160d6c153835116c2009c295836d09c900ee7ce8f9f094e0624256811105c900166f18d21025a37ac6ff8b611a1605244998643000a08c433184e4803b2dbc06080c30a2a194a00dcb69055e2dbc0fa85ab1f5e38845f3804916ce2d84202856f00ce00740a581d90072222402a80890b8e00ec3478f3b142a3bf47558047116e006c0338b6916c210145b781f5055e007401c888909ce052c2d385a30ade027c0338b6100922dbc0fa8e210b563ebc00e8b6917ce00e404485c7055e10145b3803b09ba3cec02a8a151dfa015c30b868f1d56034c0ec804709de303c2eb8889165209e416b84e306261434280829314721e4442d838f04421cbc4958103011e183c13b86b281a72da45b7803911120abc202856f112e1c3c16b8557071a0c4a04fca3108ce04c404f84a509560e14448401b9b2a006c6d488b90981011e3b3875b1b52365400d403b96d22d842028b6f055e019c02a80390bae2224273814b0b4e168c2b78057008e019c5b78b6916c216ac5f3803901123aac2e381d91f5e38843b3875b1b52365401d8efd1e76006a023c6370a76219c023874512a60644047812f12c6010435d84e3026213dc04d822f023206c4080403b807222245b482af17ce101413a803b046e225a044cb6b011209d41f1833f0e1d01565b78b61007222242b184e702962da415785a70b46)) (q (ReplayFast.packedGroup 6 0x4c41f7805b093615e410d413996d22dac11e852302660fbc24d83fb161a082a04fcb6116d6185c32e834d0482027c1f7824d057a016c09c800116d226d44db840500ae175c13d80c10bba10ac052824b10f621cc43f874b028504b65b2876710f6218c3e4877d025909865b589951011090e1a4820e82730d3409c824c84830d34113824c81fb03f4165862c84732dbc5b3802b16ca08e4014863884732d9c015812d16c908d653d873d043908ce1e281da84631cdc5588b29141e1f6c3bb422f96562aaa116cd371a6a1bcc0398aaf13ba1c5440789cd0d960a4c5958786833b3afc0ce8eab0eb9065e75f8a83032d08ae0588a7b0439089655889dd072108761e18f1b078a0872111c3c30eba0f1453d8f1b043b1fb40edc1db0439088643580da843b3df40df421b83fe019a0d8c43b069e0a1a0cdc19b121a06c2109cb6b07f60fe429f41c5842604940e241bf85e60b7c0dd81bf06e1085675f83a484273bf45b587ed102e071675f838316d106fe06781bf038a11047c6874c841f0abc13e41979d56065a0c9ceab0325079e1e281e6841b0e9c0cd420182961aac4d740979102025a0fcc0cf0eba07d60df8a7b0c9107ce092812707fa04641f683da83cf1a1c18641d596ca36a40ea41db95461a1c0dd8371019e146c0df41d583b201f20e8c75d06e229ec0678651106606fa044c1e707263ad4169401581122dba008c011002a28720e4c35b065e0da20e2cfa9068506fe7d38342837b3ad437141bb9f5e09fa0d8c5a105a106be23f82d0834f1ff4339419d8b4219ca0cdc5a10ce906660de883c832f18f42ca41938c7a3c220c8c2f51e11048e0918b6080e31f24038413789de04da024c04916c50626440826c80ab01545b340a981522d9a0c3c01105850616283819280132ab4004410982122d920c0c011045505a60198da90b861efc0b48b6482eb170432582ec82d32b5c3cc81ae82bf1014452415b8072071c12241538f5a19c2057c771015d052609784c3028a088a09ecb6700aa0ba42dd4107848e0b3200bc039002e15040e386b0802f238400b8514813f2d8c3ad8b6b0c8a14cc04f85f91256041a09ccb6b16260902096cb6710f613542154119830e2daa069c42f0072052406b4097812e093204fc7c916d619744338b130e361fbc3228a990c2e1d6c4698899061e151c126871707f212e4454855f0fea1a742154069880a0abc013806907a5003604f8b63007208fc08d858d0bba091428a821d001a0fd41d780d3083e121424081c881a70854107819a80ef1d9c03b88d901a502d62d6801916ca29843ec85ab01690446157808881a704f45b340b596ca034c03b40698a12015c1ea82890169012e5b18b650072046c0348563085e15bc0a585570bba09143fd821d08e611ec297820d00961db419182cc820f2dac1fc8b13115a149c30940fd82b6057a064cb3b019103be518824e81131f84223808881bf0b5c43440d98bee1c0a069c87b05320332019c03306d103264e2833281671cbc5948a4d155e27743bb40a396ca36a405140b19e260e9c39e40a383b2208204bc731097102462d68a6281131f84222861e810b04e429140818fd2202a033cb6b06ea019a038cb290e6e21ec350406b8dde179a033c5e70c1101861a687e680a327740ce4047874e1942017cb6b133200ba020ca4d12f900c66f18b790b2607cc519402f8cb2157a010c27101b1006e5b1823f0ac6139c0488047005e0294539401996de00645b1806716c201a46908b611a160d6c6f182a7003236541f3835116de2d8c2b1806703b2006c7be8b6700423c4c11f80390692100471080470502021432585c11f1a3bf455780410b5a16ac2d38faf006227d421e85350e1e177417c825507ea025c1498103072e37dc291803b07520014333847f00c205d426788db11b2016c79d8eab06ee22044758eb301ba36a40c2831702463c1c2d4818080632dbc02085ab0b5a019c00d8b6100322d8c557840116ce158c273856f0aae00c479d8b6116de00645b180670072011c01080851dfa342c1ad8de3054e36541f383511c42170432583491bee0014333847f0f6609c4300856f02961fec02085ab1f5e169c2d682811f1a08fc7898b671a42139c0ec801b1efa1d9c0ba8da90d9a048c1188eb508ba0b4433e8051003e12940c487a5062e0b4c1ca403180621b34024804b014a1a3c3468c0f08be13bc1918111150900c62b7814b0ff62abc018853b04f61a3c34688b709de1bfc542870700b501865b184e702961b340ca86ff08ce0b5417183d880a308c46908b6309ce36547be8de3036a093c39e887907860b4c13080a314a101065b78b61069204b2018c14b0ade018406487b28043019c5b7801916c22d8c2b184e7029615bc11f803900622f9c2d38051085e046c24e87fb048a177410e83310d5e0104025819104721264010832680a3019c5b7801916c2006c01885ab17ce16b455788bf16c62d9c01c80470ac6139c0a5861700a227d421e870f0842148c2ee821d00b62a1426782a10d9a0a8c03640518c2e2ca455788bf16c6052c2b787b304f209c403681e905421a3c024853b00d62132023c4e716d6024413a8ada80632d845b78349025900660188b6f02322d9c43381f90fba15bc00d806716c20d24200875b003210bc3f0858d05021b744918071013e) (ReplayFast.packedGroup 6 0x10141578b6b00421a3c431877106fa18dc59b80f701f2195443f887304961f245608b290cba2774589803b0c8a277443f824b0ee21f2407b80f91582197455788bf01ea01a424a871503160aac15285d4807707b401b80850526085c1b38311126e1fd43f7871b004a0b5c1214037854a2b2c22b403396ce08e409680210d1e218c3b88637166e03dc07c8655001621fc4398b6b0f922b041298b610c2e2da455788bf11b603d424d80ab0b6a173c4df803304722ca45b38645162605ac22b8886806700cc4fa834901ad00ce11c8b670c2e1f2432e88630ee608241d185e7154a1fbc069868b029e2602010cb67047204b45b08b6b0c2e1f2432e886309de008413d803316c61d6c07d888d07de00dc157840500ae175c01d80290efa02a40bd824910fe0e3c4158a8d150a2a6c0c6806480771354010403784722d9c5b5861700662d8c07d802109de2da406a802909a900ce5b3802104f608e4096809f1efa2dac30b84ef1a422d8459487c90b92171c32e8efd1c423cec4318d0b06b6139c01c81d900d60abc20280570bae00cc3b3876f0eb6308c42282a11b520eb41f78d950256000445e8261022a3aac31a81991bee023438585c1146e163c0d982510d9224cc0d682cb01ba21ac06d81630ca219f41e181bf0fda1a7c4fe8349155e016c036891704f217ac025814b112e039423382370c9900ce5b3802104f62dac03582af16c210142eb8239025a015c04f84e70c2e13bc59487c90cba218c019825901f623ac2f2815100521df431c83230106200401b8057080a0abc11e84210a1208a424782e7068a05c201bc1ed006e30e440588190fd2157c13c8467004a231410b8084806f2d8402b81ed100205445b585d7006e02043c0403789ce119c01b84e3059a01ec1e5403396ce008413d8b6b00d60abc5b084050bae08e409680570b96076404f8f7d1a42185c3e485c90b8e197477e8e211e76218c685835b07de093475582611bee0234160858f087200cc31a854d0b821b2401d823916ce2dac30b824d16c201ac20282af004209ec096809f09de2abc02d806d150a09e4014806680773b044a1869702c619f404c80290b4e168c31c8323052a36a40f688010076170c7c68683146e06ec49981d081331354010406b96ce08e4096809f16d6185c2778b290f9219744318b69155e22fc06480990ede1d6c61182a107de016c09b806d151e09e403589b5136e257c3018003026617441d1873f154a1fbc345830480d7180c5b3823916d2032445f8aaf16522dac32e8863000604cc2da83df0ba226fc0ae81b307f601ac309409996ce08e45b48aaf025a2d8401c8021013e2dac30b84ef0f92218c04c887b109204e4542805b01f6012c11e409996ce00843e488630efa1352033c4e7065a179421e814109a2224c29886d880432d9c11c812d16d6185c2778b610856092c439887f001604c4202805700ce2d840988405055e172c685835b16ce10ac43d8da9039218d443f8873049608e4096809f1efa2dac30b84ef1a422ca42e485c71dfa388479d84e703b203fc3b788470eb60a843b683ef1b2a0eb400088bd1d5604540cc8df70b8228dc364893301ba058c33e8099136a26dc2eb80e30bba05042dc8f8d010a1a0c01084f303761b2c1b881ad019e21ac0fa40ff96ce04c43e4886312fe03fc1f6824281ff2d9c4318637166e1f244bf8239025a2d8401c809f09ce04c402b8405055e10ac43f887310f6092c5b586170cba20944de80ff16ce218c3e4897f16c208e4096813100ae10ac43d824b16d6185c2778b29155e22fc034823d130207a43b9815500da1e4441740ff83da03fc5538375021e09642b18026821f2dac1f7824d0ade183c000827909a20a0a07fc03909ce0abc2778b2916d6197407f811d04b2216c01383ff028503fe5948b6b07de093400088bd050628e421e81410e5e084a033cb6300aa03ec4468029166e0fbc03383ed0485019e11c88bd01f62d9c3ad8b6116d6185c32e88630bb626f408787f703c22a9c1b380670dfa0e3c07f41e184722dac32e8261117a2ca45b38a390e5e0fec1288701161a1bc40c687270731043e557805b0af2019c0ff81e1122d02662738b290f922dac32e88630bb620944de826112c60b1c0ca86af04b6043c128809910ad050e149801080d300e402b8509059a224c1ff806882632d9c215887f10e608e4096809f16d6185c2778b290f9219744318b69026226d44db814316d604c44db89b504722da445f8b67025a10ac005887f10e6027c30b84ef1652139c10d876f108e0a8402d85d100da179c39f837516f609e40a5820a84372d9c11c812d16c200e45b5813107da10ac005861709de1f24431897f02720f4c15a840f003a10220a1cb630eb603ec446805b0ee601b42bc84e90e4e09e44af89590e7e1fbc13281510285082e132814394b6119a09ccb6904720d541a983ff0e1e0294449874682632da45578b67047204b4215800b10fe21cc5b5861709de19742ed813116d619745b38863137a176c11c8b69117e2abc096842b001621fc439809f0c2e13bc59481390ede211c15083ef00b6126c2e8806d03fe179c13c83fb0c0604ca09ccb6b0cba2d9c43189bd0bb608e45b488bf155e04b4215800b10fe21cc04f861709de2d8459487c90c6e25fc59b80d3027104c65b1875b01f6)))) (q (q (ReplayFast.packedGroup 6 0x2cac29a80411bee1f0c05182b301620f0c1e28049032215ac4b2838904de034405e85f0810301d45b48b6f0692006c00c8b61019a2d8c0088017045a3e345b383e30daa342c1ad8de3054e36541f383511c42170475f8eab128605d40ec802900ee36a42df802d00fe012c3ae8aaf08023cec4ee805d056602c41e183c5009206442b581d51a4101d675f8b6f16c22d9c00d801916d23aac6f18b63019a0764008802900ee36546d485bf07ce00b403f875d0b4e00e4557835b054e38841a8817506921004789823f1e7627745b58efd077206bc04083990aea23643b682a104aa02145b08b67002200a400d801913ba2da404085750ede2abc1cc88d90fce236c440807516c62dac0d48f131bc60d6c1538e211b2a0f9c1a881751dfa03340ec80771b5216fc0168eab077206bc75f807f0eba00e479d8b19164a095c53d8f1b05b60f0c1e280491f1a0a02042c0830b1a046c00687e3010a060404a81c105c60b841d7819480933c4c78d82db078601240ed408582361f8c04a80f301e20ebc25f40819e26006c6f1835b054e38846ca83e706a205d477e8b63019a07645b3801916d2004401480771b5216fc0168eab077206bc5b58ebf00fe1d7479d89dd010a006c00c8a93152e3c4c6f18d0b06b60a9c7108d9507ce0d440ba8efd16c603340ec8b6716d2004401480771b5216fc0168eab077206bc03f8f3b16322c943b080811f1a01840ea8d20810b0204041cf131f1a010441187c304690176094858304b6043402e408196c22d8c0668039050101fe710807b8ffe190a008c01b16de2d8400c8b6916c6033401c8aaf069210044ee89a50026007438784e704d600444e88a4f091501d65b3887310be0cda037cb6f0692006c00c89dd00de2dbc59582c90e1d01be00e8a09051e0042035c7350ba5008640f802080c7169c00d823f07c615cc048806280d32da41fe838d0625019e0d180b70b79019635f881480c7130c177404f87fa006c00c89dd1e4e3ca41db882313d626cc1e581a30b7a048402782930cca203a024c7ed009227aa01bcefd042a3c6c16d803707862a8c0f340619dfa085478d82db006e00ea025cf13074e06742e581a680770f0c11940379dfa0712019c01b00320f9c0e48d95044a36a2012cf130fda102c192829680431d5405d401b96de08e45b38021067a2d8400d868f0d1a09ec27781df16d22abc01b823900422d845b3801b04f6077c5b4868f0d1a13bc19e8025005219c422984e708261c740198b6700361a3c34684ef00422d8413d81df16d22abc19e83e303c608e40148453082622fc0a686710e3a02cc01d8b29102a292c038403b96ca0694001403384ea08c405f800316c900960108b6116ce006c13d81df16d20cf41f1811704ea009401980bf000500ce0108b6116ce006c13d81df16d2045c346868f09de08e45948aaf117e139c1f1833d04ea0094019811d007215b42688001048a126c01d8161017e148c1cf854100fe1bfc0a58460806f2d8c3ad80fb00b603543b984f5005213a4338845304ea104c118871d16ca000c489847d047500ce42d81b7031100962738aaf16ce1a3c34684ef04720d3403080e700b6100c3cf839900c61db450482010315006e5b0823900420cf45b3842b10f62d9400580330856009400d403396c601540148671030e057c2078413003a114a012cb6710f62d940058b61004208e40148b3702be00ec273802504ea15b4268402580422d840af8b6904722d9c43d8b65001619c420789bf10fe21cc22b81a50315006e5b3842b10f62d945b0803910fe21cc1258021067a0f8c11c88630c6e1db413a856d09ce006c15781df080a015c060870f009602ec30b803705421344000817c8037139c010856d04ea2d9c215887b16ca0154431863700162d8419e83e30472006c11c8b69155e139c3b68b6710f62d9400587c910c627740578363011e00945b282110d8d009605d82bd081e28040b58399137e2a5c50988770fdd006e268803b0b4e006c2b6827509ce13445b48aaf0eda2d9c3b78b6500720cf41f182390066185c0128963093601d435689890f5a15640fd82368097051c04e846c807719c40a9840f0826004a01bc9dd0ee22d94057861703da09041508a6914e222f41ae80370a4500ce3b8876f04ea0fbc4128961055a0a8412a889680432d9c5b587c916c204b401080f701f21dc434786551582002c0328b6116ce04b401080f701f21954125803300ae0abc202868f10c61dc41be803b16ce00843b8812d01ee03e45b087c9158200cc202801316ce008407b80f90caa218c34787710f9215bc5b0812d04a62b041be824b0066012c4fa8405055e0d2405081b104861584183862b040a02941f081d700de072a01dc1ed1f1a172c5b58ec100763df40ec87c915823bf479d806707da090a033c2390b8e2d9c7558e2106b61a3c431877106fa36a40e48635053a10e4336854d0b82250c34b81630cfa37dc31b8b3701ee03e432a887f0b9219740e185db137a365428e81150d0628dc0dd893303f20e02032cb6301b202ac1f682bd06920f4a009c01301821792025c02116ce08e409680f701f2195400588db015622fc5578b610066015c15788630d1e1dc4125837d0f922b045b58253165201a451c87390a2609ac141843d02de1d1a01dcb6116ce08e4096803300ae) (q (ReplayFast.packedGroup 6 0x81400a842311ca169c0978491115d00265b08b6716ca1d9c43d872515621d0400d8b6b002e241c05a8117001213541218015166e012200bcb69003600645b38b61004219c44ee8aaf122a03345b180390be6005c06080370316293c13a8976806f004412e801b00322da45578b61004227745b38671122a2d8c06680170e2a163c7c683a71d7e3aac6f1802900660e847108d951a1601dc6d485bf00621d741ad82a706a217044a181751e7621c4789804b1a4207540cb80b107860f140ed87ed1e36064c6fb891a80432d845b580211d7e2da400d801916ce3aac1ad8de3054e36541f38351002238842e0894302ea2d8c5b58efd16c23cec43883a100d63c4c0318f8d006e00a403b8da90b7e00c43ae81dd033601844b28df7014500de008801b00322da455780631f1a2d9c5b0806b08023aac0668b6300723cec4d28013006e0d24387801d02860eca01bcf131d7e0d6c00d8de3054e36541f383511c4217044a181751dfa2dac43883a10032146c6d485bf00621d740ee819b006e25946fb803c80c72d840668b6300720a0202fc3a71e261d740ee822a806300b403d401196c2006c00c8b6f002200c41f18671067a00a409e805516d2101426e403f8c2e006c00c8a9903520cac433875b1652277439b88b906121f9c04b82a5019500c65b0803116de00fc2d689a5009d00fe5b78b61006210141a4820500c6006c00c89dd00222a645b3832b0eb600fc5b586170ee61fdc4338b2900ae10a402a860d1056199413d821702fe0e3c18f83cb025e1fe4180810302f6096c123805f0fba18643d48565116e087c25d403f96c200c45b7803f0b5a2694027403f80222dbc5b08b670eb600c42028349040a018c02b801b00322a644ee813d0852015430681eb0cca09ec01f824f06320c6c44588c30a31018e0088b6100622dbc5b28ab1003600644ee83910b5a2694027403196c200445b5802196d22abc00d801915322dbc4ee8b67027a1d6c433832b122a06a459d87730d1a1d944d2801507a60fcc070852302860072008cb6116de00c45b180110042019c026c33d07c6046c0e6401180422d845b780310ce200a40088b6316ca045c031826f0099008600d8b6116de00c45b38671005200445b1801913ba2da401080418c2e006c00c8403015e0102018cb6100ea2dbc01885ad134a013a018cb6100222d9c035807500ca1fdc5b181d91d820d6c00d8de3054e36541f383511c42170477e80511b5216fc016807f0e5624e47558b6f16c2004403a806516c607645b3806b0fee02142d38b6b0b8e0d6c00d8de3054e36541f38e210c961aa477e816300a236a42df802d00fe3e340f580391d82172c79d80190eba29ec32883c3078a076c3f6869f0ad600c45b781b10a2a139c2b783490102107c11b845b01dd00c611f858700d237dc18c831b00610146594801b0032277455887371372214c028891d1306280c50d408596de2694027406596c22dbc5b3806b06921014594801b003227745b28ab10e6e21ec3b388fd0e8629b402685ad041e00541f989b90e5a15dc4c18118809b2d9c5b2876710f61d0c55887370a062ca400d801913ba2a1453081350faa130402688bd00c901d60088b6116d22d9c035cb6f003600645b584030c2e02bc02085ad117e2abc59489dd06920f4c00a83f3031608f40f4877301ea280c502802f139901065578b2913ba2a3454288db00b601ac0c4401196c600440208b6116de02145b2807500cf2d840428b6500ae2dbc33885a703be0304061801b0ae60f8c200823f0032277413a814b09ce04ec040870f060e12cc19c8b2b0db61e74261808b0e72199425e8066810b2dbc5b08b670ce200a41a483e30daa006c2b9801900c61d9c048805104d209bc29d84e906ca0bac09f884c808300445b78b61008216b44d2804f96de0d240d8801c80832d845b78011008201d47c68efd16d6172c1ad801b1bc60a9c6ca83e71c42192c7898f3b010a3b04354804f04c637dc755801b1bc636541f3835b054e0d442e089430d2e1cf41e183c503b61fb478d8a7b0eba0012042cf131a160d6c00d8de3054e36541f3835116de2d8471085c10c962d9c00c8eab0d923bf45b1804103b201dc6d485bf005a01fc06e81af155e004403a87151f1a3cec6908df70246088478d82db07860f140ed87ed08160ec41dd869b0d960d62040cb6f0ade06c438782ce80eb0d24200822905221424194817080832dac00885cb00362dbc5b08b670692100479d801913ba2d94558873710f61d9c28188fd0e86010401285ad166e2cec54f83d3009201d45b789a50182030c1a48b2b05921c3a03ac8fb0ea20a4c12d850480930fcc39b8ab1003600644ee88ff11e6241c481816b08ea148c4078b19054a13b412f866a804b3e345b38b650ece21ec3a18d951b4e16fc5588efd16d60d6c00d8de3054e0f9c710864b1e2600644ee807700a2298435b8ec10d522a5c3ea8eab164a37dc1e0811302161d740d7873d14f60f0c78d83c5004a076a020cb6f16c22d9c5b2876715621cdc43d88fd0692100400d8019002a16341488029016a272c1854011803600645b48aaf16c203345b1801116de01d400b87151f1a2d9c1a483e30daa0d6c6f182a71b2a0f9c1a88e210b823afc755894302ea076401480771b5216fc016807f00961d7479d89dd0102) (ReplayFast.packedGroup 6 0xaec5b3839915322d8c54b8007019205ac5b582270c2e010401486d304b2046c126818b01ea29243678a03140a0a943348699035600ba003cb6f0036001415780cd003227745b48aaf057a2d845b3839915322d8c15a82bb0a2a001c0ad811b038e0294004c70f1412116411785fc800f00141578ebf0036006415e8b69155e2d845b38eab1c420d6c6f182a713ba0e6454c8d9507ce0d442e0894302ea2d8c1a48f13019a0ad479d8b6b1dfa001c4388df70e1a24cc3ae81dd0336002432381e50dae1db400680a31f1a25940304009800a2d841a48401056a114c00e4007803600645b08b6716d63bf46f1835b054e001415789dd16d22abc15e8399153236541f38e2106a205d45b1823f019a076475584e9069210047898ebf056a3cec00386470b4e079436b876d1b5200340da85bf1f1a098c016803107721d7439e808300762cac3f6805d14f9001e00d801916c22d9c4ee8005055e2da455782bd07322a645b183490802033415d8453002601ba002cb6f002e0014710835b0036378c1538b610ce200a401983510b8200441d0833d020a09ec02a8d95004236a42df8031000e3b04395864b0cce2d8c00a804d1f1a015c2e58f3b10e20e9c6fb803d12ca2a0c159820d003e04240748d211a6a002200fc33d020a03040618306800f005c002801b16c219c40148011067a041413d805516c60054026801f00461abc00381450b4e101410283e3003227744c0818b0e72293c0b6812f05de09d2010c01b002e00145b3833d16c2041413d8671005201545b18015009a001c2d38405040a15cc00c89dd0ece01dc04889b90a760a4c0a48312802b001c5948017000a2d9c19e8b61020a09ec338802900aa2d8c2d38405040a006c2b9801913ba2d9408b8ab10e6e1d9c43d80910d6e298447e853b0faa05242114007802e00147108d0b06b6006c6f182a716c219c4014803306a2170419e810504f601546ca8b630c96030c20285cb1e76004443883a11e260e9c0108057009a3e346fb870d1266199c00a8b61002e008402b800516ce0cf4082827b0ce200a402a8b630b4e1014102801b0ae6004400c876710f601dc04886810a76026c0a48006802b36a40518d2112ca06f402580151a160d6c00d8de3054e00cc32583510b8221c438689330cce06f40258f8d074e3c4c1d08019045a3aac1ac808903260acc023821c802b3b0454182b3016200ec3f68f1b03220e2c69a80e900290086008801b002e00145b3833d16c2041413d8671005201545b181451c420d6c6f182a700660d442e08d950c96169c202820507c615cc2e58f3b07422d946d3811715621cdc3b3887b012216fc76086a90c5223f429d8eab00621cac0f780210292021c0258f8d05de017c1b08efe80133b042e5801b10e20e846f18d0b1d5627f40c8804700761fb46fb83bc800f06e415b4005802e172c79d801b002221c41d0825d00322774685835b1bc60a9c5b58efd16c210145b3800900ae00142e38617000e2a643ad832b0ee63b047558025005200cc11289930c1a388402a83511b52138c32585c104f61f9c0b28d21063e19b44a185d7114e1a5c31d81630c3201cc0b485c312661d7453d8651006e006c0038b67003200145b58b610012277454c86170eb60cac3b987f6806f3e3401d87ed0d3e010c4fe402596c2005c2fa804e800f006c00480111c420d6c6f182a71b2a0f9c1a885c10c962d8c5b580050b8e2d8400b8b671dfa172c79d8871074201ac76087f70d523e34003802900a236a475585bf128600c434b875d02c629ec32883c3078a076c3f6869f13fa25946fb80a2800f2d8400b85f5009d00165b080170012015c00d801916d62d9c2028efd0b963cec008887113ba0d6c6f182a71e260d247108205000a2a643ad81a9004a3b043fb8f8d007e00a42d3891500660924556866506a2192c18d85c10cda001c7558df704c6250c3868697126600da01fcb61002e17d402740378e7a088a012c01b00322a640d4832b10ce1d6c4ee8aaf0b761dcc27a891516761a3447c81110486148c1f980e0802b117c0848306800b00940148b61001200543fb8ec11c420d6c00d8de3054e36541f383510b823c4c5b58efd002e172c79d801104ba3aac4a186971a4200dc53d875d1bee001201bcd0b06b6006c6f182a707ce192c35481af1f1a3c6c16d83c3078a076c3f6840b0a2e1a6c03989fd00a637dc192402596c2005c2fa804e802b3884685835b0036378c1538d9507ce0d442e0864b00222d8c789801916ce3bf479d8871074209745578eab0d9200547c687150b1e009401480771b5216fc016807f01ba06bc690807d10d6036c78d82db07860f140ed840b0d3637dc1ac402596c2005c2fa804e802b00245b08039002e10141a4820500ae006c00c8b67002223c400a8509052206140ab86b100520c540758077020e1ea2004c01b00322dac5b3801716c210144ee8b6515621cdc3b3887b11fa00940048391122a2cec00a803e80132d8c5b38b650ece1cdc558887b0c5200440f7801b028a009400b8b6111fa1d0400c825d13ba0d2400480210a9e26e40288983005207ca012cb6515622d9c00d801916c2005c4ee8025122a17d4027402580122d840088b6515622d9c3b3887b0e6e18a400b88fd0b963cec5b1814503de008401280290bea013a010c4050692))) (q (q (ReplayFast.packedGroup 5 0xa9435e400396c22dac30e800480032dbc000827b000a0ae41bf8b6080032d9c5b7800116ca218c3b3837c80032d840038b69155e001400181cf16c6003c5b585ab0572002445f818f0f9203ec02d8411001616d40558413111a00041e840038022001c5b48005057216ac55784d7086a000c0078b6b001222fc0b981830f4e003413c806d16c200e4594818f03d20a8446d829b116617dc2da8413002609140a085ed033e1d1a008c00716d2001415c85ab155e10d4001800f16d6002445f8b63031e2d8407d805b0b6a02ac209888d000201b41e885b0801f001430e8b6080172d9c431800b066d001e5b3801116de001c0028b6f0b562d94053874916c61124225800f16c100465b38015024e047c0928009002201c45b24011800a00440148b6f01261124225802716c100565b38b6f002a005c0028a8114de2dac32e82b110c6006c5b08405003a09ec42485d701f9007600d8b6510c60014540837c80372dbc00880050052024c224844b004e2d8200bc005002200a45b782b1086a13645b3801700121c245b24017800a0ac4014801516d600445b78b6714fe29dc128801709520d5c1a98b61040607dc0074017800a0ac4014801116de10d426c8a8116ca2d9c431837c801f00141588035050605e40074015800a24ec5b740118022049c004811f16ce04945b18005014e01c45b24011800a2a0453f8a7714ce2d8c436802916de00440028b6f0c3a2d82008cb6b0cba2d845b380a716ca0b642a1841904a2004410187e706f9004600282b100120d5c1f785f7034100260048b6e801b04040024009801200142d5876316c2013a004c0050012112415c85ab0896187c5b04009819a2d9c0158019069200142d58a9f001a219c5b482b900122d841bf867107a62dac1f6801d13ba2abc59d8b370af60384245400d800a0334006820716c1003600282b916c616ac11f84df02e60d240c182c909fe13c42c389d503a6065400683d316c100260028009069216ac54f80548013002400285ab05720044224844b0c3e2d82008cb63047e00140b984df06920ae42d5818309e22d840b383d316d60f8406382e3059206540e980c4801b0f8c171881280130d2400285ab16ce2a7c5b2800910ce1d3c31b4009801200142d584490692112c0768b6080130014066893b16d60ff42d5824316ca2d9c1a482b90f362ac400380190dba0ecc149887b057e016448180df0615001e1a480050b562a7c3e485de800b2dbc00282af0036006415e8b69155e03345b082b5057614545b389dd07322a645b18007038e056c052811b0011001e00d801913ba00141578b69155e0af40668b61056a) (ReplayFast.packedGroup 3 0x7f45b040018b56001436e83490002000c0668b61080a001c5b2800505722d9c00c800900162dac4ee8ab10ece26e439b887b052623f42f1831107a60b5c063400b8002000c066800505722d845b2801907c60f7406180c10a520f342cb8b2b04d20a2c39b8ab111f5001e0018b65001200041a3801880072d9c5b08003000a0ae45b480ad080a029c3a481f110522d8c224844b007214542ee824507fe1a9c11b86af0f5d000e004800316ce185c59480010032277400282b9117e2abc2018981047a062c064885b0e721f9c12980f5101e19640038b6302e605dc1ff8435001a0862003c0010032219c54c85f70352)) (q (ReplayFast.packedGroup 2 0x405c889a800b2dbc0038b69000a01145b04007800a001c1f587c516c22b8c0148116800f001400382bd07d605645b0400796ce001c014800507d62b8c5b04003800600060008004800f001c5b0800500f2002c3d682590011002e0028b6107d60562004c7e700a9001e55c89f11199000e5b785ab0572) (ReplayFast.packedGroup 1 0x2dbc0018001008a2d82001cb6116ce0004001800516ca1f141f58b69155e2b8c0038029119a21444f88008800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4088004001000008000006000000000000020088020000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4088004001000008000006000000000000020088020000460000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4088004001000008000006000000000000020088020000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 77, 87, 91, 101, 157, 158, 183, 204, 218, 231, 235, 242] 0x4088004001000008000006000000000000020088020000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
